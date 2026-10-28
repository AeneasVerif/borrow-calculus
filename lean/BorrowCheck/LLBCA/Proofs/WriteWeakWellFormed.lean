/- Weak well-formedness of LLBCα values is preserved by a write whose new value is compatible
   with the value it replaces (`Write.weakWellFormed`), moved from the LLBC weak-simulation
   proofs so that the LLBCα proofs can use it. The image compatibility of a write only needs the
   BC well-formedness of the images along the written value (`Value.ImageWfTree`). -/
module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Every node of `v` has a well-formed BC image. -/
def Value.ImageWfTree (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  ∀ {P : PathElems} {u : Value}, Read v P u → u.toBC.WellFormed D Δ.toBC

theorem Value.ImageWfTree.root {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : Value.ImageWfTree D Δ v) : v.toBC.WellFormed D Δ.toBC :=
  h (.base rfl rfl)

theorem Value.ImageWfTree.read {D : BC.DeclCtx} {Δ : TyVarCtx} {v u : Value} {P : PathElems}
    (h : Value.ImageWfTree D Δ v) (hr : Read v P u) : Value.ImageWfTree D Δ u :=
  fun hq => h (hr.append hq)

theorem Value.ImageWfTree.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) : Value.ImageWfTree D Δ v :=
  fun hr => (hw.read hr).toBCWF

private theorem list_compat_set {D : BC.DeclCtx} {α : Type} (f : α → BC.Value)
    {vs : List α} {i : Nat} {v v' : α} (hg : vs[i]? = some v)
    (hc : BC.Compat D (f v) (f v')) :
    List.Forall₂ (BC.Compat D) (vs.map f) ((vs.set i v').map f) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_set_self, he] using hc
  · simp only [List.get_eq_getElem, List.getElem_map, List.getElem_set, if_neg (Ne.symm hji)]
    exact .refl rfl

private theorem cons_compat_fields {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {T : String} {n : Nat} {τs vs ws : List BC.Value}
    (hw : (BC.Value.cons T n τs vs).WellFormedL D δ)
    (hc : List.Forall₂ (BC.Compat D) vs ws) :
    BC.Compat D (.cons T n τs vs) (.cons T n τs ws) := by
  rw [BC.Value.WellFormedL.cons_iff] at hw
  obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hlen, hfields⟩, hvs⟩ := hw
  have hleft : BC.Compat D (.cons T n τs vs)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp) rfl (fun j hj => .refl rfl) hn rfl hlen.symm ?_
    intro i hi
    exact (hfields i (by omega) hi).symm
  have hright : BC.Compat D (.cons T n τs ws)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) hd (by simp) rfl (fun j hj => .refl rfl)
      hn rfl (hc.length_eq.symm.trans hlen.symm) ?_
    intro i hi
    have hiv : i < vs.length := by simpa only [hc.length_eq] using hi
    exact (hc.get hiv hi).symm.trans (hfields i (by omega) hiv).symm
  exact hleft.trans hright.symm

/-- A write of a value compatible with the one it replaces keeps the image compatible. -/
theorem Write.toBC_compat_of_imageWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems} (hw : Write v P new out)
    (hr : Read v P old) (ht : Value.ImageWfTree D Δ v)
    (hc : BC.Compat D old.toBC new.toBC) : BC.Compat D v.toBC out.toBC := by
  induction hw generalizing old with
  | @ifThenElse v new out child child' s b other₀ other P Q hv hp hout hw ih =>
      subst hv; subst hp; subst hout
      have hi := ih (hr.after_child rfl) (ht.read (.ifThenElse rfl rfl (.base rfl rfl))) hc
      have hb := ht.root.toL
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false] at hb ⊢
          obtain ⟨hcomp, ho, hv⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hb
          exact (BC.Compat.ifThenElse rfl (.refl rfl) hcomp.symm).trans
            (BC.Compat.ifThenElse rfl (.refl rfl) (hi.symm.trans hcomp.symm)).symm
      | true =>
          simp only [Value.toBC, if_true] at hb ⊢
          obtain ⟨hcomp, hv, ho⟩ := BC.Value.WellFormedL.ifThenElse_iff.mp hb
          exact (BC.Compat.ifThenElse rfl hi (hcomp.symm.trans hi)).trans
            (BC.Compat.ifThenElse rfl (.refl rfl) (hcomp.symm.trans hi)).symm
  | base hP hout =>
      subst hP; subst hout
      have he := hr.det (.base rfl rfl)
      subst old
      exact hc
  | var hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl rfl
  | derefBox hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.derefBox rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact .box rfl rfl hc'
  | derefMutBorrow hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) hc'
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl rfl
  | virtualMutLoan hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl rfl
  | activatedResBorrow hv hP hout hw ih | activatedResLoan hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl rfl
  | ghost hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simpa only [Value.toBC] using
        ih (hr.after_child rfl) (ht.read (.ghost rfl rfl (.base rfl rfl))) hc
  | @resLoan v new out vc vc' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.resLoan rfl rfl (.base rfl rfl))) hc
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]; exact .refl rfl
          | true => simp only [Value.toBC]; exact .refl rfl
      | true =>
          have hmeta := ht.root.toL
          simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff] at hmeta
          obtain ⟨hpc, hpf, hp, hvc, hf⟩ := hmeta
          have hcf := hpc.symm.trans hpf
          simp only [Value.toBC]
          exact (BC.Compat.resLoan rfl hpc hcf hc').trans
            (BC.Compat.resLoan rfl (hpc.trans hc') (hc'.symm.trans hcf) (.refl rfl)).symm
  | @cyclicResLoan v new out vc vc' vis ℓ A β₀ β f ts P Q hv hP hout hw ih =>
      subst hv; subst hout
      cases vis with
      | false => simp only [Value.toBC]; exact .refl rfl
      | true => simp only [Value.toBC]; exact .refl rfl
  | fakeMutLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hc
      simp only [Value.toBC]
      exact (BC.Compat.mutLoan rfl hc').trans (BC.Compat.mutLoan rfl (.refl rfl)).symm
  | bot hv hP hout hw ih =>
      subst hv; subst hout
      simp only [Value.toBC]
      exact .refl rfl
  | @shrLoan v new out vi vi' vis ℓ α P Q hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child rfl) (ht.read (.shrLoan rfl rfl (.base rfl rfl))) hc
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.shrLoan rfl hc').trans (BC.Compat.shrLoan rfl (.refl rfl)).symm
  | fieldTuple hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) (ht.read (.fieldTuple rfl hg rfl (.base rfl rfl))) hc
      have hs := list_compat_set Value.toBC hg hc'
      simp only [Value.toBC]
      refine .tuple rfl rfl hs.length_eq ?_
      intro i hi
      exact hs.get hi (by simpa only [hs.length_eq] using hi)
  | @fieldAdt v new out vi vi' T tag cons αs τs vs ηs i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hc' := ih (hr.after_child hg) (ht.read (.fieldAdt rfl hg rfl (.base rfl rfl))) hc
      have hs := list_compat_set Value.toBC hg hc'
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]; exact .refl rfl
          | some => simp only [Value.toBC]; exact .refl rfl
      | true =>
          simp only [Value.toBC]
          have hbc : (BC.Value.cons T tag τs (vs.map Value.toBC)).WellFormedL D Δ.toBC := by
            simpa only [Value.toBC] using ht.root.toL
          exact cons_compat_fields hbc hs

private theorem replace_compatible {D : BC.DeclCtx}
    {v v' : Value} {τ : BC.Value} (h : CompatType D v τ)
    (hc : BC.Compat D v.toBC v'.toBC) :
    CompatType D v' τ := hc.symm.trans h

theorem Write.weakWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out new old : Value} {P : PathElems}
    (hD : D.WellFormed)
    (h : Write v P new out) (hv : v.WeakWellFormed D Δ)
    (hn : new.WeakWellFormed D Δ) (hr : Read v P old)
    (hc : BC.Compat D old.toBC new.toBC) : out.WeakWellFormed D Δ := by
  induction h generalizing old with
  | base hP hout =>
      subst hout
      exact hn
  | ifThenElse he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.1) hc
      exact ⟨hchild', hv.2.1, replace_compatible hv.2.2.1 hcomp, hv.2.2.2⟩
  | var he hP hout hw ih =>
      subst he; subst hP; subst hout
      obtain ⟨τ, hl, ht, hcompat, hchild⟩ := hv
      have hread := hr.after_child rfl
      have hchild' := ih hchild hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hchild) hc
      exact ⟨τ, hl, ht, replace_compatible hcompat hcomp, hchild'⟩
  | derefBox he hP hout hw ih | fakeMutLoan he hP hout hw ih
  | shrLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      simp only [Value.WeakWellFormed] at hv ⊢
      exact ih hv hn (hr.after_child rfl) hc
  | derefMutBorrow he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.2.1) hc
      exact ⟨replace_compatible hv.1 hcomp, hchild', hv.2.2⟩
  | cyclicMutBorrow he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.2.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.2.2.1) hc
      exact ⟨hv.1, replace_compatible hv.2.1 hcomp, hchild', hv.2.2.2⟩
  | bot he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.2.1) hc
      exact ⟨replace_compatible hv.1 hcomp, hchild', hv.2.2⟩
  | virtualMutLoan he hP hout hw ih | resLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.1) hc
      exact ⟨hchild', replace_compatible hv.2.1 hcomp, hv.2.2⟩
  | cyclicResLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      exact ⟨ih hv.1 hn (hr.after_child rfl) hc, hv.2⟩
  | activatedResBorrow he hP hout hw ih | activatedResLoan he hP hout hw ih =>
      subst he; subst hP; subst hout
      have hread := hr.after_child rfl
      have hchild' := ih hv.2.1 hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hv.2.1) hc
      exact ⟨hv.1, hchild', replace_compatible hv.2.2 hcomp⟩
  | ghost he hP hout hw ih =>
      subst he; subst hP; subst hout
      exact ih hv hn (hr.after_child rfl) hc
  | fieldTuple he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      simp only [Value.WeakWellFormed] at hv ⊢
      exact hv.set (ih (hv.get hg) hn (hr.after_child (by simp [Value.childAt, hg])) hc)
  | @fieldAdt v new out vi vi' T tag cons αs ts vs ηs i P Q he hg hP hout hw ih =>
      subst he; subst hP; subst hout
      obtain ⟨hheader, hvs, htype⟩ := hv
      have hchild := hvs.get hg
      have hread : Read vi Q old := hr.after_child (by simp [Value.childAt, hg])
      have hchild' := ih hchild hn hread hc
      have hcomp := Write.toBC_compat_of_imageWf hw hread
        (Value.ImageWfTree.of_weak hD hchild) hc
      obtain ⟨Td, hd, hshape, hα, ht, hindex, hfields⟩ := hheader
      refine ⟨⟨Td, hd, hshape, hα, ht, hindex, ?_⟩, hvs.set hchild', htype⟩
      dsimp only
      intro τf he
      obtain ⟨hlen, hf⟩ := hfields τf he
      refine ⟨by simpa only [List.length_set] using hlen, ?_⟩
      intro j hj hjf
      have hjv : j < vs.length := by simpa only [List.length_set] using hj
      by_cases hji : j = i
      · subst j
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
        have hbefore := hf i hi hjf
        rw [hget] at hbefore
        simpa only [List.getElem_set_self] using replace_compatible hbefore hcomp
      · simpa only [List.getElem_set, if_neg (Ne.symm hji)] using hf j hjv hjf

end BorrowCheck.LLBCA

end
