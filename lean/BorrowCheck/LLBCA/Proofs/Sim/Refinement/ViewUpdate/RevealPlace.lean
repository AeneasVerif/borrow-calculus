/-
  The LLBCα side of BC's `Eval-Match-Adt` on a constructor with existential lifetimes
  (`doc/BC/14-statements.typ`): Reorg-Subtype-Exists reveals the hidden list `η⃗` of the
  matched folded value (`Α = ∅`, `Β = η⃗`, `𝒞 = ∅`, environment unchanged), and Eval-Match's
  refinement unfolds it in the revealed (unsealed) context, along the plain path of BC's
  immutable access without shared borrow or loan (`no_shared`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinePlace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeListsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenListsWf
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Layout

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `Γ` with the lifetimes of `B` revealed (no longer hidden): the context of
    Reorg-Subtype-Exists with `Α = ∅`, `Β = B` and `𝒞 = ∅`. Proof-only. -/
def LftCtx.revealSet (Γ : LftCtx) (B : Finset Lifetime) : LftCtx :=
  { toLftCtx := Γ.toLftCtx, hidden := Γ.hidden \ B, sealed := false }

/-- The constructor view `T::c(field_types(T_d, c, α⃗, τ⃗, η⃗))` of a closed ADT type
    `T⟨α⃗, τ⃗⟩` mentions no lifetime outside it and `η⃗`. -/
theorem BC.Value.cons_fieldTypes_exists_lifetimes_subset {D : BC.DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {ηs : List Lifetime}
    (hcl : (BC.Value.adt T αs τs).Closed) :
    (BC.Value.cons T c τs (T_d.fieldTypes c αs τs (ηs.map some))).lifetimes ⊆
      (BC.Value.adt T αs τs).lifetimes ∪ ηs.toFinset := by
  intro x hx
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
    false_or] at hx
  obtain ⟨τ, hτ, hxτ⟩ := hx
  have key : ∀ l : List BC.Value, BC.Values.ClosedIn [] l → ∀ τ ∈ l, τ.Closed := by
    intro l
    induction l with
    | nil => exact fun _ τ hm => absurd hm List.not_mem_nil
    | cons σ l ih =>
        intro hc τ hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hc.1
        · exact ih hc.2 τ hm
  have hτs : ∀ τ ∈ τs, τ.Closed := key τs hcl.2
  rcases BC.TypeDecl.fieldTypes_lifetimes hD hd hτs hτ hxτ with h | h | ⟨τ', hτ', h⟩
  · refine Finset.mem_union_left _ ?_
    simp only [BC.Value.lifetimes, coeLft_eq_map, Finset.mem_union, List.mem_toFinset,
      List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨_, ⟨some x, h, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
  · refine Finset.mem_union_right _ ?_
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    cases he
    exact List.mem_toFinset.mpr hy
  · refine Finset.mem_union_left _ ?_
    simp only [BC.Value.lifetimes, Finset.mem_union, BC.Values.mem_foldl_lifetimes_iff,
      Finset.notMem_empty, false_or]
    exact Or.inr ⟨τ', hτ', h⟩

/-- Unfolding a folded ADT value into a constructor application whose fields keep the lists
    of the source fields keeps the lists. -/
theorem Value.ListsKept.unfold {T : String} {c : Nat}
    {αs : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {vs outs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hlen : outs.length = vs.length)
    (hk : ∀ i (hi : i < vs.length) (ho : i < outs.length), Value.ListsKept vs[i] outs[i]) :
    Value.ListsKept (.adt T c false αs τs vs ηs τ_h_0?) (.adt T c true none τs' outs [] none) := by
  refine Value.ListsKept.of_node (Or.inr rfl) ?_
  intro e c' hc'
  cases e with
  | field i =>
      simp only [Value.childAt] at hc' ⊢
      obtain ⟨ho, rfl⟩ := List.getElem?_eq_some_iff.mp hc'
      exact ⟨vs[i]'(by omega), List.getElem?_eq_getElem _, hk i (by omega) ho⟩
  | var | deref | loan | cycle | bot | ifThenElse => cases hc'

/-- The lists of the unfolded value come from reads in the fields of the folded source,
    strictly below it. -/
private theorem unfold_lists_below {T : String} {c : Nat}
    {αs : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {vs outs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hlen : outs.length = vs.length)
    (hk : ∀ i (hi : i < vs.length) (ho : i < outs.length), Value.ListsKept vs[i] outs[i])
    (hwf : (Value.adt T c false αs τs vs ηs τ_h_0?).ListsWf)
    {η : Lifetime} (hη : η ∈ (Value.adt T c true none τs' outs [] none).hiddenLists) :
    ∃ (i : Nat) (S : PathElems) (T' : String) (n' : Nat) (c' : Bool)
      (a' : Option (List (Option Lifetime))) (t' : List BC.Value) (u' : List Value)
      (ηs' : List Lifetime) (p' : Option BC.Value),
      Read (.adt T c false αs τs vs ηs τ_h_0?) (.field i :: S)
        (.adt T' n' c' a' t' u' ηs' p') ∧ η ∈ ηs' := by
  obtain ⟨S, T₁, n₁, c₁, a₁, t₁, u₁, ηs₁, p₁, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  cases S with
  | nil =>
      cases hr.det (.base rfl rfl)
      cases hm
  | cons e S =>
      obtain ⟨child, hchild, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | field i =>
          simp only [Value.childAt] at hchild
          obtain ⟨ho, rfl⟩ := List.getElem?_eq_some_iff.mp hchild
          have hi : i < vs.length := by omega
          have hwfi : vs[i].ListsWf :=
            hwf.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi])
          have hmem : η ∈ outs[i].hiddenLists :=
            Value.mem_hiddenLists.mpr ⟨S, T₁, n₁, c₁, a₁, t₁, u₁, ηs₁, p₁, hrc, hm⟩
          obtain ⟨S', T', n', c', a', t', u', ηs', p', hr', hm'⟩ :=
            Value.mem_hiddenLists.mp ((hk i hi ho hwfi).2 hmem)
          exact ⟨i, S', T', n', c', a', t', u', ηs', p',
            Read.cons_iff.mpr ⟨vs[i], by simp [Value.childAt, List.getElem?_eq_getElem hi], hr'⟩,
            hm'⟩
      | var | deref | loan | cycle | bot | ifThenElse => cases hchild

/-- **The reveal-unfold step of Eval-Match-Adt.** A folded value of a constructor with
    existential lifetimes, matched through BC's immutable access without shared borrow or
    loan (`no_shared`), is unfolded: Reorg-Subtype-Exists reveals its hidden list `η⃗`
    (`Α = ∅`, `Β = η⃗`, `𝒞 = ∅`, environment unchanged), and the refinement of Eval-Match
    retargets it to `field_types(T_d, c, α⃗, τ⃗, η⃗)` in the revealed context, whose BC view is
    the BC write of the constructor view. -/
theorem revealPlace_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs τ_h_0?) π_v)
    (hns : BC.EnvNoShared Ω.toBC π)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs (ηs.map some))) Ω_c) :
    ∃ Ω_l,
      Reorg D Δ Γ Ω (Γ.revealSet ηs.toFinset) Ω ∧
      Place (Γ.revealSet ηs.toFinset) Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs τ_h_0?) π_v ∧
      RawRefine D Δ (Γ.revealSet ηs.toFinset) Ω Ω_l ∧
      Env.SimInvariant D Δ (Γ.revealSet ηs.toFinset) [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      ηs.Nodup ∧ ηs.toFinset ⊆ Γ.hidden ∧
      (T_d.ctorExists c ≠ [] → ηs.length = (T_d.ctorExists c).length) ∧
      EnvSubtype D Δ (Γ.revealSet ηs.toFinset) Ω Ω_l ∧ Ω_l.afterCurFrame = Ω.afterCurFrame := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hcc : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hacyc : Ω.BorrowDepAcyclic := hinv.borrowDepAcyclic
  set Γ₁ := Γ.revealSet ηs.toFinset with hΓ₁
  have heq : Γ.toLftCtx = Γ₁.toLftCtx := rfl
  have hwf₁ : Env.WellFormedAndLive D Δ Γ₁ Ω := hwf.of_toLftCtx_eq heq
  have hplace : Place Γ₁ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs τ_h_0?) π_v := by
    cases hpl with
    | base hf hl he => exact .base hf hl (PlaceEval.mono (Γ := Γ) (BC.Ctx.Le.refl _) he)
  rcases updateViewPlace_of_access hD hinv hacc hwr with
    ⟨π_w, Α_w, w, hr, hfind, -, hΑ, hwfw, halw, hcyc, hto, hnsl, -, ⟨π', hp⟩, hcont,
      hplain⟩ |
    ⟨-, hnot⟩
  swap
  · exact (hnot hns).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Place.adt_of_toBC hwf hwfw halw hcyc hto hnsl hp hpl
  obtain ⟨root, hlook, hrootRead⟩ : ∃ root, Ω.lookup π_w.pos = some root ∧
      Read root π_w.projs (.adt T c false (some αs) τs₀ vs ηs τ_h_0?) := by
    cases hr with
    | base hl hR => exact ⟨_, hl, hR⟩
  have hpr := hplain hns root hlook
  have hΑ0 : Α_w = ∅ := by
    rw [hΑ]
    simp only [Env.alphaAt, hlook]
    exact hpr.alphaAt_empty
  subst hΑ0
  have hrootEnv : EnvRead Ω ⟨π_w.pos, []⟩ root := .base hlook (.base rfl rfl)
  obtain ⟨⟨b, root'⟩, hget, hb⟩ := Option.map_eq_some_iff.mp hlook
  simp only at hb
  subst root'
  have hnamed := Env.binder_of_findVarPos hfind hget
  have hwfRoot₁ : root.WellFormed D Δ Γ₁ ∅ := hwf₁.bindingsWf (b, root) (List.mem_of_getElem? hget)
  have hwfw₁ : (Value.adt T c false (some αs) τs₀ vs ηs τ_h_0?).WellFormed D Δ Γ₁ ∅ := by
    exact Value.WellFormed.mono_aux hD (Γ := Γ) (Γ' := Γ₁) (BC.Ctx.Le.refl _) subset_rfl
      (fun _ _ hd => hd) (fun _ hF => Forgettable.of_toLftCtx_eq heq hF) hwfw
  -- the hidden list of the matched value
  have hlistsΩ : Env.ListsIn Γ.hidden Ω := hhid.2.1
  obtain ⟨hηH, hηnd, hηdis⟩ := hlistsΩ π_w T c false (some αs) τs₀ vs ηs τ_h_0? hr
  have hhid₁ : ηs.toFinset ∩ Γ₁.hidden = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp hx₂).2 hx₁
  have hηlen : T_d.ctorExists c ≠ [] → ηs.length = (T_d.ctorExists c).length := by
    intro hex
    obtain ⟨-, -, T_d', hT', -, -, -, -, hηsW, hfold, -⟩ := hwfw
    obtain rfl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
    rcases hηsW with h | h
    · exact absurd h (hfold ⟨rfl, hex⟩)
    · exact h
  obtain ⟨target, hsubT, htoT, halT, hwfT, -, hmbT, hsbT, outs, rfl, hlenO, hsealO⟩ :=
    Value.retargetFoldedAdtExists hD hwf₁ hT hhid₁ (fun _ => rfl) hr hwfw₁
      (hhid.listsFree hr)
      (fun a b hab => ⟨fun ha => (hhid.1.2.2 a b hab).1 (Finset.mem_sdiff.mp ha).1,
        fun hb => (hhid.1.2.2 a b hab).2 (Finset.mem_sdiff.mp hb).1⟩)
  obtain ⟨Ω_l, hbc, hwrite⟩ := hcont _ htoT
  -- the lists of the unfolded value
  have hwfLists : (Value.adt T c false (some αs) τs₀ vs ηs τ_h_0?).ListsWf :=
    (hlistsΩ.read hr).1
  have hkO : ∀ i (hi : i < vs.length) (ho : i < outs.length),
      Value.ListsKept vs[i] outs[i] := by
    intro i hi ho
    obtain ⟨Λ', hs⟩ := hsealO i hi ho
    exact hs.listsKept rfl
  obtain ⟨hTwf, hTsub⟩ := Value.ListsKept.unfold (T := T) (c := c) (αs := some αs)
    (τs := τs₀) (τs' := τs₀) (ηs := ηs) (τ_h_0? := τ_h_0?) hlenO hkO hwfLists
  have hlt : π_w.pos < Ω.curFrame.bindings.length := by
    rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
    exact hfind.1
  have hrec : Γ₁.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.shorter ∉ (∅ : Finset Lifetime) ∧
        c.longer ∉ (∅ : Finset Lifetime)) ∪ ∅)
      ((Γ.hidden \ ηs.toFinset) ∪ ∅) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [Γ₁, LftCtx.revealSet]
    · simp [Γ₁, LftCtx.revealSet]
  cases hwrite with
  | @base root₀ out hl hw hΩl =>
      have hroot0 : root₀ = root := Option.some.inj (hl.symm.trans hlook)
      subst hroot0 hΩl
      have hvalid : root₀.loanSet ⊆ Ω.loanSet := hrootEnv.loanSet_subset
      have hs : Subtype D Δ Γ₁ ∅ Ω.loanSet root₀ out :=
        hpr.subtype_write hw hwfRoot₁ hvalid (by rw [hpr.alphaAt_empty]; exact hsubT)
      have hwfOut := hw.wellFormed_strict hwfRoot₁ (hwfRoot₁.subtype hD hs)
        (by rw [hpr.alphaAt_empty]; exact hwfT)
      have halOut := (hwf₁.allLive_of_envRead hrootEnv).write hw halT
      have hmbOut : out.MutBorrowLinked D Δ Γ₁ Ω := hw.mutBorrowLinked (hwf₁.mutBorrowLinked_of_envRead hrootEnv) hmbT
      have hsbOut : out.SharedBorrowLinked D Δ Γ₁ Ω := hw.sharedBorrowLinked (hwf₁.sharedBorrowLinked_of_envRead hrootEnv) hsbT
      have hbindings :=
        RetargetedBindings.updateNamed hwf₁ hget hnamed hs halOut hwfOut hmbOut hsbOut
      -- the lists of the updated environment
      have hlistsSub : (Ω.update π_w.pos out).hiddenLists ⊆ Ω.hiddenLists := by
        intro z hz
        rcases Finset.mem_union.mp (Env.hiddenLists_update_subset Ω π_w.pos out hz) with h | h
        · exact h
        · refine Env.hiddenLists_subset_of_lookup hlook ?_
          rcases Finset.mem_union.mp (hw.hiddenLists_subset h) with h | h
          · exact h
          · exact hrootRead.hiddenLists_subset (hTsub h)
      have hηΩ : ∀ z ∈ ηs, z ∈ Ω.hiddenLists := fun z hz =>
        Env.hiddenLists_subset_of_lookup hlook
          (hrootRead.hiddenLists_subset (Value.mem_hiddenLists_adt hz))
      have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ₁.hidden \ (Ω.update π_w.pos out).hiddenLists := by
        intro x hx
        obtain ⟨hxH, hxL⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxH, fun hxη => ?_⟩,
          fun hxL' => hxL (hlistsSub hxL')⟩
        exact hxL (hηΩ x (List.mem_toFinset.mp hxη))
      have hview : Env.OuterFramesViewFrozen Γ₁ (Ω.update π_w.pos out) := by
        have h : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω) := hinv.core.outerView
        rw [Env.consAnonList_nil] at h
        exact h.of_subset subset_rfl hX
          (fun x v hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω _ out hlt] at hmem)
      have hkept : Env.OuterFramesInitsKept Γ₁ (Ω.update π_w.pos out) := by
        have h : Env.OuterFramesInitsKept Γ (Env.consAnonList [] Ω) := hinv.core.outerKept
        rw [Env.consAnonList_nil] at h
        exact h.of_subset subset_rfl hX
          (fun x v hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω _ out hlt] at hmem)
      have hfresh : ∀ η ∈ (Value.adt T c true none τs₀ outs [] none).hiddenLists,
          ∀ (q : Path) (T' : String) (n' : Nat) (c' : Bool)
            (a' : Option (List (Option Lifetime))) (t' : List BC.Value) (u' : List Value)
            (ηs' : List Lifetime) (p' : Option BC.Value),
            EnvRead Ω q (.adt T' n' c' a' t' u' ηs' p') → η ∈ ηs' → π_w.IsPrefix q := by
        intro η hη q T' n' c' a' t' u' ηs' p' hrq hηq
        obtain ⟨i, S, T₂, n₂, c₂, a₂, t₂, u₂, ηs₂, p₂, hr₂, hm₂⟩ :=
          unfold_lists_below hlenO hkO hwfLists hη
        have hr₂' := hr.append hr₂
        by_contra hnp
        have hne : q ≠ π_w ++ (.field i :: S) := fun he => hnp (he ▸ ⟨rfl, List.prefix_append _ _⟩)
        have hdis := (hlistsΩ _ _ _ _ _ _ _ _ _ hr₂').2.2 q _ _ _ _ _ _ _ _ hrq hne
        exact Lifetimes.not_mem_of_inter_empty hdis (List.mem_toFinset.mpr hm₂)
          (List.mem_toFinset.mpr hηq)
      have hL : Env.ListsIn Γ.hidden (Ω.update π_w.pos out) :=
        hlistsΩ.write (.base hlook hw rfl) hTwf (hTsub.trans (hlistsΩ.read hr).2) hfresh
      have hlists₁ : Env.ListsIn Γ₁.hidden (Ω.update π_w.pos out) := by
        intro q T' n' c' a' t' u' ηs' p' hrq
        obtain ⟨hsub', hnd', hdis'⟩ := hL q T' n' c' a' t' u' ηs' p' hrq
        refine ⟨fun z hz => Finset.mem_sdiff.mpr ⟨hsub' hz, fun hzη => ?_⟩, hnd', hdis'⟩
        rcases EnvWrite.adtRead_cases (.base hlook hw rfl) hrq with ⟨hnp, u₀, hr₀⟩ | ⟨S, hq, hS⟩
        · have hne : q ≠ π_w := fun he => hnp (he ▸ ⟨rfl, List.prefix_refl _⟩)
          exact Lifetimes.not_mem_of_inter_empty (hηdis q _ _ _ _ _ _ _ _ hr₀ hne) hzη hz
        · have hzT : z ∈ (Value.adt T c true none τs₀ outs [] none).hiddenLists :=
            Value.mem_hiddenLists.mpr ⟨S, T', n', c', a', t', u', ηs', p', hS,
              List.mem_toFinset.mp hz⟩
          obtain ⟨i, S', T₂, n₂, c₂, a₂, t₂, u₂, ηs₂, p₂, hr₂, hm₂⟩ :=
            unfold_lists_below hlenO hkO hwfLists hzT
          have hne : π_w ++ (.field i :: S') ≠ π_w := by
            intro he
            have hl : (π_w.projs ++ (PathElem.field i :: S')).length = π_w.projs.length :=
              congrArg (fun q : Path => q.projs.length) he
            simp at hl
          exact Lifetimes.not_mem_of_inter_empty
            (hηdis _ _ _ _ _ _ _ _ _ (hr.append hr₂) hne) hzη (List.mem_toFinset.mpr hm₂)
      have hcl : (Value.adt T c false (some αs) τs₀ vs ηs τ_h_0?).toBC.Closed :=
        hwfw.toBC_closed
      rw [hto] at hcl
      have hlft : (Value.adt T c true none τs₀ outs [] none).toBC.lifetimes ⊆
          (Value.adt T c false (some αs) τs₀ vs ηs τ_h_0?).toBC.lifetimes ∪ ηs.toFinset := by
        rw [htoT, hto]
        exact BC.Value.cons_fieldTypes_exists_lifetimes_subset hD hT hcl
      have hnamed₁ : ∀ (x : String) (v : Value), (.named x, v) ∈ (Ω.update π_w.pos out).bindings →
          v.toBC.lifetimes ∩ Γ₁.hidden = ∅ := by
        intro x v hm
        rw [Env.bindings_update Ω π_w.pos out hget] at hm
        rcases List.mem_or_eq_of_mem_set hm with hm | he
        · refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
          exact Lifetimes.not_mem_of_inter_empty (hhid.2.2 x v hm) hz₁
            (Finset.mem_sdiff.mp hz₂).1
        · injection he with hb hv
          subst hv
          have hold := hhid.2.2 x root₀ (hb ▸ List.mem_of_getElem? hget)
          have hsubL := hw.toBC_lifetimes_subset_of (S := ηs.toFinset) hrootRead hlft
          refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
          obtain ⟨hzH, hzη⟩ := Finset.mem_sdiff.mp hz₂
          rcases Finset.mem_union.mp (hsubL hz₁) with h | h
          · exact Lifetimes.not_mem_of_inter_empty hold h hzH
          · exact hzη h
      have hctx₁ : Γ₁.HiddenCtxWf :=
        hhid.ctxWf.subtypeExists (Α := ∅) (C := ∅) (Finset.empty_subset _)
          (Finset.empty_inter _) (fun z hz => hηH hz) (by simp) hrec
      have hhid' : Env.HiddenWf Γ₁ (Ω.update π_w.pos out) := ⟨hctx₁, hlists₁, hnamed₁⟩
      refine ⟨Ω.update π_w.pos out, ?_, hplace,
        .subtype (hbindings.envSubtype (Env.frames_update _ _ _).symm),
        hbindings.simInvariant_of_permissive_hiddenWf hD hwf₁.mono_allowDead
          (Env.AnonDroppable.of_toLftCtx_eq heq hinv.core.anonDroppable) hcc hacyc hview hkept hhid', hbc,
        hηnd, hηH, hηlen, hbindings.envSubtype (Env.frames_update _ _ _).symm,
        Env.afterCurFrame_update_of_lt Ω π_w.pos out hlt⟩
      exact Reorg.single (DirectReorg.subtypeExists (Α := ∅) (Β := ηs.toFinset) (C := ∅)
        (Γ₁ := Γ₁) (Finset.empty_subset _) (Finset.empty_inter _) (fun z hz => hηH hz)
        (fun _ _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (by simp) hrec
        (EnvSubtypeAux.refl _ _) hwf₁.allLive rfl)

theorem PlainRead.toMutRead {v out : Value} {P : PathElems} (h : PlainRead v P out) :
    MutRead v P out := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP ih
  | resLoan hv hP _ ih => exact .resLoan hv hP ih
  | fieldTuple hv hg hP _ ih => exact .fieldTuple hv hg hP ih
  | fieldAdt hv hg hP _ ih => exact .fieldAdt hv hg hP ih

/-- **The reveal-unfold step at a plain path.** `revealPlace_sim` for a folded value read
    along a path `P` of the named binding at position `i` that enters no shared loan: the
    hidden list `η⃗` is revealed by Reorg-Subtype-Exists (`Α = ∅`, `Β = η⃗`, `𝒞 = ∅`) and the
    value is retargeted to its constructor view `field_types(T_d, c, α⃗, τ⃗, η⃗)`. -/
theorem revealPath_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root : Value} {P : PathElems}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hlt : i < Ω.curFrame.bindings.length)
    (hpr : PlainRead root P (.adt T c false (some αs) τs vs ηs τ_h_0?))
    (hT : D.HasTypeDecl T T_d) :
    ∃ (outs : List Value) (out : Value),
      Reorg D Δ Γ Ω (Γ.revealSet ηs.toFinset) (Ω.update i out) ∧
      Env.SimInvariant D Δ (Γ.revealSet ηs.toFinset) [] (Ω.update i out) ∧
      Write root P (.adt T c true none τs outs [] none) out ∧
      (Value.adt T c true none τs outs [] none).toBC =
        .cons T c τs (T_d.fieldTypes c αs τs (ηs.map some)) ∧
      outs.length = vs.length ∧
      ηs.Nodup ∧ ηs.toFinset ⊆ Γ.hidden ∧
      (T_d.ctorExists c ≠ [] → ηs.length = (T_d.ctorExists c).length) ∧
      EnvSubtype D Δ (Γ.revealSet ηs.toFinset) Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hcc : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hacyc : Ω.BorrowDepAcyclic := hinv.borrowDepAcyclic
  set Γ₁ := Γ.revealSet ηs.toFinset with hΓ₁
  have heq : Γ.toLftCtx = Γ₁.toLftCtx := rfl
  have hwf₁ : Env.WellFormedAndLive D Δ Γ₁ Ω := hwf.of_toLftCtx_eq heq
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : Read root P (.adt T c false (some αs) τs vs ηs τ_h_0?) :=
    hpr.toWriteRead.toRead
  have hr : EnvRead Ω ⟨i, P⟩ (.adt T c false (some αs) τs vs ηs τ_h_0?) := .base hlook hrootRead
  have hrootEnv : EnvRead Ω ⟨i, []⟩ root := .base hlook (.base rfl rfl)
  have hmemRoot : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfRoot : root.WellFormed D Δ Γ ∅ := hwf.bindingsWf _ hmemRoot
  have hwfw : (Value.adt T c false (some αs) τs vs ηs τ_h_0?).WellFormed D Δ Γ ∅ :=
    hwfRoot.mutRead hpr.toMutRead
  have hwfRoot₁ : root.WellFormed D Δ Γ₁ ∅ := hwf₁.bindingsWf _ hmemRoot
  have hwfw₁ : (Value.adt T c false (some αs) τs vs ηs τ_h_0?).WellFormed D Δ Γ₁ ∅ := by
    exact Value.WellFormed.mono_aux hD (Γ := Γ) (Γ' := Γ₁) (BC.Ctx.Le.refl _) subset_rfl
      (fun _ _ hd => hd) (fun _ hF => Forgettable.of_toLftCtx_eq heq hF) hwfw
  -- the hidden list of the matched value
  have hlistsΩ : Env.ListsIn Γ.hidden Ω := hhid.2.1
  obtain ⟨hηH, hηnd, hηdis⟩ := hlistsΩ ⟨i, P⟩ T c false (some αs) τs vs ηs τ_h_0? hr
  have hhid₁ : ηs.toFinset ∩ Γ₁.hidden = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    exact (Finset.mem_sdiff.mp hz₂).2 hz₁
  have hηlen : T_d.ctorExists c ≠ [] → ηs.length = (T_d.ctorExists c).length := by
    intro hex
    obtain ⟨-, -, T_d', hT', -, -, -, -, hηsW, hfold, -⟩ := hwfw
    obtain rfl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
    rcases hηsW with h | h
    · exact absurd h (hfold ⟨rfl, hex⟩)
    · exact h
  obtain ⟨target, hsubT, htoT, halT, hwfT, -, hmbT, hsbT, outs, rfl, hlenO, hsealO⟩ :=
    Value.retargetFoldedAdtExists hD hwf₁ hT hhid₁ (fun _ => rfl) hr hwfw₁
      (hhid.listsFree hr)
      (fun a b hab => ⟨fun ha => (hhid.1.2.2 a b hab).1 (Finset.mem_sdiff.mp ha).1,
        fun hb => (hhid.1.2.2 a b hab).2 (Finset.mem_sdiff.mp hb).1⟩)
  obtain ⟨out, hw⟩ := read_write_exists hrootRead (.adt T c true none τs outs [] none)
  -- the lists of the unfolded value
  have hwfLists : (Value.adt T c false (some αs) τs vs ηs τ_h_0?).ListsWf :=
    (hlistsΩ.read hr).1
  have hkO : ∀ k (hk : k < vs.length) (ho : k < outs.length),
      Value.ListsKept vs[k] outs[k] := by
    intro k hk ho
    obtain ⟨Λ', hs⟩ := hsealO k hk ho
    exact hs.listsKept rfl
  obtain ⟨hTwf, hTsub⟩ := Value.ListsKept.unfold (T := T) (c := c) (αs := some αs)
    (τs := τs) (τs' := τs) (ηs := ηs) (τ_h_0? := τ_h_0?) hlenO hkO hwfLists
  have hrec : Γ₁.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.shorter ∉ (∅ : Finset Lifetime) ∧
        c.longer ∉ (∅ : Finset Lifetime)) ∪ ∅)
      ((Γ.hidden \ ηs.toFinset) ∪ ∅) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [Γ₁, LftCtx.revealSet]
    · simp [Γ₁, LftCtx.revealSet]
  have hvalid : root.loanSet ⊆ Ω.loanSet := hrootEnv.loanSet_subset
  have hs : Subtype D Δ Γ₁ ∅ Ω.loanSet root out :=
    hpr.subtype_write hw hwfRoot₁ hvalid (by rw [hpr.alphaAt_empty]; exact hsubT)
  have hwfOut := hw.wellFormed_strict hwfRoot₁ (hwfRoot₁.subtype hD hs)
    (by rw [hpr.alphaAt_empty]; exact hwfT)
  have halOut := (hwf₁.allLive_of_envRead hrootEnv).write hw halT
  have hmbOut : out.MutBorrowLinked D Δ Γ₁ Ω :=
    hw.mutBorrowLinked (hwf₁.mutBorrowLinked_of_envRead hrootEnv) hmbT
  have hsbOut : out.SharedBorrowLinked D Δ Γ₁ Ω :=
    hw.sharedBorrowLinked (hwf₁.sharedBorrowLinked_of_envRead hrootEnv) hsbT
  have hbindings :=
    RetargetedBindings.updateNamed hwf₁ hget rfl hs halOut hwfOut hmbOut hsbOut
  -- the lists of the updated environment
  have hlistsSub : (Ω.update i out).hiddenLists ⊆ Ω.hiddenLists := by
    intro z hz
    rcases Finset.mem_union.mp (Env.hiddenLists_update_subset Ω i out hz) with h | h
    · exact h
    · refine Env.hiddenLists_subset_of_lookup hlook ?_
      rcases Finset.mem_union.mp (hw.hiddenLists_subset h) with h | h
      · exact h
      · exact hrootRead.hiddenLists_subset (hTsub h)
  have hηΩ : ∀ z ∈ ηs, z ∈ Ω.hiddenLists := fun z hz =>
    Env.hiddenLists_subset_of_lookup hlook
      (hrootRead.hiddenLists_subset (Value.mem_hiddenLists_adt hz))
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ₁.hidden \ (Ω.update i out).hiddenLists := by
    intro z hz
    obtain ⟨hzH, hzL⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzH, fun hzη => ?_⟩,
      fun hzL' => hzL (hlistsSub hzL')⟩
    exact hzL (hηΩ z (List.mem_toFinset.mp hzη))
  have hview : Env.OuterFramesViewFrozen Γ₁ (Ω.update i out) := by
    have h : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω) := hinv.core.outerView
    rw [Env.consAnonList_nil] at h
    exact h.of_subset subset_rfl hX
      (fun y v hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω _ out hlt] at hmem)
  have hkept : Env.OuterFramesInitsKept Γ₁ (Ω.update i out) := by
    have h : Env.OuterFramesInitsKept Γ (Env.consAnonList [] Ω) := hinv.core.outerKept
    rw [Env.consAnonList_nil] at h
    exact h.of_subset subset_rfl hX
      (fun y v hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω _ out hlt] at hmem)
  have hfresh : ∀ η ∈ (Value.adt T c true none τs outs [] none).hiddenLists,
      ∀ (q : Path) (T' : String) (n' : Nat) (c' : Bool)
        (a' : Option (List (Option Lifetime))) (t' : List BC.Value) (u' : List Value)
        (ηs' : List Lifetime) (p' : Option BC.Value),
        EnvRead Ω q (.adt T' n' c' a' t' u' ηs' p') → η ∈ ηs' →
          (⟨i, P⟩ : Path).IsPrefix q := by
    intro η hη q T' n' c' a' t' u' ηs' p' hrq hηq
    obtain ⟨k, S, T₂, n₂, c₂, a₂, t₂, u₂, ηs₂, p₂, hr₂, hm₂⟩ :=
      unfold_lists_below hlenO hkO hwfLists hη
    have hr₂' := hr.append hr₂
    by_contra hnp
    have hne : q ≠ (⟨i, P⟩ : Path) ++ (.field k :: S) :=
      fun he => hnp (he ▸ ⟨rfl, List.prefix_append _ _⟩)
    have hdis := (hlistsΩ _ _ _ _ _ _ _ _ _ hr₂').2.2 q _ _ _ _ _ _ _ _ hrq hne
    exact Lifetimes.not_mem_of_inter_empty hdis (List.mem_toFinset.mpr hm₂)
      (List.mem_toFinset.mpr hηq)
  have hEW : EnvWrite Ω ⟨i, P⟩ (.adt T c true none τs outs [] none) (Ω.update i out) :=
    .base hlook hw rfl
  have hL : Env.ListsIn Γ.hidden (Ω.update i out) :=
    hlistsΩ.write hEW hTwf (hTsub.trans (hlistsΩ.read hr).2) hfresh
  have hlists₁ : Env.ListsIn Γ₁.hidden (Ω.update i out) := by
    intro q T' n' c' a' t' u' ηs' p' hrq
    obtain ⟨hsub', hnd', hdis'⟩ := hL q T' n' c' a' t' u' ηs' p' hrq
    refine ⟨fun z hz => Finset.mem_sdiff.mpr ⟨hsub' hz, fun hzη => ?_⟩, hnd', hdis'⟩
    rcases EnvWrite.adtRead_cases hEW hrq with ⟨hnp, u₀, hr₀⟩ | ⟨S, hq, hS⟩
    · have hne : q ≠ ⟨i, P⟩ := fun he => hnp (he ▸ ⟨rfl, List.prefix_refl _⟩)
      exact Lifetimes.not_mem_of_inter_empty (hηdis q _ _ _ _ _ _ _ _ hr₀ hne) hzη hz
    · have hzT : z ∈ (Value.adt T c true none τs outs [] none).hiddenLists :=
        Value.mem_hiddenLists.mpr ⟨S, T', n', c', a', t', u', ηs', p', hS,
          List.mem_toFinset.mp hz⟩
      obtain ⟨k, S', T₂, n₂, c₂, a₂, t₂, u₂, ηs₂, p₂, hr₂, hm₂⟩ :=
        unfold_lists_below hlenO hkO hwfLists hzT
      have hne : (⟨i, P⟩ : Path) ++ (.field k :: S') ≠ ⟨i, P⟩ := by
        intro he
        have hl : (P ++ (PathElem.field k :: S')).length = P.length :=
          congrArg (fun q : Path => q.projs.length) he
        simp at hl
      exact Lifetimes.not_mem_of_inter_empty
        (hηdis _ _ _ _ _ _ _ _ _ (hr.append hr₂) hne) hzη (List.mem_toFinset.mpr hm₂)
  have hcl : (Value.adt T c false (some αs) τs vs ηs τ_h_0?).toBC.Closed :=
    hwfw.toBC_closed
  have hlft : (Value.adt T c true none τs outs [] none).toBC.lifetimes ⊆
      (Value.adt T c false (some αs) τs vs ηs τ_h_0?).toBC.lifetimes ∪ ηs.toFinset := by
    rw [htoT]
    simp only [Value.toBC] at hcl ⊢
    exact BC.Value.cons_fieldTypes_exists_lifetimes_subset hD hT hcl
  have hnamed₁ : ∀ (y : String) (v : Value), (.named y, v) ∈ (Ω.update i out).bindings →
      v.toBC.lifetimes ∩ Γ₁.hidden = ∅ := by
    intro y v hm
    rw [Env.bindings_update Ω i out hget] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | he
    · refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      exact Lifetimes.not_mem_of_inter_empty (hhid.2.2 y v hm) hz₁
        (Finset.mem_sdiff.mp hz₂).1
    · injection he with hb hv
      subst hv
      have hold := hhid.2.2 x root hmemRoot
      have hsubL := hw.toBC_lifetimes_subset_of (S := ηs.toFinset) hrootRead hlft
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzH, hzη⟩ := Finset.mem_sdiff.mp hz₂
      rcases Finset.mem_union.mp (hsubL hz₁) with h | h
      · exact Lifetimes.not_mem_of_inter_empty hold h hzH
      · exact hzη h
  have hctx₁ : Γ₁.HiddenCtxWf :=
    hhid.ctxWf.subtypeExists (Α := ∅) (C := ∅) (Finset.empty_subset _)
      (Finset.empty_inter _) (fun z hz => hηH hz) (by simp) hrec
  have hhid' : Env.HiddenWf Γ₁ (Ω.update i out) := ⟨hctx₁, hlists₁, hnamed₁⟩
  have hi' := hbindings.simInvariant_of_permissive_hiddenWf hD hwf₁.mono_allowDead
    (Env.AnonDroppable.of_toLftCtx_eq heq hinv.core.anonDroppable) hcc hacyc hview hkept hhid'
  have hal' : Env.AllValidLifetimes Γ₁ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive.allLive
  have hsubΩ : EnvSubtype D Δ Γ₁ Ω (Ω.update i out) :=
    hbindings.envSubtype (Env.frames_update _ _ _).symm
  refine ⟨outs, out, ?_, hi', hw, htoT, hlenO, hηnd, hηH, hηlen, hsubΩ⟩
  exact Reorg.single (DirectReorg.subtypeExists (Α := ∅) (Β := ηs.toFinset) (C := ∅)
    (Γ₁ := Γ₁) (Finset.empty_subset _) (Finset.empty_inter _) (fun z hz => hηH hz)
    (fun _ _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) (by simp) hrec
    hsubΩ hal' rfl)

end BorrowCheck.LLBCA

end
