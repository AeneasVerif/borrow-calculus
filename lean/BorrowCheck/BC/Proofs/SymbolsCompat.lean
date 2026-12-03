module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.OpenMap
public import BorrowCheck.BC.Proofs.HR.LCv

@[expose] public section

namespace BorrowCheck.BC

/-- Renaming symbolic ids commutes with opening a binder. -/
theorem Ty.substSymbolicIds_openLft (σ : SymbolicId → SymbolicId)
    (βs : List (Option Lifetime)) (v : Ty) (k : Nat) :
    (v.open βs k).substSymbolicIds σ = (v.substSymbolicIds σ).open βs k := by
  induction v using Ty.induct_open generalizing k with
  | lit => simp only [Ty.open, Ty.substSymbolicIds]
  | var => simp only [Ty.open, Ty.substSymbolicIds]
  | tuple vs ih =>
      simp only [Ty.open, Ty.substSymbolicIds, List.map_map, Ty.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv k
  | mutBorrow α p c ihp ihc => simp only [Ty.open, Ty.substSymbolicIds, ihp, ihc]
  | shrBorrow α v ih => simp only [Ty.open, Ty.substSymbolicIds, ih]
  | mutLoan α v ih => simp only [Ty.open, Ty.substSymbolicIds, ih]
  | shrLoan α v ih => simp only [Ty.open, Ty.substSymbolicIds, ih]
  | resBorrow α p β f ihp ihf => simp only [Ty.open, Ty.substSymbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.open, Ty.substSymbolicIds, ihp, ihc, ihf]
  | box v ih => simp only [Ty.open, Ty.substSymbolicIds, ih]
  | adt T αs vs ih =>
      simp only [Ty.open, Ty.substSymbolicIds, List.map_map, Ty.adt.injEq, true_and]
      exact List.map_congr_left fun v hv => ih v hv k
  | cons T n ts vs iht ihv =>
      simp only [Ty.open, Ty.substSymbolicIds, List.map_map, Ty.cons.injEq, true_and]
      exact List.map_congr_left fun v hv => ihv v hv k
  | bot v _ => simp only [Ty.open, Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih _ =>
      simp only [Ty.open, Ty.substSymbolicIds, List.map_map, Ty.fnPtr.injEq, true_and,
        ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv (k + 1), trivial⟩
  | symbolic s l => simp only [Ty.open, Ty.substSymbolicIds]
  | ifThenElse s a b iha ihb => simp only [Ty.open, Ty.substSymbolicIds, iha, ihb]
  | variants T τs V _ ihV =>
      simp only [Ty.open_variants, Ty.substSymbolicIds_variants]
      rw [Variants.map_optMap_comm fun υs hυs => by
        simp only [List.map_map]
        exact List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k]

/-- Renaming symbolic ids commutes with closing a binder. -/
theorem Ty.substSymbolicIds_closeLft (σ : SymbolicId → SymbolicId)
    (βs : List Lifetime) (v : Ty) (k : Nat) :
    (v.close βs k).substSymbolicIds σ = (v.substSymbolicIds σ).close βs k := by
  induction v using Ty.induct generalizing k with
  | lit => simp only [Ty.close, Ty.substSymbolicIds]
  | var => simp only [Ty.close, Ty.substSymbolicIds]
  | tuple vs ih =>
      simp only [Ty.close, Ty.substSymbolicIds, List.map_map, Ty.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv k
  | mutBorrow α p c ihp ihc => simp only [Ty.close, Ty.substSymbolicIds, ihp, ihc]
  | shrBorrow α v ih => simp only [Ty.close, Ty.substSymbolicIds, ih]
  | mutLoan α v ih => simp only [Ty.close, Ty.substSymbolicIds, ih]
  | shrLoan α v ih => simp only [Ty.close, Ty.substSymbolicIds, ih]
  | resBorrow α p β f ihp ihf => simp only [Ty.close, Ty.substSymbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.close, Ty.substSymbolicIds, ihp, ihc, ihf]
  | box v ih => simp only [Ty.close, Ty.substSymbolicIds, ih]
  | adt T αs vs ih =>
      simp only [Ty.close, Ty.substSymbolicIds, List.map_map, Ty.adt.injEq, true_and]
      exact List.map_congr_left fun v hv => ih v hv k
  | cons T n ts vs iht ihv =>
      simp only [Ty.close, Ty.substSymbolicIds, List.map_map, Ty.cons.injEq, true_and]
      exact List.map_congr_left fun v hv => ihv v hv k
  | bot v _ => simp only [Ty.close, Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.close, Ty.substSymbolicIds, List.map_map, Ty.fnPtr.injEq, true_and,
        ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv (k + 1), trivial⟩
  | symbolic s l => simp only [Ty.close, Ty.substSymbolicIds]
  | ifThenElse s a b iha ihb => simp only [Ty.close, Ty.substSymbolicIds, iha, ihb]
  | variants T τs V _ ihV =>
      simp only [Ty.close_variants, Ty.substSymbolicIds_variants]
      rw [Variants.map_optMap_comm fun υs hυs => by
        simp only [List.map_map]
        exact List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k]

theorem Ty.substSymbolicIds_closeBody (σ : SymbolicId → SymbolicId)
    (βs : List Lifetime) (v : Ty) :
    (v.close βs).substSymbolicIds σ = (v.substSymbolicIds σ).close βs :=
  Ty.substSymbolicIds_closeLft σ βs v 0

/-- Renaming symbolic ids does not change the lifetimes of a value. -/
theorem Ty.lifetimes_substSymbolicIds (σ : SymbolicId → SymbolicId) (v : Ty) :
    (v.substSymbolicIds σ).lifetimes = v.lifetimes := by
  have hlist : ∀ τs : List Ty,
      (∀ τ ∈ τs, (τ.substSymbolicIds σ).lifetimes = τ.lifetimes) →
      (τs.map (Ty.substSymbolicIds σ)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using Ty.induct with
  | lit => simp only [Ty.substSymbolicIds]
  | var => simp only [Ty.substSymbolicIds]
  | tuple vs ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.substSymbolicIds, Ty.lifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, ih]
  | mutLoan α v ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, ih]
  | shrLoan α v ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, ih]
  | resBorrow α p β f ihp ihf => simp only [Ty.substSymbolicIds, Ty.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.substSymbolicIds, Ty.lifetimes, ihp, ihc, ihf]
  | box v ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, ih]
  | adt T αs vs ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, hlist vs ih]
  | cons T n ts vs iht ihv => simp only [Ty.substSymbolicIds, Ty.lifetimes, hlist vs ihv]
  | bot v _ => simp only [Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih => simp only [Ty.substSymbolicIds, Ty.lifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [Ty.substSymbolicIds, Ty.lifetimes]
  | ifThenElse s a b iha ihb => simp only [Ty.substSymbolicIds, Ty.lifetimes, iha, ihb]
  | variants T τs V _ ihV =>
      rw [Ty.substSymbolicIds_variants, Ty.lifetimes_variants, Ty.lifetimes_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hυs => hlist υs (ihV υs hυs)

/-- Symbol interpretation preserves the layout of a value whose lifetime-insensitive
part is well formed and whose lifetimes outside the layout annotations are not
bound, including unchanged bottom and constructor layout annotations. -/
theorem Ty.WellFormedL.compat_substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx}
    {v : Ty} (hw : v.WellFormedL D Δ) (hcl : v.LCv []) (σ : SymbolicId → SymbolicId) :
    Compat D v (v.substSymbolicIds σ) := by
  revert hw hcl
  induction v using Ty.induct_open with
  | lit l => intro _ _; simp only [Ty.substSymbolicIds]; exact .refl
  | var a => intro _ _; simp only [Ty.substSymbolicIds]; exact .refl
  | tuple vs ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.tuple_iff] at hw
      simp only [Ty.LCv, Tys.LCv_iff] at hcl
      apply Compat.tuple rfl rfl (List.length_map ..).symm
      intro i hi
      simpa only [List.getElem_map] using ih vs[i] (List.getElem_mem hi)
        (hw _ (List.getElem_mem hi)) (hcl _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.mutBorrow_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl rfl (ihp hw.2.1 hcl.2.1) (ihc hw.2.2 hcl.2.2)
  | shrBorrow α v ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.shrBorrow_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrBorrow rfl rfl (ih hw hcl.2)
  | mutLoan α v ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.mutLoan_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact (Compat.mutLoan rfl (ih hw hcl.2)).trans (Compat.mutLoan rfl (.refl)).symm
  | shrLoan α v ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.shrLoan_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact (Compat.shrLoan rfl (ih hw hcl.2)).trans (Compat.shrLoan rfl (.refl)).symm
  | resBorrow α p β f ihp ihf =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.resBorrow_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hcl.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2 hcl.2.2.2)
        (ihp hw.2.1 hcl.2.1))).trans (Compat.resBorrow rfl (.refl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.resLoan_iff] at hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl.1
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hcl.2.2.2.1
      have hp := ihp hw.2.2.1 hcl.2.1
      have hc := ihc hw.2.2.2.1 hcl.2.2.1
      have hf := ihf hw.2.2.2.2 hcl.2.2.2.2
      have hpc := hp.symm.trans (hw.1.trans hc)
      have hcf := hc.symm.trans (hw.1.symm.trans (hw.2.1.trans hf))
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hc).trans
        (Compat.resLoan rfl hpc hcf (.refl)).symm
  | box v ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.box_iff] at hw
      exact .box rfl rfl (ih hw hcl)
  | adt T αs vs ih =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.adt_iff] at hw
      have hcl₂ := Tys.LCv_iff.mp hcl.2
      have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id αs]
        exact List.map_congr_left fun α hαm =>
          (LftVar.ofOpt_toFree?_of_closed (hcl.1 α hαm)).symm
      rw [hfree]
      apply Compat.adt rfl rfl rfl (List.length_map ..).symm
      intro i hi
      simpa only [List.getElem_map] using
        ih vs[i] (List.getElem_mem hi) (hw.2 _ (List.getElem_mem hi)) (hcl₂ _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ :=
        Ty.WellFormedL.cons_iff.mp hw
      let αs : List (Option Lifetime) := List.replicate T_d.lifetimes.length none
      have hcl' := Tys.LCv_iff.mp hcl
      have hfold : Compat D (.cons T n ts vs) (.adt T (αs.map LftVar.ofOpt) ts) := by
        refine .consAdtOld rfl rfl hd (List.length_replicate ..) rfl
          (fun _ _ => .refl) hn rfl hfields.symm ?_ hlen.symm
        intro i hi
        exact (hcompat i (by omega) hi).symm
      have hrenamed : Compat D (.cons T n ts (vs.map (Ty.substSymbolicIds σ)))
          (.adt T (αs.map LftVar.ofOpt) ts) := by
        refine .consAdtOld rfl rfl hd (List.length_replicate ..) rfl
          (fun _ _ => .refl) hn rfl ?_ ?_ hlen.symm
        · simpa only [List.length_map] using hfields.symm
        · intro i hi
          have hiv : i < vs.length := by simpa only [List.length_map] using hi
          have hvi := ihv vs[i] (List.getElem_mem hiv) (hvalues vs[i] (List.getElem_mem hiv))
            (hcl' vs[i] (List.getElem_mem hiv))
          simpa only [List.getElem_map] using hvi.symm.trans
            (hcompat i (by omega) hiv).symm
      exact hfold.trans hrenamed.symm
  | bot v _ => intro _ _; simp only [Ty.substSymbolicIds]; exact .refl
  | fnPtr n C τs τ _ _ ihopen =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.fnPtr_iff] at hw
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := hw
      have hlen' : (βs.map some).length = n := by simp [hlen]
      have hτsc := Tys.LCv_iff.mp hcl.2.1
      refine Compat.fnPtr rfl rfl hlen hlen (List.length_map ..).symm hC hC ?_ ?_
      · intro k hk
        have h := (ihopen 0 (βs.map some)).1 τs[k] (List.getElem_mem hk)
          (hτs _ (List.getElem_mem hk)) (Ty.LCv_openBody hlen' (hτsc _ (List.getElem_mem hk)))
        simpa only [List.getElem_map, Ty.substSymbolicIds_openLft] using h
      · have h := (ihopen 0 (βs.map some)).2 hτ (Ty.LCv_openBody hlen' hcl.2.2)
        simpa only [Ty.substSymbolicIds_openLft] using h
  | symbolic s l =>
      intro _ _
      simp only [Ty.substSymbolicIds]
      exact (Compat.symbolic rfl (.refl)).trans (Compat.symbolic rfl (.refl)).symm
  | ifThenElse s a b iha ihb =>
      intro hw hcl
      simp only [Ty.substSymbolicIds]
      rw [Ty.WellFormedL.ifThenElse_iff] at hw
      have ha := iha hw.2.1 hcl.1
      have hb := ihb hw.2.2 hcl.2
      exact (Compat.ifThenElse rfl ha (hw.1.symm.trans ha)).trans
        (Compat.ifThenElse rfl (.refl) (hb.symm.trans (hw.1.symm.trans ha))).symm
  | variants T τs V _ ihV =>
      intro hw hcl
      rw [Ty.substSymbolicIds_variants]
      have hcl' := Variants.LCv_iff.mp hcl
      obtain ⟨-, ⟨T_d, hd, hlen, hV, hne, hfields, hcompat⟩, hvalues⟩ :=
        Ty.WellFormedL.variants_iff.mp hw
      let αs : List (Option Lifetime) := List.replicate T_d.lifetimes.length none
      have hfold : Compat D (.variants T τs V) (.adt T (αs.map LftVar.ofOpt) τs) :=
        .variantsAdt rfl rfl hd (List.length_replicate ..) rfl hlen.symm (fun _ _ => .refl)
          hV.symm hne rfl (fun n υs h => (hfields n υs h).symm)
          (fun n υs h k hk hk' => (hcompat n υs h k hk hk').symm)
      have hrenamed : Compat D
          (.variants T τs (V.map (Option.map (List.map (Ty.substSymbolicIds σ)))))
          (.adt T (αs.map LftVar.ofOpt) τs) := by
        refine .variantsAdt rfl rfl hd (List.length_replicate ..) rfl hlen.symm
          (fun _ _ => .refl) (by simpa using hV.symm) (Variants.exists_ne_none_map_optMap hne)
          rfl (fun n υs h => ?_)
          (fun n υs h k hk hk' => ?_)
        · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
          simpa using (hfields n υs₀ h₀).symm
        · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
          have hk₀ : k < υs₀.length := by simpa using hk
          have hmem := Variants.lookup_mem h₀
          have hvi := ihV υs₀ hmem υs₀[k] (List.getElem_mem hk₀)
            (hvalues υs₀ hmem _ (List.getElem_mem hk₀)) (hcl' υs₀ hmem _ (List.getElem_mem hk₀))
          rw [List.getElem_map]
          exact hvi.symm.trans (hcompat n υs₀ h₀ k hk₀ hk').symm
      exact hfold.trans hrenamed.symm

/-- Symbol interpretation preserves the layout of a well-formed value. -/
theorem Ty.WellFormed.compat_substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx}
    {v : Ty} (hw : v.WellFormed D Δ) (σ : SymbolicId → SymbolicId) :
    Compat D v (v.substSymbolicIds σ) :=
  hw.toL.compat_substSymbolicIds (Ty.ClosedIn.toLCv hw.closed) σ

theorem Compat.substSymbolicIds_right {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : Compat D v w) (hw : w.WellFormed D Δ) (σ : SymbolicId → SymbolicId) :
    Compat D v (w.substSymbolicIds σ) :=
  h.trans (hw.compat_substSymbolicIds σ)

theorem Compat.substSymbolicIds_left {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (σ : SymbolicId → SymbolicId) :
    Compat D (v.substSymbolicIds σ) w :=
  (hv.compat_substSymbolicIds σ).symm.trans h

theorem Compat.substSymbolicIdsRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : Compat D v w) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) (σ : SymbolicId → SymbolicId) :
    Compat D (v.substSymbolicIds σ) (w.substSymbolicIds σ) :=
  (hv.compat_substSymbolicIds hcv σ).symm.trans (h.trans (hw.compat_substSymbolicIds hcw σ))

theorem Compat.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (σ : SymbolicId → SymbolicId) :
    Compat D (v.substSymbolicIds σ) (w.substSymbolicIds σ) :=
  (h.substSymbolicIds_left hv σ).substSymbolicIds_right hw σ

/-- Symbol interpretation preserves local closure. -/
theorem Ty.ClosedIn.substSymbolicIds (σ : SymbolicId → SymbolicId) {A : List Nat} {v : Ty}
    (hv : v.ClosedIn A) : (v.substSymbolicIds σ).ClosedIn A := by
  suffices key : ∀ (A : List Nat), v.ClosedIn A → (v.substSymbolicIds σ).ClosedIn A from key A hv
  apply Ty.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.ClosedIn A → (v.substSymbolicIds σ).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat), Tys.ClosedIn A vs →
      Tys.ClosedIn A (vs.map (Ty.substSymbolicIds σ)))
    (motive_3 := fun V => ∀ (A : List Nat), Variants.ClosedIn A V →
      Variants.ClosedIn A (V.map (Option.map (List.map (Ty.substSymbolicIds σ)))))
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.ClosedIn A υs? →
      OptTys.ClosedIn A (υs?.map (List.map (Ty.substSymbolicIds σ))))
    (t := v)
  case lit =>
    intro l A h
    simpa only [Ty.substSymbolicIds] using h
  case var =>
    intro a A h
    simpa only [Ty.substSymbolicIds] using h
  case symbolic =>
    intro s l A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn]
  case tuple =>
    intro vs ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ih _ h
  case bot =>
    intro v ih A h
    simpa only [Ty.substSymbolicIds] using h
  case adt =>
    intro T αs vs ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ihv _ h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds, Ty.ClosedIn]
    exact ⟨iha _ h.1, ihb _ h.2⟩
  case variants =>
    intro T τs V ih ihV A h
    rw [Ty.ClosedIn] at h
    rw [Ty.substSymbolicIds_variants, Ty.ClosedIn]
    exact ⟨h.1, ihV _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Tys.ClosedIn] at h
    rw [List.map_cons, Tys.ClosedIn]
    exact ⟨ih _ h.1, iht _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro υs? V h₀ h A hc
    simp only [Variants.ClosedIn, List.map_cons] at hc ⊢
    exact ⟨h₀ _ hc.1, h _ hc.2⟩
  case none =>
    intro A h
    exact h
  case some =>
    intro υs ih A hc
    simp only [OptTys.ClosedIn, Option.map_some] at hc ⊢
    exact ih _ hc


/-- `Ty.ClosedIn.substSymbolicIds` for lists; used by `lcv_close`. -/
theorem Tys.ClosedIn.map_substSymbolicIds (σ : SymbolicId → SymbolicId) {A : List Nat}
    {vs : List Ty} (h : Tys.ClosedIn A vs) :
    Tys.ClosedIn A (vs.map (Ty.substSymbolicIds σ)) := by
  refine Tys.LC_iff.mpr fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact (Tys.LC_iff.mp h v hv).substSymbolicIds σ

/-- Symbol interpretation preserves the lifetime-insensitive part of
    well-formedness. -/
theorem Ty.WellFormedL.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v : Ty}
    (hw : v.WellFormedL D Δ) (hcl : v.LCv []) (σ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds σ).WellFormedL D Δ := by
  revert hw hcl
  induction v using Ty.induct_open with
  | lit l => intro hw _; simpa only [Ty.substSymbolicIds] using hw
  | var a => intro hw _; simpa only [Ty.substSymbolicIds] using hw
  | tuple vs ih =>
      intro hw hcl
      rw [Ty.substSymbolicIds, Ty.WellFormedL.tuple_iff]
      rw [Ty.WellFormedL.tuple_iff] at hw
      simp only [Ty.LCv, Tys.LCv_iff] at hcl
      intro w hmem
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
      exact ih v hv (hw v hv) (hcl v hv)
  | mutBorrow α p c ihp ihc =>
      intro hw hcl
      rw [Ty.WellFormedL.mutBorrow_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.substSymbolicIdsRec hw.1 hw.2.1 hw.2.2 hcl.2.1 hcl.2.2 σ, ihp hw.2.1 hcl.2.1,
        ihc hw.2.2 hcl.2.2⟩
  | shrBorrow α v ih =>
      intro hw hcl
      rw [Ty.WellFormedL.shrBorrow_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.shrBorrow_iff]
      exact ih hw hcl.2
  | mutLoan α v ih =>
      intro hw hcl
      rw [Ty.WellFormedL.mutLoan_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.mutLoan_iff]
      exact ih hw hcl.2
  | shrLoan α v ih =>
      intro hw hcl
      rw [Ty.WellFormedL.shrLoan_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.shrLoan_iff]
      exact ih hw hcl.2
  | resBorrow α p β f ihp ihf =>
      intro hw hcl
      rw [Ty.WellFormedL.resBorrow_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.resBorrow_iff]
      exact ⟨Compat.substSymbolicIdsRec hw.1 hw.2.1 hw.2.2 hcl.2.1 hcl.2.2.2 σ, ihp hw.2.1 hcl.2.1,
        ihf hw.2.2 hcl.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hcl
      rw [Ty.WellFormedL.resLoan_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.resLoan_iff]
      exact ⟨Compat.substSymbolicIdsRec hw.1 hw.2.2.1 hw.2.2.2.1 hcl.2.1 hcl.2.2.1 σ,
        Compat.substSymbolicIdsRec hw.2.1 hw.2.2.1 hw.2.2.2.2 hcl.2.1 hcl.2.2.2.2 σ,
        ihp hw.2.2.1 hcl.2.1, ihc hw.2.2.2.1 hcl.2.2.1, ihf hw.2.2.2.2 hcl.2.2.2.2⟩
  | box v ih =>
      intro hw hcl
      rw [Ty.substSymbolicIds, Ty.WellFormedL.box_iff]
      exact ih (Ty.WellFormedL.box_iff.mp hw) hcl
  | adt T αs vs ih =>
      intro hw hcl
      have hcl₂ := Tys.LCv_iff.mp hcl.2
      rw [Ty.WellFormedL.adt_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.adt_iff]
      obtain ⟨⟨T_d, hd, hα, hτ⟩, hargs⟩ := hw
      refine ⟨⟨T_d, hd, hα, ?_⟩, ?_⟩
      · simpa only [List.length_map] using hτ
      · intro w hmem
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
        exact ih v hv (hargs v hv) (hcl₂ v hv)
  | cons T n ts vs iht ihv =>
      intro hw hcl
      have hcl' := Tys.LCv_iff.mp hcl
      rw [Ty.WellFormedL.cons_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.cons_iff]
      obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ := hw
      refine ⟨hargs, ⟨T_d, hd, hlen, hn, ?_, ?_⟩, ?_⟩
      · simpa only [List.length_map] using hfields
      · intro i hi hiv
        have hiv' : i < vs.length := by simpa only [List.length_map] using hiv
        simpa only [List.getElem_map] using
          (hcompat i hi hiv').trans ((hvalues vs[i] (List.getElem_mem hiv')).compat_substSymbolicIds
            (hcl' vs[i] (List.getElem_mem hiv')) σ)
      · intro w hmem
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
        exact ihv v hv (hvalues v hv) (hcl' v hv)
  | bot v _ => intro hw _; simpa only [Ty.substSymbolicIds] using hw
  | fnPtr n C τs τ _ _ ihopen =>
      intro hw hcl
      rw [Ty.WellFormedL.fnPtr_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.fnPtr_iff]
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := hw
      have hlen' : (βs.map some).length = n := by simp [hlen]
      have hτsc := Tys.LCv_iff.mp hcl.2.1
      refine ⟨βs, hlen, hC, ?_, ?_⟩
      · intro w hmem
        obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hmem
        have h := (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
          (Ty.LCv_openBody hlen' (hτsc τ' hτ'))
        simpa only [Ty.substSymbolicIds_openLft] using h
      · have h := (ihopen 0 (βs.map some)).2 hτ (Ty.LCv_openBody hlen' hcl.2.2)
        simpa only [Ty.substSymbolicIds_openLft] using h
  | symbolic s l => intro _ _; simp only [Ty.substSymbolicIds, Ty.WellFormedL.symbolic_iff]
  | ifThenElse s a b iha ihb =>
      intro hw hcl
      rw [Ty.WellFormedL.ifThenElse_iff] at hw
      rw [Ty.substSymbolicIds, Ty.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.substSymbolicIdsRec hw.1 hw.2.1 hw.2.2 hcl.1 hcl.2 σ, iha hw.2.1 hcl.1,
        ihb hw.2.2 hcl.2⟩
  | variants T τs V _ ihV =>
      intro hw hcl
      have hcl' := Variants.LCv_iff.mp hcl
      rw [Ty.WellFormedL.variants_iff] at hw
      rw [Ty.substSymbolicIds_variants, Ty.WellFormedL.variants_iff]
      obtain ⟨hargs, ⟨T_d, hd, hlen, hV, hne, hfields, hcompat⟩, hvalues⟩ := hw
      refine ⟨hargs, ⟨T_d, hd, hlen, by simpa using hV, Variants.exists_ne_none_map_optMap hne,
        fun n υs h => ?_,
        fun n υs h k hk hk' => ?_⟩, ?_⟩
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hfields n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        have hk₀ : k < υs₀.length := by simpa using hk
        have hmem := Variants.lookup_mem h₀
        simpa only [List.getElem_map] using (hcompat n υs₀ h₀ k hk₀ hk').trans
          ((hvalues υs₀ hmem _ (List.getElem_mem hk₀)).compat_substSymbolicIds
            (hcl' υs₀ hmem _ (List.getElem_mem hk₀)) σ)
      · rw [Variants.forall_mem_map_optMap]
        exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hvalues υs hυs υ hυ) (hcl' υs hυs υ hυ)

theorem Ty.substSymbolicIds_openBody (ρ : SymbolicId → SymbolicId)
    (βs : List (Option Lifetime)) (τ : Ty) :
    (τ.open βs).substSymbolicIds ρ = (τ.substSymbolicIds ρ).open βs :=
  Ty.substSymbolicIds_openLft ρ βs τ 0

/-- Symbol interpretation preserves well-formed layouts. -/
theorem Ty.WellFormedLayout.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v : Ty}
    (hw : v.WellFormedLayout D Δ) (σ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds σ).WellFormedLayout D Δ :=
  (hw.toL.substSymbolicIds (Ty.ClosedIn.toLCv (hw.closed _)) σ).toLayout
    ((hw.closed _).substSymbolicIds σ)

/-- Symbol interpretation preserves well-formedness. -/
theorem Ty.WellFormed.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v : Ty}
    (hw : v.WellFormed D Δ) (σ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds σ).WellFormed D Δ :=
  (hw.toL.substSymbolicIds (Ty.ClosedIn.toLCv hw.closed) σ).toWF (hw.closed.substSymbolicIds σ)

end BorrowCheck.BC

end
