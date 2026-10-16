module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- Renaming symbols commutes with opening a binder. -/
theorem Value.substSymbols_openLft (σ : SymbolId → SymbolId)
    (βs : List (Option Lifetime)) (v : Value) (k : Nat) :
    (v.openLft k βs).substSymbols σ = (v.substSymbols σ).openLft k βs := by
  induction v using Value.induct_open generalizing k with
  | lit => simp only [Value.openLft, Value.substSymbols]
  | var => simp only [Value.openLft, Value.substSymbols]
  | tuple vs ih =>
      simp only [Value.openLft, Value.substSymbols, List.map_map, Value.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv k
  | mutBorrow α p c ihp ihc => simp only [Value.openLft, Value.substSymbols, ihp, ihc]
  | shrBorrow α v ih => simp only [Value.openLft, Value.substSymbols, ih]
  | mutLoan α v ih => simp only [Value.openLft, Value.substSymbols, ih]
  | shrLoan α v ih => simp only [Value.openLft, Value.substSymbols, ih]
  | resBorrow α p β f ihp ihf => simp only [Value.openLft, Value.substSymbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.openLft, Value.substSymbols, ihp, ihc, ihf]
  | box v ih => simp only [Value.openLft, Value.substSymbols, ih]
  | adt T αs vs ih =>
      simp only [Value.openLft, Value.substSymbols, List.map_map, Value.adt.injEq, true_and]
      exact List.map_congr_left fun v hv => ih v hv k
  | cons T n ts vs iht ihv =>
      simp only [Value.openLft, Value.substSymbols, List.map_map, Value.cons.injEq, true_and]
      exact List.map_congr_left fun v hv => ihv v hv k
  | bot v _ => simp only [Value.openLft, Value.substSymbols]
  | fnPtr n C τs τ ihs ih _ =>
      simp only [Value.openLft, Value.substSymbols, List.map_map, Value.fnPtr.injEq, true_and,
        ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv (k + 1), trivial⟩
  | symbolic s l => simp only [Value.openLft, Value.substSymbols]
  | ifThenElse s a b iha ihb => simp only [Value.openLft, Value.substSymbols, iha, ihb]

/-- Renaming symbols commutes with closing a binder. -/
theorem Value.substSymbols_closeLft (σ : SymbolId → SymbolId)
    (βs : List Lifetime) (v : Value) (k : Nat) :
    (v.closeLft k βs).substSymbols σ = (v.substSymbols σ).closeLft k βs := by
  induction v using Value.induct generalizing k with
  | lit => simp only [Value.closeLft, Value.substSymbols]
  | var => simp only [Value.closeLft, Value.substSymbols]
  | tuple vs ih =>
      simp only [Value.closeLft, Value.substSymbols, List.map_map, Value.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv k
  | mutBorrow α p c ihp ihc => simp only [Value.closeLft, Value.substSymbols, ihp, ihc]
  | shrBorrow α v ih => simp only [Value.closeLft, Value.substSymbols, ih]
  | mutLoan α v ih => simp only [Value.closeLft, Value.substSymbols, ih]
  | shrLoan α v ih => simp only [Value.closeLft, Value.substSymbols, ih]
  | resBorrow α p β f ihp ihf => simp only [Value.closeLft, Value.substSymbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.closeLft, Value.substSymbols, ihp, ihc, ihf]
  | box v ih => simp only [Value.closeLft, Value.substSymbols, ih]
  | adt T αs vs ih =>
      simp only [Value.closeLft, Value.substSymbols, List.map_map, Value.adt.injEq, true_and]
      exact List.map_congr_left fun v hv => ih v hv k
  | cons T n ts vs iht ihv =>
      simp only [Value.closeLft, Value.substSymbols, List.map_map, Value.cons.injEq, true_and]
      exact List.map_congr_left fun v hv => ihv v hv k
  | bot v _ => simp only [Value.closeLft, Value.substSymbols]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.closeLft, Value.substSymbols, List.map_map, Value.fnPtr.injEq, true_and,
        ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv (k + 1), trivial⟩
  | symbolic s l => simp only [Value.closeLft, Value.substSymbols]
  | ifThenElse s a b iha ihb => simp only [Value.closeLft, Value.substSymbols, iha, ihb]

theorem Value.substSymbols_closeBody (σ : SymbolId → SymbolId)
    (βs : List Lifetime) (v : Value) :
    (v.closeBody βs).substSymbols σ = (v.substSymbols σ).closeBody βs :=
  Value.substSymbols_closeLft σ βs v 0

/-- Renaming symbols does not change the lifetimes of a value. -/
theorem Value.allLifetimes_substSymbols (σ : SymbolId → SymbolId) (v : Value) :
    (v.substSymbols σ).allLifetimes = v.allLifetimes := by
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, (τ.substSymbols σ).allLifetimes = τ.allLifetimes) →
      (τs.map (Value.substSymbols σ)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using Value.induct with
  | lit => simp only [Value.substSymbols]
  | var => simp only [Value.substSymbols]
  | tuple vs ih => simp only [Value.substSymbols, Value.allLifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Value.substSymbols, Value.allLifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [Value.substSymbols, Value.allLifetimes, ih]
  | mutLoan α v ih => simp only [Value.substSymbols, Value.allLifetimes, ih]
  | shrLoan α v ih => simp only [Value.substSymbols, Value.allLifetimes, ih]
  | resBorrow α p β f ihp ihf => simp only [Value.substSymbols, Value.allLifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.substSymbols, Value.allLifetimes, ihp, ihc, ihf]
  | box v ih => simp only [Value.substSymbols, Value.allLifetimes, ih]
  | adt T αs vs ih => simp only [Value.substSymbols, Value.allLifetimes, hlist vs ih]
  | cons T n ts vs iht ihv => simp only [Value.substSymbols, Value.allLifetimes, hlist vs ihv]
  | bot v _ => simp only [Value.substSymbols]
  | fnPtr n C τs τ ihs ih => simp only [Value.substSymbols, Value.allLifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [Value.substSymbols, Value.allLifetimes]
  | ifThenElse s a b iha ihb => simp only [Value.substSymbols, Value.allLifetimes, iha, ihb]

/-- Symbol interpretation preserves the layout of a value whose lifetime-insensitive
part is well formed, including unchanged bottom and constructor layout annotations. -/
theorem Value.WellFormedL.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormedL D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) := by
  revert hw
  induction v using Value.induct_open with
  | lit l => intro _; simp only [Value.substSymbols]; exact .refl rfl
  | var a => intro _; simp only [Value.substSymbols]; exact .refl rfl
  | tuple vs ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.tuple_iff] at hw
      apply Compat.tuple rfl rfl (List.length_map ..).symm
      intro i hi
      simpa only [List.getElem_map] using ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.mutBorrow_iff] at hw
      exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  | shrBorrow α v ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.shrBorrow_iff] at hw
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α v ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.mutLoan_iff] at hw
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α v ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.shrLoan_iff] at hw
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | resBorrow α p β f ihp ihf =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.resBorrow_iff] at hw
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.resLoan_iff] at hw
      have hp := ihp hw.2.2.1
      have hc := ihc hw.2.2.2.1
      have hf := ihf hw.2.2.2.2
      have hpc := hp.symm.trans (hw.1.trans hc)
      have hcf := hc.symm.trans (hw.1.symm.trans (hw.2.1.trans hf))
      exact (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hc).trans
        (Compat.resLoan rfl hpc hcf (.refl rfl)).symm
  | box v ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.box_iff] at hw
      exact .box rfl rfl (ih hw)
  | adt T αs vs ih =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.adt_iff] at hw
      apply Compat.adt rfl rfl rfl (List.length_map ..).symm
      intro i hi
      simpa only [List.getElem_map] using
        ih vs[i] (List.getElem_mem hi) (hw.2 _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      intro hw
      simp only [Value.substSymbols]
      obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ :=
        Value.WellFormedL.cons_iff.mp hw
      let αs : List (Option LftVar) := List.replicate T_d.lifetimes.length none
      have hfold : Compat D (.cons T n ts vs) (.adt T αs ts) := by
        refine .consAdt rfl rfl hd (List.length_replicate ..) rfl
          (fun _ _ => .refl rfl) hn rfl hfields.symm ?_
        intro i hi
        exact (hcompat i (by omega) hi).symm
      have hrenamed : Compat D (.cons T n ts (vs.map (Value.substSymbols σ)))
          (.adt T αs ts) := by
        refine .consAdt rfl rfl hd (List.length_replicate ..) rfl
          (fun _ _ => .refl rfl) hn rfl ?_ ?_
        · simpa only [List.length_map] using hfields.symm
        · intro i hi
          have hiv : i < vs.length := by simpa only [List.length_map] using hi
          have hvi := ihv vs[i] (List.getElem_mem hiv) (hvalues vs[i] (List.getElem_mem hiv))
          simpa only [List.getElem_map] using hvi.symm.trans
            (hcompat i (by omega) hiv).symm
      exact hfold.trans hrenamed.symm
  | bot v _ => intro _; simp only [Value.substSymbols]; exact .refl rfl
  | fnPtr n C τs τ _ _ ihopen =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.fnPtr_iff] at hw
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := hw
      refine Compat.fnPtr rfl rfl hlen hlen (List.length_map ..).symm hC hC ?_ ?_
      · intro k hk
        have h := (ihopen 0 (βs.map some)).1 τs[k] (List.getElem_mem hk)
          (hτs _ (List.getElem_mem hk))
        simpa only [List.getElem_map, Value.openBody, Value.substSymbols_openLft] using h
      · have h := (ihopen 0 (βs.map some)).2 hτ
        simpa only [Value.openBody, Value.substSymbols_openLft] using h
  | symbolic s l =>
      intro _
      simp only [Value.substSymbols]
      exact (Compat.symbolic rfl (.refl rfl)).trans (Compat.symbolic rfl (.refl rfl)).symm
  | ifThenElse s a b iha ihb =>
      intro hw
      simp only [Value.substSymbols]
      rw [Value.WellFormedL.ifThenElse_iff] at hw
      have ha := iha hw.2.1
      have hb := ihb hw.2.2
      exact (Compat.ifThenElse rfl ha (hw.1.symm.trans ha)).trans
        (Compat.ifThenElse rfl (.refl rfl) (hb.symm.trans (hw.1.symm.trans ha))).symm

/-- Symbol interpretation preserves the layout of a well-formed value. -/
theorem Value.WellFormed.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) :=
  hw.toL.compat_substSymbols σ

theorem Compat.substSymbols_right {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hw : w.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (w.substSymbols σ) :=
  h.trans (hw.compat_substSymbols σ)

theorem Compat.substSymbols_left {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) w :=
  (hv.compat_substSymbols σ).symm.trans h

theorem Compat.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  (hv.compat_substSymbols σ).symm.trans (h.trans (hw.compat_substSymbols σ))

theorem Compat.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  (h.substSymbols_left hv σ).substSymbols_right hw σ

/-- Symbol interpretation preserves local closure. -/
theorem Value.ClosedIn.substSymbols (σ : SymbolId → SymbolId) {A : List Nat} {v : Value}
    (hv : v.ClosedIn A) : (v.substSymbols σ).ClosedIn A := by
  suffices key : ∀ (A : List Nat), v.ClosedIn A → (v.substSymbols σ).ClosedIn A from key A hv
  apply Value.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.ClosedIn A → (v.substSymbols σ).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat), Values.ClosedIn A vs →
      Values.ClosedIn A (vs.map (Value.substSymbols σ)))
    (t := v)
  case lit =>
    intro l A h
    simpa only [Value.substSymbols] using h
  case var =>
    intro a A h
    simpa only [Value.substSymbols] using h
  case symbolic =>
    intro s l A h
    simp only [Value.substSymbols, Value.ClosedIn]
  case tuple =>
    intro vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ih _ h
  case bot =>
    intro v ih A h
    simpa only [Value.substSymbols] using h
  case adt =>
    intro T αs vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ihv _ h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Value.ClosedIn] at h
    rw [Value.substSymbols, Value.ClosedIn]
    exact ⟨iha _ h.1, ihb _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Values.ClosedIn] at h
    rw [List.map_cons, Values.ClosedIn]
    exact ⟨ih _ h.1, iht _ h.2⟩

/-- Symbol interpretation preserves the lifetime-insensitive part of
    well-formedness. -/
theorem Value.WellFormedL.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormedL D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormedL D Δ := by
  revert hw
  induction v using Value.induct_open with
  | lit l => intro hw; simpa only [Value.substSymbols] using hw
  | var a => intro hw; simpa only [Value.substSymbols] using hw
  | tuple vs ih =>
      intro hw
      rw [Value.substSymbols, Value.WellFormedL.tuple_iff]
      rw [Value.WellFormedL.tuple_iff] at hw
      intro w hmem
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
      exact ih v hv (hw v hv)
  | mutBorrow α p c ihp ihc =>
      intro hw
      rw [Value.WellFormedL.mutBorrow_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, ihp hw.2.1, ihc hw.2.2⟩
  | shrBorrow α v ih =>
      intro hw
      rw [Value.WellFormedL.shrBorrow_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.shrBorrow_iff]
      exact ih hw
  | mutLoan α v ih =>
      intro hw
      rw [Value.WellFormedL.mutLoan_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.mutLoan_iff]
      exact ih hw
  | shrLoan α v ih =>
      intro hw
      rw [Value.WellFormedL.shrLoan_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.shrLoan_iff]
      exact ih hw
  | resBorrow α p β f ihp ihf =>
      intro hw
      rw [Value.WellFormedL.resBorrow_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.resBorrow_iff]
      exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, ihp hw.2.1, ihf hw.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro hw
      rw [Value.WellFormedL.resLoan_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.resLoan_iff]
      exact ⟨Compat.substSymbolsRec hw.1 hw.2.2.1 hw.2.2.2.1 σ,
        Compat.substSymbolsRec hw.2.1 hw.2.2.1 hw.2.2.2.2 σ,
        ihp hw.2.2.1, ihc hw.2.2.2.1, ihf hw.2.2.2.2⟩
  | box v ih =>
      intro hw
      rw [Value.substSymbols, Value.WellFormedL.box_iff]
      exact ih (Value.WellFormedL.box_iff.mp hw)
  | adt T αs vs ih =>
      intro hw
      rw [Value.WellFormedL.adt_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.adt_iff]
      obtain ⟨⟨T_d, hd, hα, hτ⟩, hargs⟩ := hw
      refine ⟨⟨T_d, hd, hα, ?_⟩, ?_⟩
      · simpa only [List.length_map] using hτ
      · intro w hmem
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
        exact ih v hv (hargs v hv)
  | cons T n ts vs iht ihv =>
      intro hw
      rw [Value.WellFormedL.cons_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.cons_iff]
      obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ := hw
      refine ⟨hargs, ⟨T_d, hd, hlen, hn, ?_, ?_⟩, ?_⟩
      · simpa only [List.length_map] using hfields
      · intro i hi hiv
        have hiv' : i < vs.length := by simpa only [List.length_map] using hiv
        simpa only [List.getElem_map] using
          (hcompat i hi hiv').trans ((hvalues vs[i] (List.getElem_mem hiv')).compat_substSymbols σ)
      · intro w hmem
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
        exact ihv v hv (hvalues v hv)
  | bot v _ => intro hw; simpa only [Value.substSymbols] using hw
  | fnPtr n C τs τ _ _ ihopen =>
      intro hw
      rw [Value.WellFormedL.fnPtr_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.fnPtr_iff]
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := hw
      refine ⟨βs, hlen, hC, ?_, ?_⟩
      · intro w hmem
        obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hmem
        have h := (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
        simpa only [Value.openBody, Value.substSymbols_openLft] using h
      · have h := (ihopen 0 (βs.map some)).2 hτ
        simpa only [Value.openBody, Value.substSymbols_openLft] using h
  | symbolic s l => intro _; simp only [Value.substSymbols, Value.WellFormedL.symbolic_iff]
  | ifThenElse s a b iha ihb =>
      intro hw
      rw [Value.WellFormedL.ifThenElse_iff] at hw
      rw [Value.substSymbols, Value.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, iha hw.2.1, ihb hw.2.2⟩

/-- Symbol interpretation preserves well-formedness. -/
theorem Value.WellFormed.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormed D Δ :=
  (hw.toL.substSymbols σ).toWF (hw.closed.substSymbols σ)

end BorrowCheck.BC

end
