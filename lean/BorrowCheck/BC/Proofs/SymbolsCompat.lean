module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- Symbol interpretation preserves the layout of a value whose recursive part
is well formed, including unchanged bottom and constructor layout
annotations. -/
theorem Value.WellFormedRec.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormedRec D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormedRec D Δ → Compat D v (v.substSymbols σ))
    (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormedRec D Δ) →
      ∀ v ∈ vs, Compat D v (v.substSymbols σ))
    (t := v)
  case lit =>
    intro l hw
    simp only [Value.substSymbols]
    exact .refl rfl
  case var =>
    intro a hw
    simp only [Value.substSymbols]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.tuple_iff] at hw
    apply Compat.tuple rfl rfl (List.length_map ..).symm
    intro i hi
    simpa only [List.getElem_map] using ih hw vs[i] (List.getElem_mem hi)
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.mutBorrow_iff] at hw
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.shrBorrow_iff] at hw
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.mutLoan_iff] at hw
    exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.shrLoan_iff] at hw
    exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.resBorrow_iff] at hw
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.resLoan_iff] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    have hpc := hp.symm.trans (hw.1.trans hc)
    have hcf := hc.symm.trans (hw.1.symm.trans (hw.2.1.trans hf))
    exact (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hc).trans
      (Compat.resLoan rfl hpc hcf (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.box_iff] at hw
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.adt_iff] at hw
    apply Compat.adt rfl rfl rfl (List.length_map ..).symm
    intro i hi
    simpa only [List.getElem_map] using ih hw.2 vs[i] (List.getElem_mem hi)
  case cons =>
    intro T n ts vs iht ihv hw
    simp only [Value.substSymbols]
    obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ :=
      Value.WellFormedRec.cons_iff.mp hw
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
        have hvi := ihv hvalues vs[i] (List.getElem_mem hiv)
        simpa only [List.getElem_map] using hvi.symm.trans
          (hcompat i (by omega) hiv).symm
    exact hfold.trans hrenamed.symm
  case bot =>
    intro v ih hw
    simp only [Value.substSymbols]
    exact .refl rfl
  case fnPtr =>
    intro n C τs τ ihs ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.fnPtr_iff] at hw
    apply Compat.fnPtr rfl rfl (List.length_map ..).symm _ (ih hw.2)
    intro k hk
    simpa only [List.getElem_map] using ihs hw.1 τs[k] (List.getElem_mem hk)
  case symbolic =>
    intro s l hw
    simp only [Value.substSymbols]
    exact (Compat.symbolic rfl (.refl rfl)).trans (Compat.symbolic rfl (.refl rfl)).symm
  case ifThenElse =>
    intro s a b iha ihb hw
    simp only [Value.substSymbols]
    rw [Value.WellFormedRec.ifThenElse_iff] at hw
    have ha := iha hw.2.1
    have hb := ihb hw.2.2
    exact (Compat.ifThenElse rfl ha (hw.1.symm.trans ha)).trans
      (Compat.ifThenElse rfl (.refl rfl) (hb.symm.trans (hw.1.symm.trans ha))).symm
  case nil =>
    intro hw v hv
    cases hv
  case cons =>
    intro v vs ih iht hw w hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · subst w
      exact ih (hw v (List.mem_cons_self ..))
    · exact iht (fun u hu => hw u (List.mem_cons_of_mem v hu)) w hmem
  exact hw

/-- Symbol interpretation preserves the layout of a well-formed value. -/
theorem Value.WellFormed.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) :=
  hw.toRec.compat_substSymbols σ

theorem Compat.substSymbols_right {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hw : w.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (w.substSymbols σ) :=
  h.trans (hw.compat_substSymbols σ)

theorem Compat.substSymbols_left {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) w :=
  (hv.compat_substSymbols σ).symm.trans h

theorem Compat.substSymbolsRec {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ)
    (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  (hv.compat_substSymbols σ).symm.trans (h.trans (hw.compat_substSymbols σ))

theorem Compat.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  (h.substSymbols_left hv σ).substSymbols_right hw σ

/-- Symbol interpretation preserves local closure. -/
theorem Value.LC.substSymbols (σ : SymbolId → SymbolId) {A : List Nat} {v : Value}
    (hv : v.LC A) : (v.substSymbols σ).LC A := by
  suffices key : ∀ (A : List Nat), v.LC A → (v.substSymbols σ).LC A from key A hv
  apply Value.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.LC A → (v.substSymbols σ).LC A)
    (motive_2 := fun vs => ∀ (A : List Nat), Values.LC A vs →
      Values.LC A (vs.map (Value.substSymbols σ)))
    (t := v)
  case lit =>
    intro l A h
    simpa only [Value.substSymbols] using h
  case var =>
    intro a A h
    simpa only [Value.substSymbols] using h
  case symbolic =>
    intro s l A h
    simp only [Value.substSymbols, Value.LC]
  case tuple =>
    intro vs ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ih _ h
  case bot =>
    intro v ih A h
    simpa only [Value.substSymbols] using h
  case adt =>
    intro T αs vs ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ihv _ h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Value.LC] at h
    rw [Value.substSymbols, Value.LC]
    exact ⟨iha _ h.1, ihb _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Values.LC] at h
    rw [List.map_cons, Values.LC]
    exact ⟨ih _ h.1, iht _ h.2⟩

theorem Value.WellFormedRec.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormedRec D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormedRec D Δ := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormedRec D Δ → (v.substSymbols σ).WellFormedRec D Δ)
    (motive_2 := fun vs => (∀ v ∈ vs, v.WellFormedRec D Δ) →
      ∀ v ∈ vs.map (Value.substSymbols σ), v.WellFormedRec D Δ)
    (t := v)
  case lit =>
    intro l hw
    simpa only [Value.substSymbols] using hw
  case var =>
    intro a hw
    simpa only [Value.substSymbols] using hw
  case tuple =>
    intro vs ih hw
    rw [Value.substSymbols, Value.WellFormedRec.tuple_iff]
    exact ih (Value.WellFormedRec.tuple_iff.mp hw)
  case mutBorrow =>
    intro α p c ihp ihc hw
    rw [Value.WellFormedRec.mutBorrow_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.mutBorrow_iff]
    exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, ihp hw.2.1, ihc hw.2.2⟩
  case shrBorrow =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormedRec.shrBorrow_iff]
    exact ih (Value.WellFormedRec.shrBorrow_iff.mp hw)
  case mutLoan =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormedRec.mutLoan_iff]
    exact ih (Value.WellFormedRec.mutLoan_iff.mp hw)
  case shrLoan =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormedRec.shrLoan_iff]
    exact ih (Value.WellFormedRec.shrLoan_iff.mp hw)
  case resBorrow =>
    intro α p β f ihp ihf hw
    rw [Value.WellFormedRec.resBorrow_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.resBorrow_iff]
    exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, ihp hw.2.1, ihf hw.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    rw [Value.WellFormedRec.resLoan_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.resLoan_iff]
    exact ⟨Compat.substSymbolsRec hw.1 hw.2.2.1 hw.2.2.2.1 σ,
      Compat.substSymbolsRec hw.2.1 hw.2.2.1 hw.2.2.2.2 σ,
      ihp hw.2.2.1, ihc hw.2.2.2.1, ihf hw.2.2.2.2⟩
  case box =>
    intro v ih hw
    rw [Value.substSymbols, Value.WellFormedRec.box_iff]
    exact ih (Value.WellFormedRec.box_iff.mp hw)
  case adt =>
    intro T αs vs ih hw
    rw [Value.WellFormedRec.adt_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.adt_iff]
    obtain ⟨⟨T_d, hd, hα, hτ⟩, hargs⟩ := hw
    refine ⟨⟨T_d, hd, hα, ?_⟩, ih hargs⟩
    simpa only [List.length_map] using hτ
  case cons =>
    intro T n ts vs iht ihv hw
    rw [Value.WellFormedRec.cons_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.cons_iff]
    obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ := hw
    refine ⟨hargs, ⟨T_d, hd, hlen, hn, ?_, ?_⟩, ihv hvalues⟩
    · simpa only [List.length_map] using hfields
    · intro i hi hiv
      have hiv' : i < vs.length := by simpa only [List.length_map] using hiv
      simpa only [List.getElem_map] using
        (hcompat i hi hiv').trans ((hvalues vs[i] (List.getElem_mem hiv')).compat_substSymbols σ)
  case bot =>
    intro v ih hw
    simpa only [Value.substSymbols] using hw
  case fnPtr =>
    intro n C τs τ ihs ih hw
    rw [Value.WellFormedRec.fnPtr_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.fnPtr_iff]
    exact ⟨ihs hw.1, ih hw.2⟩
  case symbolic =>
    intro s l hw
    simp only [Value.substSymbols, Value.WellFormedRec.symbolic_iff]
  case ifThenElse =>
    intro s a b iha ihb hw
    rw [Value.WellFormedRec.ifThenElse_iff] at hw
    rw [Value.substSymbols, Value.WellFormedRec.ifThenElse_iff]
    exact ⟨Compat.substSymbolsRec hw.1 hw.2.1 hw.2.2 σ, iha hw.2.1, ihb hw.2.2⟩
  case nil =>
    intro hw w hmem
    cases hmem
  case cons =>
    intro v vs ih iht hw w hmem
    simp only [List.map_cons, List.mem_cons] at hmem
    rcases hmem with he | hmem
    · subst w
      exact ih (hw v (List.mem_cons_self ..))
    · exact iht (fun u hu => hw u (List.mem_cons_of_mem v hu)) w hmem
  exact hw

theorem Value.WellFormed.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormed D Δ :=
  ⟨hw.toLC.substSymbols σ, hw.toRec.substSymbols σ⟩

end BorrowCheck.BC

end
