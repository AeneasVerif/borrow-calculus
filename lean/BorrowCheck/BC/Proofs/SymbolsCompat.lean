module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- Symbol interpretation preserves the layout of a well-formed value,
including unchanged bottom and constructor layout annotations. -/
theorem Value.WellFormed.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D Δ → Compat D v (v.substSymbols σ))
    (motive_2 := fun vs => Values.WellFormed D Δ vs →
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
    rw [Value.WellFormed.tuple_iff] at hw
    apply Compat.tuple rfl rfl (List.length_map ..).symm
    intro i hi
    simpa only [List.getElem_map] using ih hw vs[i] (List.getElem_mem hi)
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.mutBorrow_iff] at hw
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.shrBorrow_iff] at hw
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.mutLoan_iff] at hw
    exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.shrLoan_iff] at hw
    exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.resBorrow_iff] at hw
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.resLoan_iff] at hw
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
    rw [Value.WellFormed.box_iff] at hw
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.adt_iff] at hw
    apply Compat.adt rfl rfl rfl (List.length_map ..).symm
    intro i hi
    simpa only [List.getElem_map] using ih hw.2 vs[i] (List.getElem_mem hi)
  case cons =>
    intro T n ts vs iht ihv hw
    simp only [Value.substSymbols]
    obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ :=
      Value.WellFormed.cons_iff.mp hw
    let αs : List (Option Lifetime) := List.replicate T_d.lifetimes.length none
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
    intro τs τ ihs ih hw
    simp only [Value.substSymbols]
    rw [Value.WellFormed.fnPtr_iff] at hw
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
    rw [Value.WellFormed.ifThenElse_iff] at hw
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

theorem Compat.substSymbols_right {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hw : w.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (w.substSymbols σ) :=
  h.trans (hw.compat_substSymbols σ)

theorem Compat.substSymbols_left {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) w :=
  (hv.compat_substSymbols σ).symm.trans h

theorem Compat.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (h : Compat D v w) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (σ : SymbolId → SymbolId) :
    Compat D (v.substSymbols σ) (w.substSymbols σ) :=
  (h.substSymbols_left hv σ).substSymbols_right hw σ

theorem Value.WellFormed.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormed D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormed D Δ := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D Δ → (v.substSymbols σ).WellFormed D Δ)
    (motive_2 := fun vs => Values.WellFormed D Δ vs →
      Values.WellFormed D Δ (vs.map (Value.substSymbols σ)))
    (t := v)
  case lit =>
    intro l hw
    simpa only [Value.substSymbols] using hw
  case var =>
    intro a hw
    simpa only [Value.substSymbols] using hw
  case tuple =>
    intro vs ih hw
    rw [Value.substSymbols, Value.WellFormed.tuple_iff]
    exact ih (Value.WellFormed.tuple_iff.mp hw)
  case mutBorrow =>
    intro α p c ihp ihc hw
    rw [Value.WellFormed.mutBorrow_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.mutBorrow_iff]
    exact ⟨hw.1.substSymbols hw.2.1 hw.2.2 σ, ihp hw.2.1, ihc hw.2.2⟩
  case shrBorrow =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormed.shrBorrow_iff]
    exact ih (Value.WellFormed.shrBorrow_iff.mp hw)
  case mutLoan =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormed.mutLoan_iff]
    exact ih (Value.WellFormed.mutLoan_iff.mp hw)
  case shrLoan =>
    intro α v ih hw
    rw [Value.substSymbols, Value.WellFormed.shrLoan_iff]
    exact ih (Value.WellFormed.shrLoan_iff.mp hw)
  case resBorrow =>
    intro α p β f ihp ihf hw
    rw [Value.WellFormed.resBorrow_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.resBorrow_iff]
    exact ⟨hw.1.substSymbols hw.2.1 hw.2.2 σ, ihp hw.2.1, ihf hw.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    rw [Value.WellFormed.resLoan_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.resLoan_iff]
    exact ⟨hw.1.substSymbols hw.2.2.1 hw.2.2.2.1 σ,
      hw.2.1.substSymbols hw.2.2.1 hw.2.2.2.2 σ,
      ihp hw.2.2.1, ihc hw.2.2.2.1, ihf hw.2.2.2.2⟩
  case box =>
    intro v ih hw
    rw [Value.substSymbols, Value.WellFormed.box_iff]
    exact ih (Value.WellFormed.box_iff.mp hw)
  case adt =>
    intro T αs vs ih hw
    rw [Value.WellFormed.adt_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.adt_iff]
    obtain ⟨⟨T_d, hd, hα, hτ⟩, hargs⟩ := hw
    refine ⟨⟨T_d, hd, hα, ?_⟩, ih hargs⟩
    simpa only [List.length_map] using hτ
  case cons =>
    intro T n ts vs iht ihv hw
    rw [Value.WellFormed.cons_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.cons_iff]
    obtain ⟨hargs, ⟨T_d, hd, hlen, hn, hfields, hcompat⟩, hvalues⟩ := hw
    refine ⟨hargs, ⟨T_d, hd, hlen, hn, ?_, ?_⟩, ihv hvalues⟩
    · simpa only [List.length_map] using hfields
    · intro i hi hiv
      have hiv' : i < vs.length := by simpa only [List.length_map] using hiv
      simpa only [List.getElem_map] using
        (hcompat i hi hiv').substSymbols_right (hvalues vs[i] (List.getElem_mem hiv')) σ
  case bot =>
    intro v ih hw
    simpa only [Value.substSymbols] using hw
  case fnPtr =>
    intro τs τ ihs ih hw
    rw [Value.WellFormed.fnPtr_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.fnPtr_iff]
    exact ⟨ihs hw.1, ih hw.2⟩
  case symbolic =>
    intro s l hw
    simp only [Value.substSymbols, Value.WellFormed.symbolic_iff]
  case ifThenElse =>
    intro s a b iha ihb hw
    rw [Value.WellFormed.ifThenElse_iff] at hw
    rw [Value.substSymbols, Value.WellFormed.ifThenElse_iff]
    exact ⟨hw.1.substSymbols hw.2.1 hw.2.2 σ, iha hw.2.1, ihb hw.2.2⟩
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

end BorrowCheck.BC

end
