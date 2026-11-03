/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverExt — L2 for BC's extended ghost steps
  (`reports/p19-restate.md`, Checkpoints 19 and 22). An extended step may fold or unfold
  headers with existential lifetimes; along the cover path the reads of the source and of the
  target are then related only from some depth on (the key lemma). This module states that
  eventual relation and reduces L2 to it at the first read of the path.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `uread^(k+1)` starts with one `uread` step. -/
theorem SelfCover.UReadIter.cons_left {τ σ₁ σ : BC.Value} {Pi : List SelfCover.UProj}
    {k : Nat} (h₁ : SelfCover.URead D τ Pi σ₁) (h : SelfCover.UReadIter D σ₁ Pi k σ) :
    SelfCover.UReadIter D τ Pi (k + 1) σ := by
  induction h with
  | zero he =>
      subst he
      exact .succ (.zero rfl) h₁
  | succ _ hr ih => exact .succ ih hr

/-- `uread^(k+1)` decomposes into a first `uread` step and `uread^k`. -/
theorem SelfCover.UReadIter.uncons_left {τ σ : BC.Value} {Pi : List SelfCover.UProj} :
    ∀ {k : Nat}, SelfCover.UReadIter D τ Pi (k + 1) σ →
      ∃ σ₁, SelfCover.URead D τ Pi σ₁ ∧ SelfCover.UReadIter D σ₁ Pi k σ
  | 0, h => by
      cases h with
      | succ hi hr =>
          cases hi with
          | zero he =>
              subst he
              exact ⟨σ, hr, .zero rfl⟩
  | k + 1, h => by
      cases h with
      | succ hi hr =>
          obtain ⟨σ₁, h₁, hi'⟩ := SelfCover.UReadIter.uncons_left hi
          exact ⟨σ₁, h₁, .succ hi' hr⟩

/-- The reads of `σ` along `P` are, from depth `N` on, of a forgettable region. -/
def SelfCover.EvFallback (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (P : List SelfCover.UProj) (σ : BC.Value) : Prop :=
  ∃ N, ∀ j ≥ N, ∀ σ_j, SelfCover.UReadIter D σ P j σ_j →
    SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ_j)

/-- The reads of `σ` and `σ'` along `P` are related from depth `N` on: each read of `σ` is
    of a forgettable region, or below the read of `σ'` at the same depth. -/
def SelfCover.EvRel (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (P : List SelfCover.UProj) (σ σ' : BC.Value) : Prop :=
  ∃ N, ∀ j ≥ N, ∀ σ_j, SelfCover.UReadIter D σ P j σ_j →
    SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ_j) ∨
      ∃ σ'_j, SelfCover.UReadIter D σ' P j σ'_j ∧
        ∃ Α, BC.Subtype D Δ Γ Α (SelfCover.strip σ_j) (SelfCover.strip σ'_j)

/-- The first read of `τ` along `P` is eventually related to the first read of `τ'`: the
    statement L2 needs from a ghost step `τ ≤^∃ τ'`. -/
def SelfCover.FirstEv (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (P : List SelfCover.UProj) (τ τ' : BC.Value) : Prop :=
  ∀ σ, SelfCover.URead D τ P σ →
    SelfCover.EvFallback D Δ Γ P σ ∨
      ∃ σ', SelfCover.URead D τ' P σ' ∧ SelfCover.EvRel D Δ Γ P σ σ'

theorem SelfCover.EvFallback.evRel {Γ : BC.LftCtx} {P : List SelfCover.UProj} {σ σ' : BC.Value}
    (h : SelfCover.EvFallback D Δ Γ P σ) : SelfCover.EvRel D Δ Γ P σ σ' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun j hj σ_j hσ => .inl (hN j hj σ_j hσ)⟩

/-- Plainly related values are eventually related, from depth `0`. -/
theorem SelfCover.EvRel.of_subtype (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet}
    {P : List SelfCover.UProj} (hne : P ≠ []) {σ σ' : BC.Value} (hwf : σ.WellFormed D Δ)
    (hwf' : σ'.WellFormed D Δ)
    (h : BC.Subtype D Δ Γ Α (SelfCover.strip σ) (SelfCover.strip σ')) :
    SelfCover.EvRel D Δ Γ P σ σ' := by
  refine ⟨0, fun j _ σ_j hσ => ?_⟩
  cases j with
  | zero =>
      cases hσ with
      | zero he =>
          subst he
          exact .inr ⟨σ', .zero rfl, Α, h⟩
  | succ j =>
      obtain ⟨σ₁, h₁, hj⟩ := hσ.uncons_left
      have hs := SelfCover.strip_wellFormed hwf
      rcases SelfCover.UReadIter.subtype hD h hs hne
          (SelfCover.UReadIter.cons_left (h₁.to_strip hne) hj) with hf | ⟨σ'', hσ'', Α', hs'⟩
      · exact .inl hf
      · obtain ⟨σ'₁, h'₁, hj'⟩ := hσ''.uncons_left
        exact .inr ⟨σ'', SelfCover.UReadIter.cons_left (h'₁.of_strip hne hwf') hj', Α', hs'⟩

/-- **L2, reduction to the first read.** If the first read of the ghost along the cover path
    is eventually related to the first read of the new ghost, the cover survives. -/
theorem SelfCover.CoversBC.of_firstEv {Γ : BC.LftCtx} {H : Finset Lifetime}
    {τ_f τ_c τ'_c : BC.Value}
    (hc : SelfCover.CoversBC D Δ Γ H τ_f τ_c)
    (hev : ∀ P : List SelfCover.UProj, P ≠ [] → SelfCover.FirstEv D Δ Γ P τ_c τ'_c) :
    SelfCover.CoversBC D Δ Γ H τ_f τ'_c := by
  rcases hc with hfb | ⟨P, k₀, hne, hinst, hcov⟩
  · exact .inl hfb
  · obtain ⟨σ₀, hσ₀⟩ := (hcov (k₀ + 1) (Nat.le_succ k₀)).1
    obtain ⟨σ₁, h₁, -⟩ := hσ₀.uncons_left
    have hfirst : ∀ σ, SelfCover.URead D τ_c P σ → σ = σ₁ := fun σ h => h.det h₁
    have hdeep : ∀ k ≥ k₀ + 1, ∀ σ, SelfCover.UReadIter D τ_c P k σ →
        SelfCover.UReadIter D σ₁ P (k - 1) σ := by
      intro k hk σ hσ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨σ₂, h₂, hi⟩ := hσ.uncons_left
      obtain rfl := hfirst σ₂ h₂
      simpa using hi
    have hfall : ∀ τ, SelfCover.FallbackBC D Δ Γ τ →
        ∀ k ≥ k₀, ∀ σ, SelfCover.UReadIter D τ_c P k σ → τ = SelfCover.strip σ →
          SelfCover.CoversBC D Δ Γ H τ_f τ'_c := by
      intro τ hf k hk σ hσ he
      subst he
      obtain ⟨Α₁, hs⟩ := (hcov k hk).2 σ hσ
      exact .inl (hf.of_subtype hs)
    rcases hev P hne σ₁ h₁ with ⟨N, hN⟩ | ⟨σ'₁, h'₁, N, hN⟩
    · obtain ⟨σ, hσ⟩ := (hcov (k₀ + 1 + N) (by omega)).1
      exact hfall _ (hN (k₀ + 1 + N - 1) (by omega) σ (hdeep _ (by omega) σ hσ))
        (k₀ + 1 + N) (by omega) σ hσ rfl
    · by_cases hfb : ∃ k ≥ k₀ + 1 + N, ∃ σ, SelfCover.UReadIter D τ_c P k σ ∧
          SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ)
      · obtain ⟨k, hk, σ, hσ, hf⟩ := hfb
        exact hfall _ hf k (by omega) σ hσ rfl
      · refine .inr ⟨P, k₀ + 1 + N, hne, hinst, fun k hk => ?_⟩
        obtain ⟨σ, hσ⟩ := (hcov k (by omega)).1
        obtain ⟨Α₁, hs₁⟩ := (hcov k (by omega)).2 σ hσ
        rcases hN (k - 1) (by omega) σ (hdeep k (by omega) σ hσ) with hf | ⟨σ', hσ', Α₂, hs₂⟩
        · exact absurd ⟨k, hk, σ, hσ, hf⟩ hfb
        · have hσ'k : SelfCover.UReadIter D τ'_c P k σ' := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simpa using SelfCover.UReadIter.cons_left h'₁ hσ'
          refine ⟨⟨σ', hσ'k⟩, fun τ hτ => ?_⟩
          obtain rfl := hτ.det hσ'k
          exact ⟨Α₁ ∪ Α₂, .transRule (BC.SubtypeM.mono_alpha hs₁ Finset.subset_union_left)
            (BC.SubtypeM.mono_alpha hs₂ Finset.subset_union_right)⟩

/-! ### Lifetime maps (the key lemma, `reports/f9-refute.md` §3)

For a map `g` of optional lifetimes that fixes the instantiations of the path (e.g. the
hidden or revealed lifetimes of an extended step sent to the instantiation of the header,
`reports/p19-restate.md` Checkpoint 27), `uread` commutes with `g` (K1), and a `g`-fixed type
only reads `g`-fixed types (K2). -/

/-- `g` fixes the instantiations of the projections of `Π`. -/
def SelfCover.InstFixed (g : Option Lifetime → Option Lifetime) (Pi : List SelfCover.UProj) :
    Prop :=
  ∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Pi → ∀ η ∈ ηs, g (some η) = some η

theorem SelfCover.InstFixed.tail {g : Option Lifetime → Option Lifetime}
    {Pi Pi' : List SelfCover.UProj} {e : SelfCover.UProj} (h : SelfCover.InstFixed g Pi)
    (hPi : Pi = e :: Pi') : SelfCover.InstFixed g Pi' :=
  fun hm => h (hPi ▸ List.mem_cons_of_mem _ hm)

theorem SelfCover.InstFixed.head {g : Option Lifetime → Option Lifetime}
    {Pi Pi' : List SelfCover.UProj} {n k : Nat} {ηs : List Lifetime}
    (h : SelfCover.InstFixed g Pi) (hPi : Pi = .ctorField n k ηs :: Pi') :
    (ηs.map some).map g = ηs.map some := by
  rw [List.map_map]
  exact List.map_congr_left fun η hη => h (hPi ▸ List.mem_cons_self) η hη

theorem SelfCover.InstFixed.single {g : Option Lifetime → Option Lifetime}
    {Pi Pi' : List SelfCover.UProj} {n k : Nat} {ηs : List Lifetime}
    (h : SelfCover.InstFixed g Pi) (hPi : Pi = .ctorField n k ηs :: Pi') :
    SelfCover.InstFixed g [.ctorField n k ηs] := fun hm => by
  rw [List.mem_singleton] at hm
  cases hm
  exact h (hPi ▸ List.mem_cons_self)

/-- The field types of a constructor only read the first `|C_n.exists|` existential
    arguments. -/
theorem SelfCover.fieldTypes_take (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Value) (γs : List (Option Lifetime)) :
    T_d.fieldTypes n αs τs γs = T_d.fieldTypes n αs τs (γs.take (T_d.ctorExists n).length) := by
  unfold BC.TypeDecl.fieldTypes
  refine List.map_congr_left fun τ _ => BC.Value.substDecl_congr_lftArg τ τs fun x => ?_
  simp only [BC.TypeDecl.lftArg]
  cases hidx : (T_d.ctorBinders n).lifetimes.findIdx? (fun b => b.name = x) with
  | none => rfl
  | some i =>
      have hi : i < (T_d.ctorBinders n).lifetimes.length :=
        (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      simp only [BC.TypeDecl.ctorBinders, List.length_append, List.length_map] at hi
      simp only [List.getElem?_map]
      by_cases h : i < T_d.lifetimes.length
      · rw [List.getElem?_append_left (by simpa using h),
          List.getElem?_append_left (by simpa using h)]
      · rw [List.getElem?_append_right (by simp; omega),
          List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by simp; omega)]

/-- The field types read by `uread` at a folded header commute with a `g` fixing the
    instantiation `η⃗`. -/
theorem SelfCover.fieldTypes_inst_map (hD : D.WellFormed) {T : String}
    {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)}
    (hlen : αs.length = T_d.lifetimes.length) (τs : List BC.Value) {ηs : List Lifetime}
    (hle : (T_d.ctorExists n).length ≤ ηs.length) {g : Option Lifetime → Option Lifetime}
    (hgη : (ηs.map some).map g = ηs.map some) :
    (T_d.fieldTypes n αs τs (ηs.map some)).map (BC.Value.mapOptLifetimes g) =
      T_d.fieldTypes n (αs.map g) (τs.map (BC.Value.mapOptLifetimes g)) (ηs.map some) := by
  rw [SelfCover.fieldTypes_take T_d n αs τs, SelfCover.fieldTypes_take T_d n (αs.map g),
    BC.TypeDecl.fieldTypes_mapOpt hD hd hlen τs (by simp; omega) g, List.map_take, hgη]

theorem SelfCover.adt_mapOpt (g : Option Lifetime → Option Lifetime) (T : String)
    (αs : List (Option Lifetime)) (τs : List BC.Value) :
    (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).mapOptLifetimes g =
      .adt T ((αs.map g).map BC.LftVar.ofOpt) (τs.map (BC.Value.mapOptLifetimes g)) := by
  simp [List.map_map, Function.comp_def]

/-- **(K1)** `uread` commutes with a lifetime map fixing the instantiations of the path. -/
theorem SelfCover.URead.mapOpt (hD : D.WellFormed) {g : Option Lifetime → Option Lifetime}
    {τ r : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D τ Pi r) (hwf : τ.WellFormed D Δ) (hgP : SelfCover.InstFixed g Pi) :
    SelfCover.URead D (τ.mapOptLifetimes g) Pi (r.mapOptLifetimes g) := by
  induction h with
  | nil he =>
      subst he
      exact .nil rfl
  | @mutLoan τ σ τ' α Pi he hne _ ih =>
      subst he
      exact .mutLoan (α := g α) (by simp [BC.Value.mapOptLifetimes]) hne
        (ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hgP)
  | @shrLoan τ σ τ' α Pi he hne _ ih =>
      subst he
      exact .shrLoan (α := g α) (by simp [BC.Value.mapOptLifetimes]) hne
        (ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hgP)
  | @resLoan τ τ_p τ_c τ_f τ' α β Pi he hne _ ih =>
      subst he
      exact .resLoan (α := g α) (β := g β) (τ_p := τ_p.mapOptLifetimes g)
        (τ_c := τ_c.mapOptLifetimes g) (by simp [BC.Value.mapOptLifetimes]) hne
        (ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hgP)
  | box he hP _ ih =>
      subst he
      exact .box (by simp [BC.Value.mapOptLifetimes]) hP (ih (BC.Value.WellFormed.box_iff.mp hwf) (hgP.tail hP))
  | @mutBorrow τ τ_p τ_c τ' α Pi Pi' he hP _ ih =>
      subst he
      exact .mutBorrow (α := g α) (τ_p := τ_p.mapOptLifetimes g) (by simp [BC.Value.mapOptLifetimes]) hP
        (ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 (hgP.tail hP))
  | @resBorrow τ τ_p τ_f τ' α β Pi Pi' he hP _ ih =>
      subst he
      exact .resBorrow (α := g α) (β := g β) (τ_f := τ_f.mapOptLifetimes g)
        (by simp [BC.Value.mapOptLifetimes]) hP
        (ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1 (hgP.tail hP))
  | @tuple τ τ_k τ' τs k Pi Pi' he hP hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact .tuple (τs := τs.map (BC.Value.mapOptLifetimes g)) (by simp [BC.Value.mapOptLifetimes])
        hP (by simp [List.getElem?_map, List.getElem?_eq_getElem hlt])
        (ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt)) (hgP.tail hP))
  | @cons τ υ_k τ' T n k τs υs ηs Pi Pi' he hP hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact .cons (T := T) (τs := τs.map (BC.Value.mapOptLifetimes g))
        (υs := υs.map (BC.Value.mapOptLifetimes g)) (by simp [BC.Value.mapOptLifetimes]) hP
        (by simp [List.getElem?_map, List.getElem?_eq_getElem hlt])
        (ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt)) (hgP.tail hP))
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he hP hd hle hk _ ih =>
      subst he
      obtain ⟨⟨T_d', hd', hlenα, -⟩, -, -⟩ := BC.Value.WellFormed.adt_iff.mp hwf
      obtain rfl := hd.unique hd'
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      rw [SelfCover.adt_mapOpt]
      refine .adt rfl hP hd hle ?_
        (ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt) (hgP.tail hP))
      rw [← SelfCover.fieldTypes_inst_map hD hd (by simpa using hlenα.symm) τs hle
        (hgP.head hP), List.getElem?_map, List.getElem?_eq_getElem hlt]
      rfl

/-- `τ` is fixed by the lifetime map `g`. -/
def SelfCover.Fixed (g : Option Lifetime → Option Lifetime) (τ : BC.Value) : Prop :=
  τ.mapOptLifetimes g = τ

/-- **(K2)** A `g`-fixed type only reads `g`-fixed types. -/
theorem SelfCover.URead.fixed (hD : D.WellFormed) {g : Option Lifetime → Option Lifetime}
    {τ r : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D τ Pi r) (hwf : τ.WellFormed D Δ) (hgP : SelfCover.InstFixed g Pi)
    (hf : SelfCover.Fixed g τ) : SelfCover.Fixed g r := by
  have hr := h.mapOpt hD hwf hgP
  rw [hf] at hr
  exact (h.det hr).symm

/-- Every folded header read along a `uread` path of `ρ` is, after `strip`, `g`-fixed. -/
def SelfCover.HdrFixed (D : BC.DeclCtx) (g : Option Lifetime → Option Lifetime)
    (ρ : BC.Value) : Prop :=
  ∀ (Pi : List SelfCover.UProj) (x : BC.Value), SelfCover.URead D ρ Pi x →
    ∀ (T : String) (αs : List (Option BC.LftVar)) (τs : List BC.Value),
      SelfCover.strip x = .adt T αs τs → SelfCover.Fixed g (.adt T αs τs)

theorem SelfCover.HdrFixed.of_read {g : Option Lifetime → Option Lifetime} {ρ σ : BC.Value}
    (h : SelfCover.HdrFixed D g ρ) (hstep : ∀ Pi x, SelfCover.URead D σ Pi x →
      ∃ Pi', SelfCover.URead D ρ Pi' x) : SelfCover.HdrFixed D g σ := by
  intro Pi x hx
  obtain ⟨Pi', hx'⟩ := hstep Pi x hx
  exact h Pi' x hx'

/-- The structural cases of `URead.fixed_or_smaller`: a projection to a smaller child. -/
theorem SelfCover.fixed_or_smaller_descend {g : Option Lifetime → Option Lifetime}
    {ρ σ ρ' : BC.Value} {Pi' : List SelfCover.UProj} (hlt : σ.size < ρ.size)
    (hr : SelfCover.URead D σ Pi' ρ') (hHσ : SelfCover.HdrFixed D g σ)
    (ih : Pi' ≠ [] → SelfCover.Fixed g ρ' ∨ (ρ'.size < σ.size ∧ SelfCover.HdrFixed D g ρ')) :
    SelfCover.Fixed g ρ' ∨ (ρ'.size < ρ.size ∧ SelfCover.HdrFixed D g ρ') := by
  by_cases hP : Pi' = []
  · subst hP
    have he := hr.nil_inv
    subst he
    exact .inr ⟨hlt, hHσ⟩
  · rcases ih hP with hf | ⟨hlt', hH'⟩
    · exact .inl hf
    · exact .inr ⟨by omega, hH'⟩

/-- One step along a non-empty path from a `HdrFixed` type: it crossed a folded header and
    read a `g`-fixed type, or it read a strictly smaller `HdrFixed` type. -/
theorem SelfCover.URead.fixed_or_smaller (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {ρ ρ' : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D ρ Pi ρ') (hne : Pi ≠ [])
    (hwf : ρ.WellFormed D Δ) (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g Pi) :
    SelfCover.Fixed g ρ' ∨ (ρ'.size < ρ.size ∧ SelfCover.HdrFixed D g ρ') := by
  induction h with
  | nil _ => exact absurd rfl hne
  | @mutLoan τ σ τ' α Pi he hne' hr ih =>
      subst he
      have hHσ : SelfCover.HdrFixed D g σ := by
        intro Q x hx T αs τs hs
        by_cases hQ : Q = []
        · subst hQ
          have he := hx.nil_inv
          subst he
          exact hH [] _ (.nil rfl) T αs τs (by simpa using hs)
        · exact hH Q x (.mutLoan rfl hQ hx) T αs τs hs
      rcases ih hne' (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hHσ hgP with hf | ⟨hlt, hH'⟩
      · exact .inl hf
      · exact .inr ⟨by simp only [BC.Value.size]; omega, hH'⟩
  | @shrLoan τ σ τ' α Pi he hne' hr ih =>
      subst he
      have hHσ : SelfCover.HdrFixed D g σ := by
        intro Q x hx T αs τs hs
        by_cases hQ : Q = []
        · subst hQ
          have he := hx.nil_inv
          subst he
          exact hH [] _ (.nil rfl) T αs τs (by simpa using hs)
        · exact hH Q x (.shrLoan rfl hQ hx) T αs τs hs
      rcases ih hne' (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hHσ hgP with hf | ⟨hlt, hH'⟩
      · exact .inl hf
      · exact .inr ⟨by simp only [BC.Value.size]; omega, hH'⟩
  | @resLoan τ τ_p τ_c τ_f τ' α β Pi he hne' hr ih =>
      subst he
      have hHσ : SelfCover.HdrFixed D g τ_f := by
        intro Q x hx T αs τs hs
        by_cases hQ : Q = []
        · subst hQ
          have he := hx.nil_inv
          subst he
          exact hH [] _ (.nil rfl) T αs τs (by simpa using hs)
        · exact hH Q x (.resLoan rfl hQ hx) T αs τs hs
      rcases ih hne' (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hHσ hgP with hf | ⟨hlt, hH'⟩
      · exact .inl hf
      · exact .inr ⟨by simp only [BC.Value.size]; omega, hH'⟩
  | @box τ σ τ' Pi Pi' he hP hr ih =>
      subst he hP
      have hw := BC.Value.WellFormed.box_iff.mp hwf
      exact SelfCover.fixed_or_smaller_descend (by simp only [BC.Value.size]; omega) hr
        (hH.of_read fun Q x hx => ⟨_, .box rfl rfl hx⟩) fun hP' => ih hP' hw
          (hH.of_read fun Q x hx => ⟨_, .box rfl rfl hx⟩) (hgP.tail rfl)
  | @mutBorrow τ τ_p τ_c τ' α Pi Pi' he hP hr ih =>
      subst he hP
      have hw := (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1
      have hHσ : SelfCover.HdrFixed D g τ_c := hH.of_read fun Q x hx => ⟨_, .mutBorrow rfl rfl hx⟩
      exact SelfCover.fixed_or_smaller_descend (by simp only [BC.Value.size]; omega) hr hHσ
        fun hP' => ih hP' hw hHσ (hgP.tail rfl)
  | @resBorrow τ τ_p τ_f τ' α β Pi Pi' he hP hr ih =>
      subst he hP
      have hw := (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1
      have hHσ : SelfCover.HdrFixed D g τ_p := hH.of_read fun Q x hx => ⟨_, .resBorrow rfl rfl hx⟩
      exact SelfCover.fixed_or_smaller_descend (by simp only [BC.Value.size]; omega) hr hHσ
        fun hP' => ih hP' hw hHσ (hgP.tail rfl)
  | @tuple τ τ_k τ' τs k Pi Pi' he hP hk hr ih =>
      subst he hP
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hw := BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt)
      have hHσ : SelfCover.HdrFixed D g τs[k] :=
        hH.of_read fun Q x hx => ⟨_, .tuple rfl rfl hk hx⟩
      have hs := BC.Values.size_getElem_lt hlt
      exact SelfCover.fixed_or_smaller_descend (by simp only [BC.Value.size]; omega) hr hHσ
        fun hP' => ih hP' hw hHσ (hgP.tail rfl)
  | @cons τ υ_k τ' T n k τs υs ηs Pi Pi' he hP hk hr ih =>
      subst he hP
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hw := (BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt)
      have hHσ : SelfCover.HdrFixed D g υs[k] :=
        hH.of_read fun Q x hx => ⟨_, .cons (ηs := []) rfl rfl hk hx⟩
      have hs := BC.Values.size_getElem_lt hlt
      exact SelfCover.fixed_or_smaller_descend (by simp only [BC.Value.size]; omega) hr hHσ
        fun hP' => ih hP' hw hHσ (hgP.tail rfl)
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he hP hd hle hk hr _ =>
      subst he hP
      have hfix : SelfCover.Fixed g (.adt T (αs.map BC.LftVar.ofOpt) τs) :=
        hH [] _ (.nil rfl) T _ τs rfl
      have h₁ : SelfCover.URead D (.adt T (αs.map BC.LftVar.ofOpt) τs) [.ctorField n k ηs] τ_k :=
        .adt rfl rfl hd hle hk (.nil rfl)
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hwk := BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt
      exact .inl (hr.fixed hD hwk (hgP.tail rfl) (h₁.fixed hD hwf (hgP.single rfl) hfix))

/-- Along `uread^j` from a `HdrFixed` type, the reads are `g`-fixed or shrink at each step. -/
theorem SelfCover.UReadIter.fixed_or_smaller (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {ρ ρ_j : BC.Value}
    {P : List SelfCover.UProj} (hne : P ≠ []) (hwf : ρ.WellFormed D Δ)
    (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g P) {j : Nat}
    (h : SelfCover.UReadIter D ρ P j ρ_j) :
    SelfCover.Fixed g ρ_j ∨ (ρ_j.size + j ≤ ρ.size ∧ SelfCover.HdrFixed D g ρ_j) := by
  induction h with
  | zero he =>
      subst he
      exact .inr ⟨by omega, hH⟩
  | @succ k ρ₁ ρ₂ hi hr ih =>
      have hw₁ := hi.wellFormed hD hwf
      rcases ih with hf | ⟨hle, hH₁⟩
      · exact .inl (hr.fixed hD hw₁ hgP hf)
      · rcases hr.fixed_or_smaller hD hne hw₁ hH₁ hgP with hf | ⟨hlt, hH₂⟩
        · exact .inl hf
        · exact .inr ⟨by omega, hH₂⟩

/-- Past the size of a `HdrFixed` type, its reads are `g`-fixed. -/
theorem SelfCover.UReadIter.fixed_of_size_lt (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {ρ ρ_j : BC.Value}
    {P : List SelfCover.UProj} (hne : P ≠ []) (hwf : ρ.WellFormed D Δ)
    (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g P) {j : Nat}
    (h : SelfCover.UReadIter D ρ P j ρ_j) (hj : ρ.size < j) : SelfCover.Fixed g ρ_j := by
  rcases h.fixed_or_smaller hD hne hwf hH hgP with hf | ⟨hle, -⟩
  · exact hf
  · omega

/-- (K1) along `uread^j`. -/
theorem SelfCover.UReadIter.mapOpt (hD : D.WellFormed) {g : Option Lifetime → Option Lifetime}
    {τ r : BC.Value} {P : List SelfCover.UProj} {j : Nat}
    (h : SelfCover.UReadIter D τ P j r) (hwf : τ.WellFormed D Δ) (hgP : SelfCover.InstFixed g P) :
    SelfCover.UReadIter D (τ.mapOptLifetimes g) P j (r.mapOptLifetimes g) := by
  induction h with
  | zero he =>
      subst he
      exact .zero rfl
  | succ hi hr ih => exact .succ ih (hr.mapOpt hD (hi.wellFormed hD hwf) hgP)

/-- **Hide side of the key lemma.** If the reads of `σ` are eventually below those of a
    `HdrFixed` type `ρ`, they are eventually below those of `g(ρ)`. -/
theorem SelfCover.EvRel.mapOpt_right (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {Γ : BC.LftCtx}
    {P : List SelfCover.UProj} (hne : P ≠ []) {σ ρ : BC.Value} (hwf : ρ.WellFormed D Δ)
    (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g P)
    (h : SelfCover.EvRel D Δ Γ P σ ρ) :
    SelfCover.EvRel D Δ Γ P σ (ρ.mapOptLifetimes g) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + ρ.size + 1, fun j hj σ_j hσ => ?_⟩
  rcases hN j (by omega) σ_j hσ with hf | ⟨ρ_j, hρ, Α, hs⟩
  · exact .inl hf
  · have hfix := hρ.fixed_of_size_lt hD hne hwf hH hgP (by omega)
    have hmap := hρ.mapOpt hD hwf hgP
    rw [hfix] at hmap
    exact .inr ⟨ρ_j, hmap, Α, hs⟩

/-- Backward (K1), existence: what `uread` reads in `g(τ)` it reads in `τ`. -/
theorem SelfCover.URead.exists_of_mapOpt (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} (Pi : List SelfCover.UProj) :
    SelfCover.InstFixed g Pi → ∀ (n : Nat) {τ r' : BC.Value}, τ.size < n → τ.WellFormed D Δ →
      SelfCover.URead D (τ.mapOptLifetimes g) Pi r' → ∃ r, SelfCover.URead D τ Pi r := by
  induction Pi with
  | nil => exact fun _ _ τ _ _ _ _ => ⟨τ, .nil rfl⟩
  | cons e Pi' ihP =>
      intro hgP n
      have hgP' : SelfCover.InstFixed g Pi' := hgP.tail rfl
      induction n with
      | zero => exact fun hs => absurd hs (Nat.not_lt_zero _)
      | succ n ihn =>
          intro τ r' hs hwf h
          have hne : e :: Pi' ≠ [] := List.cons_ne_nil e Pi'
          cases τ with
          | mutLoan a σ =>
              obtain ⟨hwσ, hα⟩ := BC.Value.WellFormed.mutLoan_iff.mp hwf
              obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hα
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨r, hr⟩ := ihn (by simp only [BC.Value.size] at hs; omega) hwσ
                (h.mutLoan_inv hne)
              exact ⟨r, .mutLoan (α := b) (by simp) hne hr⟩
          | shrLoan a σ =>
              obtain ⟨hwσ, hα⟩ := BC.Value.WellFormed.shrLoan_iff.mp hwf
              obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hα
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨r, hr⟩ := ihn (by simp only [BC.Value.size] at hs; omega) hwσ
                (h.shrLoan_inv hne)
              exact ⟨r, .shrLoan (α := b) (by simp) hne hr⟩
          | resLoan a p c b' f =>
              have hw := BC.Value.WellFormed.resLoan_iff.mp hwf
              obtain ⟨b₁, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.1
              obtain ⟨b₂, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.2
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨r, hr⟩ := ihn (by simp only [BC.Value.size] at hs; omega) hw.2.2.2.2.1
                (h.resLoan_inv hne)
              exact ⟨r, .resLoan (α := b₁) (β := b₂) (τ_p := p) (τ_c := c) (by simp) hne hr⟩
          | box σ =>
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨rfl, hr⟩ := h.box_inv
              obtain ⟨r, hr'⟩ := ihP hgP' (σ.size + 1) (Nat.lt_add_one _)
                (BC.Value.WellFormed.box_iff.mp hwf) hr
              exact ⟨r, .box rfl rfl hr'⟩
          | mutBorrow a p c =>
              have hw := BC.Value.WellFormed.mutBorrow_iff.mp hwf
              obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2
              obtain ⟨rfl, hr⟩ := SelfCover.URead.mutBorrow_inv (α := g b)
                (by simpa [BC.Value.mapOptLifetimes] using h)
              obtain ⟨r, hr'⟩ := ihP hgP' (c.size + 1) (Nat.lt_add_one _) hw.2.2.1 hr
              exact ⟨r, .mutBorrow (α := b) (τ_p := p) (by simp) rfl hr'⟩
          | resBorrow a p b' f =>
              have hw := BC.Value.WellFormed.resBorrow_iff.mp hwf
              obtain ⟨b₁, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
              obtain ⟨b₂, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
              obtain ⟨rfl, hr⟩ := SelfCover.URead.resBorrow_inv (α := g b₁) (β := g b₂)
                (by simpa [BC.Value.mapOptLifetimes] using h)
              obtain ⟨r, hr'⟩ := ihP hgP' (p.size + 1) (Nat.lt_add_one _) hw.2.1 hr
              exact ⟨r, .resBorrow (α := b₁) (β := b₂) (τ_f := f) (by simp) rfl hr'⟩
          | tuple τs =>
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨k, x, rfl, hk, hr⟩ := h.tuple_inv
              rw [List.getElem?_map] at hk
              obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hy
              obtain ⟨r, hr'⟩ := ihP hgP' (τs[k].size + 1) (Nat.lt_add_one _)
                (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt)) hr
              exact ⟨r, .tuple rfl rfl hy hr'⟩
          | cons T m τs υs =>
              simp only [BC.Value.mapOptLifetimes] at h
              obtain ⟨k, ηs, x, rfl, hk, hr⟩ := h.cons_inv
              rw [List.getElem?_map] at hk
              obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hy
              obtain ⟨r, hr'⟩ := ihP hgP' (υs[k].size + 1) (Nat.lt_add_one _)
                ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt)) hr
              exact ⟨r, .cons rfl rfl hy hr'⟩
          | adt T ℓs τs =>
              obtain ⟨⟨T_d, hd, hlenα, -⟩, -, hcl⟩ := BC.Value.WellFormed.adt_iff.mp hwf
              obtain ⟨βs, rfl⟩ : ∃ βs : List (Option Lifetime), ℓs = βs.map BC.LftVar.ofOpt := by
                clear hd hlenα hwf h hs
                induction ℓs with
                | nil => exact ⟨[], rfl⟩
                | cons a ℓs ih =>
                    obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp
                      (hcl a List.mem_cons_self)
                    obtain ⟨βs, rfl⟩ := ih fun x hx => hcl x (List.mem_cons_of_mem _ hx)
                    exact ⟨b :: βs, rfl⟩
              rw [SelfCover.adt_mapOpt] at h
              obtain ⟨n', k, ηs, T_d', x, rfl, hd', hle, hk, hr⟩ := h.adt_inv
              obtain rfl := hd.unique hd'
              rw [← SelfCover.fieldTypes_inst_map hD hd (by simpa using hlenα.symm) τs hle
                (hgP.head rfl), List.getElem?_map] at hk
              obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hy
              obtain ⟨r, hr'⟩ := ihP hgP' (_ + 1) (Nat.lt_add_one _)
                (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt) hr
              exact ⟨r, .adt rfl rfl hd hle hy hr'⟩
          | _ =>
              exact absurd (h.opaque_inv (by simp [BC.Value.mapOptLifetimes, SelfCover.Opaque])).1
                hne

/-- Backward (K1): the reads of `g(τ)` are the `g`-images of the reads of `τ`. -/
theorem SelfCover.URead.of_mapOpt (hD : D.WellFormed) {g : Option Lifetime → Option Lifetime}
    {τ r' : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (τ.mapOptLifetimes g) Pi r') (hwf : τ.WellFormed D Δ)
    (hgP : SelfCover.InstFixed g Pi) :
    ∃ r, SelfCover.URead D τ Pi r ∧ r' = r.mapOptLifetimes g := by
  obtain ⟨r, hr⟩ := SelfCover.URead.exists_of_mapOpt hD Pi hgP (τ.size + 1)
    (Nat.lt_add_one _) hwf h
  exact ⟨r, hr, h.det (hr.mapOpt hD hwf hgP)⟩

theorem SelfCover.UReadIter.of_mapOpt (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {τ r' : BC.Value}
    {P : List SelfCover.UProj} {j : Nat} (h : SelfCover.UReadIter D (τ.mapOptLifetimes g) P j r')
    (hwf : τ.WellFormed D Δ) (hgP : SelfCover.InstFixed g P) :
    ∃ r, SelfCover.UReadIter D τ P j r ∧ r' = r.mapOptLifetimes g := by
  induction h with
  | zero he =>
      subst he
      exact ⟨τ, .zero rfl, rfl⟩
  | succ _ hr ih =>
      obtain ⟨r₁, hi₁, rfl⟩ := ih
      obtain ⟨r, hr', rfl⟩ := hr.of_mapOpt hD (hi₁.wellFormed hD hwf) hgP
      exact ⟨r, .succ hi₁ hr', rfl⟩

/-- **Reveal side of the key lemma.** If the reads of a `HdrFixed` type `ρ` are eventually
    below those of `σ'`, so are the reads of `g(ρ)`. -/
theorem SelfCover.EvRel.mapOpt_left (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {Γ : BC.LftCtx}
    {P : List SelfCover.UProj} (hne : P ≠ []) {ρ σ' : BC.Value} (hwf : ρ.WellFormed D Δ)
    (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g P)
    (h : SelfCover.EvRel D Δ Γ P ρ σ') :
    SelfCover.EvRel D Δ Γ P (ρ.mapOptLifetimes g) σ' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + ρ.size + 1, fun j hj σ_j hσ => ?_⟩
  obtain ⟨ρ_j, hρ, rfl⟩ := hσ.of_mapOpt hD hwf hgP
  rw [hρ.fixed_of_size_lt hD hne hwf hH hgP (by omega)]
  exact hN j (by omega) ρ_j hρ

theorem SelfCover.EvFallback.mapOpt (hD : D.WellFormed)
    {g : Option Lifetime → Option Lifetime} {Γ : BC.LftCtx}
    {P : List SelfCover.UProj} (hne : P ≠ []) {ρ : BC.Value} (hwf : ρ.WellFormed D Δ)
    (hH : SelfCover.HdrFixed D g ρ) (hgP : SelfCover.InstFixed g P)
    (h : SelfCover.EvFallback D Δ Γ P ρ) :
    SelfCover.EvFallback D Δ Γ P (ρ.mapOptLifetimes g) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + ρ.size + 1, fun j hj σ_j hσ => ?_⟩
  obtain ⟨ρ_j, hρ, rfl⟩ := hσ.of_mapOpt hD hwf hgP
  rw [hρ.fixed_of_size_lt hD hne hwf hH hgP (by omega)]
  exact hN j (by omega) ρ_j hρ

end BorrowCheck.LLBCA

end
