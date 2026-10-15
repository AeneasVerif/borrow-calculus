/-
  BorrowCheck.BC.Proofs.HR.Open — opening the dangling bound lifetimes of a
  subtyping derivation.

  A bound lifetime `⟨k, i⟩` that does not refer to an enclosing binder is only
  related to itself and to dead lifetimes (`LftLe.bound_left`,
  `LftLe.bound_right`), exactly like a live lifetime that nothing constrains.
  So replacing it by a lifetime `β_i` everywhere in a derivation yields a
  derivation, provided the free lifetimes `β⃗` themselves are first removed
  (mapped to `∅`) from the derivation: they may occur in intermediate types,
  where they are dead, and opening makes them live.

  `Value.openK β⃗ k τ` is that map (`∅` for the free `β⃗`, then `⟨k, i⟩ ↦ β_i`,
  at depth `k + d` under `d` binders). The main result, `subtypeBlock_openK`,
  transports the whole subtyping block along it, from a context `Γ` to any
  context `Γ'` that the free part of the map sends `Γ` into (`KMorph`).
  Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.HR.DeclExtend

@[expose] public section

namespace BorrowCheck.BC

/-! ### Definitions -/

/-- Map the free lifetimes `β⃗` to `∅`. Proof-only. -/
def Lifetime.killFree (βs : List Lifetime) : Option Lifetime → Option Lifetime
  | some γ => if γ ∈ βs then none else some γ
  | none => none

/-- `∅` for the free `β⃗`, then `⟨k, i⟩ ↦ β_i`. Proof-only. -/
def LftVar.openK (k : Nat) (βs : List Lifetime) (α : Option LftVar) : Option LftVar :=
  (LftVar.mapFree (Lifetime.killFree βs) α).bind (LftVar.openLft k (βs.map some))

/-- `LftVar.openK` on both ends of every constraint. Proof-only. -/
def LftVarConstraint.openK (k : Nat) (βs : List Lifetime) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun c => ⟨LftVar.openK k βs c.shorter, LftVar.openK k βs c.longer⟩)

/-- `Value.openLft` after removing the free `β⃗`. Proof-only. -/
def Value.openK (βs : List Lifetime) (k : Nat) (τ : Value) : Value :=
  (τ.mapOptLifetimes (Lifetime.killFree βs)).openLft k (βs.map some)

/-- A map on optional lifetimes sends the orderings and the dead lifetimes of
    `Γ` to those of `Γ'`. Proof-only. -/
structure KMorph (f : Option LftVar → Option LftVar) (Γ Γ' : LftCtx) : Prop where
  lftLe : ∀ {a b}, LftLe Γ a b → LftLe Γ' (f a) (f b)
  lftDead : ∀ {a}, LftDead Γ a → LftDead Γ' (f a)

/-! ### Lifetimes -/

@[simp] theorem Lifetime.killFree_none (βs : List Lifetime) :
    Lifetime.killFree βs none = none := rfl

theorem LftVar.openK_eq (k : Nat) (βs : List Lifetime) (α : Option LftVar) :
    LftVar.openK k βs α =
      (LftVar.mapFree (Lifetime.killFree βs) α).bind (LftVar.openLft k (βs.map some)) := rfl

@[simp] theorem LftVar.openK_none (k : Nat) (βs : List Lifetime) :
    LftVar.openK k βs none = none := rfl

theorem LftVar.openK_free (k : Nat) (βs : List Lifetime) (γ : Lifetime) :
    LftVar.openK k βs (some (.free γ)) = if γ ∈ βs then none else some (.free γ) := by
  by_cases h : γ ∈ βs
  · simp [LftVar.openK, LftVar.mapFree, Lifetime.killFree, h, LftVar.ofOpt]
  · simp [LftVar.openK, LftVar.mapFree, Lifetime.killFree, h, LftVar.ofOpt, LftVar.openLft]

theorem LftVar.openK_bound (k : Nat) (βs : List Lifetime) (b : BoundLft) :
    LftVar.openK k βs (some (.bound b)) = LftVar.openLft k (βs.map some) (.bound b) := rfl

/-- The opened image of a free lifetime is never bound. -/
theorem LftVar.openK_free_ne_bound (k : Nat) (βs : List Lifetime) (γ : Lifetime)
    (b : BoundLft) : LftVar.openK k βs (some (.free γ)) ≠ some (.bound b) := by
  rw [LftVar.openK_free]
  by_cases h : γ ∈ βs
  · simp [h]
  · simp [h]

/-- Opening a dangling bound lifetime is an endomorphism of every context: it is
    only related to itself and to dead lifetimes. -/
theorem LftLe.openLft_bind {Γ : LftCtx} (k : Nat) (βs : List (Option Lifetime))
    {α β : Option LftVar} (h : LftLe Γ α β) :
    LftLe Γ (α.bind (LftVar.openLft k βs)) (β.bind (LftVar.openLft k βs)) := by
  rcases β with _ | ⟨β⟩ | b
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases h.bound_right rfl with heq | hdead
    · subst heq
      exact .refl rfl
    · rcases α with _ | ⟨α⟩ | a
      · exact .deadLe hdead
      · exact .deadLe hdead
      · cases hdead

theorem LftDead.openLft_bind {Γ : LftCtx} (k : Nat) (βs : List (Option Lifetime))
    {α : Option LftVar} (h : LftDead Γ α) :
    LftDead Γ (α.bind (LftVar.openLft k βs)) := by
  cases h with
  | mem hn => exact .mem hn
  | empty => exact .empty

/-- The free part of `openK` and the opening compose into a morphism. -/
theorem KMorph.openK {Γ Γ' : LftCtx} {βs : List Lifetime}
    (h : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ') (k : Nat) :
    KMorph (LftVar.openK k βs) Γ Γ' :=
  ⟨fun hle => (h.lftLe hle).openLft_bind k _, fun hd => (h.lftDead hd).openLft_bind k _⟩

/-- A morphism can be weakened on its target side. -/
theorem KMorph.mono {f : Option LftVar → Option LftVar} {Γ Γ' Γ'' : LftCtx}
    (h : KMorph f Γ Γ') (h' : Ctx.Le Γ' Γ'') : KMorph f Γ Γ'' :=
  ⟨fun hle => h'.lftLe (h.lftLe hle), fun hd => h'.lftDead (h.lftDead hd)⟩

/-- The free part of `openK` keeps or removes each free lifetime. -/
theorem LftVar.mapFree_killFree_free (βs : List Lifetime) (x : Lifetime) :
    LftVar.mapFree (Lifetime.killFree βs) (some (.free x)) = none ∨
      LftVar.mapFree (Lifetime.killFree βs) (some (.free x)) = some (.free x) := by
  by_cases h : x ∈ βs
  · left
    simp [LftVar.mapFree, Lifetime.killFree, h, LftVar.ofOpt]
  · right
    simp [LftVar.mapFree, Lifetime.killFree, h, LftVar.ofOpt]

@[simp] theorem LftVar.mapFree_killFree_none (βs : List Lifetime) :
    LftVar.mapFree (Lifetime.killFree βs) none = none := rfl

@[simp] theorem LftVar.mapFree_killFree_bound (βs : List Lifetime) (b : BoundLft) :
    LftVar.mapFree (Lifetime.killFree βs) (some (.bound b)) = some (.bound b) := rfl

/-- **Killing along a morphism** that keeps or removes each free lifetime. -/
theorem KMorph.kill {f : Option LftVar → Option LftVar} {Γ Γ' : LftCtx}
    (h : KMorph f Γ Γ')
    (hfree : ∀ x, f (some (.free x)) = none ∨ f (some (.free x)) = some (.free x))
    (hnone : f none = none) (γ : Option LftVar) (hγ : ∀ b, γ ≠ some (.bound b)) :
    KMorph f (Γ.kill γ) (Γ'.kill (f γ)) := by
  have hdead : ∀ {α}, LftDead (Γ.kill γ) α → LftDead (Γ'.kill (f γ)) (f α) := by
    intro α hd
    cases hd with
    | @mem α hnot =>
        rcases hfree α with hα | hα
        · rw [hα]
          exact .empty
        · rw [hα]
          by_cases hlive : LftLive Γ α
          · have hle := h.lftLe (LftLive.le_of_not_live_kill hlive hnot)
            rw [hα] at hle
            rcases γ with _ | ⟨γ⟩ | b
            · exact (hnot hlive).elim
            · rcases hfree γ with hγ' | hγ'
              · rw [hγ'] at hle ⊢
                exact (LftDead.leDead .empty hle).kill_mono _
              · rw [hγ'] at hle ⊢
                exact .leDead (LftDead.killed Γ' (some γ)) (hle.kill_mono _)
            · exact (hγ b rfl).elim
          · have hd := h.lftDead (.mem hlive)
            rw [hα] at hd
            exact hd.kill_mono _
    | empty =>
        rw [hnone]
        exact .empty
  refine ⟨?_, hdead⟩
  intro α β hle
  induction hle with
  | refl heq => exact .refl (congrArg f heq)
  | assum hc => exact (h.lftLe (.assum (Γ.kill_constraints_subset γ hc))).kill_mono _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- The kill premises of the subtyping rules, along `openK`. -/
theorem KMorph.kill_openK {Γ Γ' : LftCtx} {βs : List Lifetime}
    (h : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ') (k : Nat)
    (α : Option LftVar) :
    KMorph (LftVar.mapFree (Lifetime.killFree βs)) (Γ.kill α)
      (Γ'.kill (LftVar.openK k βs α)) := by
  rcases α with _ | ⟨γ⟩ | b
  · exact h
  · have hk := h.kill (LftVar.mapFree_killFree_free βs) rfl (some (.free γ))
      (fun b hb => by cases hb)
    have he : LftVar.openK k βs (some (.free γ)) =
        LftVar.mapFree (Lifetime.killFree βs) (some (.free γ)) := by
      rcases LftVar.mapFree_killFree_free βs γ with h₀ | h₀
      · rw [LftVar.openK_eq, h₀]
        rfl
      · rw [LftVar.openK_eq, h₀]
        rfl
    rw [he]
    exact hk
  · exact h.mono (Ctx.Le.kill_self Γ' _)

theorem KMorph.lftComp {f : Option LftVar → Option LftVar} {Γ Γ' : LftCtx}
    (h : KMorph f Γ Γ') {var : Variance} {α β : Option LftVar}
    (hc : LftComp Γ var α β) : LftComp Γ' var (f α) (f β) := by
  cases var with
  | covariant => exact h.lftLe hc
  | contravariant => exact h.lftLe hc
  | invariant => exact ⟨h.lftLe hc.1, h.lftLe hc.2⟩

/-! ### Commutation lemmas -/

/-- Mapping the free lifetimes, or opening first. -/
theorem LftVar.mapFree_openLft (g : Option Lifetime → Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) (x : Option LftVar) :
    LftVar.mapFree g (x.bind (LftVar.openLft k a)) =
      (LftVar.mapFree g x).bind (LftVar.openLft k (a.map g)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rcases hg : g none with _ | γ
    · simp [LftVar.mapFree, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
  · rcases hg : g (some γ) with _ | γ'
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
  · by_cases hd : d = k
    · subst hd
      rcases ha : a[i]? with _ | b
      · simp [LftVar.mapFree, LftVar.openLft, ha]
      · rcases b with _ | b
        · rcases hg : g none with _ | γ
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
        · rcases hg : g (some b) with _ | γ
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, LftVar.openLft, hd]

/-- Openings at two different binders commute (the opening lifetimes are free). -/
theorem LftVar.openLft_comm {j j' : Nat} (hj : j ≠ j') (a b : List (Option Lifetime))
    (x : Option LftVar) :
    (x.bind (LftVar.openLft j a)).bind (LftVar.openLft j' b) =
      (x.bind (LftVar.openLft j' b)).bind (LftVar.openLft j a) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = j
    · subst hd
      have hd' : d ≠ j' := hj
      rcases ha : a[i]? with _ | c
      · simp [LftVar.openLft, ha, hd']
      · rcases c with _ | c
        · simp [LftVar.openLft, ha, hd', LftVar.ofOpt]
        · simp [LftVar.openLft, ha, hd', LftVar.ofOpt]
    · by_cases hd' : d = j'
      · subst hd'
        rcases hb : b[i]? with _ | c
        · simp [LftVar.openLft, hb, hd]
        · rcases c with _ | c
          · simp [LftVar.openLft, hb, hd, LftVar.ofOpt]
          · simp [LftVar.openLft, hb, hd, LftVar.ofOpt]
      · simp [LftVar.openLft, hd, hd']

/-- Opening below a shift, or shifting an opened lifetime. -/
theorem LftVar.openLft_shift {c k : Nat} (hc : c ≤ k) (a : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift c)).bind (LftVar.openLft (k + 1) a) =
      (x.bind (LftVar.openLft k a)).map (LftVar.shift c) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c ≤ d
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.openLft, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.openLft, hcd, hd]
    · have hd : d ≠ k := by omega
      have hd1 : d ≠ k + 1 := by omega
      simp [LftVar.shift, LftVar.openLft, hcd, hd, hd1]

theorem Value.mapOptLifetimes_openLft (g : Option Lifetime → Option Lifetime)
    (a : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k a).mapOptLifetimes g = (τ.mapOptLifetimes g).openLft k (a.map g) := by
  have hl := LftVar.mapFree_openLft g
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).mapOptLifetimes g = (τ.mapOptLifetimes g).openLft k (a.map g)) →
      ∀ k, (τs.map (Value.openLft k a)).map (Value.mapOptLifetimes g) =
        (τs.map (Value.mapOptLifetimes g)).map (Value.openLft k (a.map g)) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.mapOptLifetimes]
  | tuple τs ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hl]
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | bot τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.mapFree, LftVarConstraint.openLft, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih₀ k, ih₁ k]

theorem Value.openLft_comm (a b : List (Option Lifetime)) (τ : Value) :
    ∀ {j j' : Nat}, j ≠ j' →
      (τ.openLft j a).openLft j' b = (τ.openLft j' b).openLft j a := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {j j' : Nat}, j ≠ j' →
      (τ.openLft j a).openLft j' b = (τ.openLft j' b).openLft j a) →
      ∀ {j j' : Nat}, j ≠ j' → (τs.map (Value.openLft j a)).map (Value.openLft j' b) =
        (τs.map (Value.openLft j' b)).map (Value.openLft j a) := by
    intro τs ih j j' hj
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hj)
  induction τ using Value.induct with
  | lit | var | symbolic => intro j j' _; simp only [Value.openLft]
  | tuple τs ih => intro j j' hj; simp only [Value.openLft, hlist τs ih hj]
  | mutBorrow α p c ihp ihc =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihc hj]
  | shrBorrow α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | mutLoan α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | shrLoan α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | resLoan α p c β f ihp ihc ihf =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihc hj, ihf hj]
  | resBorrow α p β f ihp ihf =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihf hj]
  | box τ ih => intro j j' hj; simp only [Value.openLft, ih hj]
  | adt T αs τs ih =>
      intro j j' hj
      simp only [Value.openLft, hlist τs ih hj, List.map_map, Function.comp_def,
        LftVar.openLft_comm hj]
  | cons T n τs υs ihτ ihυ =>
      intro j j' hj
      simp only [Value.openLft, hlist τs ihτ hj, hlist υs ihυ hj]
  | bot τ ih => intro j j' hj; simp only [Value.openLft, ih hj]
  | fnPtr n C τs τ ihs ih =>
      intro j j' hj
      have hj1 : j + 1 ≠ j' + 1 := by omega
      simp only [Value.openLft, hlist τs ihs hj1, ih hj1, LftVarConstraint.openLft,
        List.map_map, Function.comp_def, LftVar.openLft_comm hj1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro j j' hj; simp only [Value.openLft, ih₀ hj, ih₁ hj]

theorem Value.openLft_shiftLft_comm (a : List (Option Lifetime)) (τ : Value) :
    ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).openLft (k + 1) a = (τ.openLft k a).shiftLft c := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {c k : Nat}, c ≤ k →
      (τ.shiftLft c).openLft (k + 1) a = (τ.openLft k a).shiftLft c) →
      ∀ {c k : Nat}, c ≤ k → (τs.map (Value.shiftLft c)).map (Value.openLft (k + 1) a) =
        (τs.map (Value.openLft k a)).map (Value.shiftLft c) := by
    intro τs ih c k hc
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hc)
  induction τ using Value.induct with
  | lit | var | symbolic => intro c k _; simp only [Value.shiftLft, Value.openLft]
  | tuple τs ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, hlist τs ih hc]
  | mutBorrow α p q ihp ihq =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihq hc]
  | shrBorrow α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | mutLoan α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | shrLoan α τ ih =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ih hc]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihq hc, ihf hc]
  | resBorrow α p β f ihp ihf =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift hc, ihp hc, ihf hc]
  | box τ ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, ih hc]
  | adt T αs τs ih =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, hlist τs ih hc, List.map_map,
        Function.comp_def, LftVar.openLft_shift hc]
  | cons T n τs υs ihτ ihυ =>
      intro c k hc
      simp only [Value.shiftLft, Value.openLft, hlist τs ihτ hc, hlist υs ihυ hc]
  | bot τ ih => intro c k hc; simp only [Value.shiftLft, Value.openLft, ih hc]
  | fnPtr n C τs τ ihs ih =>
      intro c k hc
      have hc1 : c + 1 ≤ k + 1 := by omega
      simp only [Value.shiftLft, Value.openLft, hlist τs ihs hc1, ih hc1,
        LftVarConstraint.openLft, LftVarConstraint.shift, List.map_map, Function.comp_def,
        LftVar.openLft_shift hc1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hc; simp only [Value.shiftLft, Value.openLft, ih₀ hc, ih₁ hc]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_open {T_d : TypeDecl} {τs : List Value}
    {e : Value → Value} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

theorem LftVar.openLft_substLftVar {T_d : TypeDecl} {A : List Nat} {k : Nat}
    (hk : A.length ≤ k) (a : List (Option Lifetime))
    {αs : List (Option LftVar)} {α : Option LftVar} (h : LftVar.LC A α) :
    (T_d.substLftVar αs α).bind (LftVar.openLft k a) =
      T_d.substLftVar (αs.map (·.bind (LftVar.openLft k a))) α := by
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · exact TypeDecl.lftArg_map (f := (·.bind (LftVar.openLft k a))) rfl
  · have hd : d < A.length := by
      simp only [LftVar.LC] at h
      cases hA : A[d]? with
      | none => rw [hA] at h; exact h.elim
      | some m => exact (List.getElem?_eq_some_iff.mp hA).1
    simp [TypeDecl.substLftVar, LftVar.openLft, show d ≠ k by omega]

theorem LftVar.mapFree_substLftVar {T_d : TypeDecl} (g : Option Lifetime → Option Lifetime)
    (hg : g none = none) (αs : List (Option LftVar)) (α : Option LftVar) :
    LftVar.mapFree g (T_d.substLftVar αs α) =
      T_d.substLftVar (αs.map (LftVar.mapFree g)) α := by
  rcases α with _ | ⟨γ⟩ | b
  · simp [TypeDecl.substLftVar, LftVar.mapFree, hg, LftVar.ofOpt]
  · exact TypeDecl.lftArg_map (f := LftVar.mapFree g) (by simp [LftVar.mapFree, hg, LftVar.ofOpt])
  · rfl

/-- Instantiating a declared type commutes with mapping the free lifetimes. -/
theorem Value.mapOptLifetimes_substDecl (T_d : TypeDecl) (g : Option Lifetime → Option Lifetime)
    (hg : g none = none) (f : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value),
      (f.substDecl T_d αs τs).mapOptLifetimes g =
        f.substDecl T_d (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimes g)) := by
  have hlist : ∀ (fs : List Value),
      (∀ f ∈ fs, ∀ (αs : List (Option LftVar)) (τs : List Value),
        (f.substDecl T_d αs τs).mapOptLifetimes g =
          f.substDecl T_d (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimes g))) →
      ∀ (αs : List (Option LftVar)) (τs : List Value),
      (fs.map (Value.substDecl T_d αs τs)).map (Value.mapOptLifetimes g) =
        fs.map (Value.substDecl T_d (αs.map (LftVar.mapFree g))
          (τs.map (Value.mapOptLifetimes g))) := by
    intro fs ih αs τs
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf αs τs)
  have hl := LftVar.mapFree_substLftVar (T_d := T_d) g hg
  induction f using Value.induct with
  | lit | symbolic => intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes]
  | var a =>
      intro αs τs
      simp only [Value.substDecl, TypeDecl.tyArg_map_open]
      cases T_d.tyArg τs a with
      | none => simp only [Option.getD_none, Option.map_none, Value.mapOptLifetimes]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, hlist fs ih αs τs]
  | mutBorrow α p c ihp ihc =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, hl, ihp αs τs, ihc αs τs]
  | shrBorrow α τ ih =>
      intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, hl, ih αs τs]
  | mutLoan α τ ih =>
      intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, hl, ih αs τs]
  | shrLoan α τ ih =>
      intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, hl, ih αs τs]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, hl, ihp αs τs, ihc αs τs, ihf αs τs]
  | resBorrow α p β f ihp ihf =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, hl, ihp αs τs, ihf αs τs]
  | box τ ih => intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, ih αs τs]
  | adt U βs fs ih =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, hlist fs ih αs τs, List.map_map,
        Function.comp_def, hl]
  | cons U k fs gs ihf ihg =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, hlist fs ihf αs τs, hlist gs ihg αs τs]
  | bot τ ih => intro αs τs; simp only [Value.substDecl, Value.mapOptLifetimes, ih αs τs]
  | fnPtr n C fs τ ihs ih =>
      intro αs τs
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (LftVar.mapFree g) =
          (αs.map (LftVar.mapFree g)).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun α _ => LftVar.mapFree_map_shift g 0 α)
      have hτs : (τs.map (Value.shiftLft 0)).map (Value.mapOptLifetimes g) =
          (τs.map (Value.mapOptLifetimes g)).map (Value.shiftLft 0) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun τ _ => Value.mapOptLifetimes_shiftLft g τ 0)
      simp only [Value.substDecl, Value.mapOptLifetimes, hlist fs ihs, ih, hαs, hτs,
        LftVarConstraint.mapFree, TypeDecl.substConstraints, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs
      simp only [Value.substDecl, Value.mapOptLifetimes, ih₀ αs τs, ih₁ αs τs]

/-- Instantiating a locally closed declared type commutes with opening a
    binder that does not enclose it. -/
theorem Value.openLft_substDecl (T_d : TypeDecl) (a : List (Option Lifetime)) (f : Value) :
    ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value), f.LC A →
      A.length ≤ k →
      (f.substDecl T_d αs τs).openLft k a =
        f.substDecl T_d (αs.map (·.bind (LftVar.openLft k a))) (τs.map (Value.openLft k a)) := by
  have hlist : ∀ (fs : List Value),
      (∀ f ∈ fs, ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value),
        f.LC A → A.length ≤ k →
        (f.substDecl T_d αs τs).openLft k a =
          f.substDecl T_d (αs.map (·.bind (LftVar.openLft k a))) (τs.map (Value.openLft k a))) →
      ∀ (A : List Nat) (k : Nat) (αs : List (Option LftVar)) (τs : List Value),
      Values.LC A fs → A.length ≤ k →
      (fs.map (Value.substDecl T_d αs τs)).map (Value.openLft k a) =
        fs.map (Value.substDecl T_d (αs.map (·.bind (LftVar.openLft k a)))
          (τs.map (Value.openLft k a))) := by
    intro fs ih A k αs τs h hk
    rw [Values.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A k αs τs (h f hf) hk)
  induction f using Value.induct with
  | lit | symbolic => intro A k αs τs _ _; simp only [Value.substDecl, Value.openLft]
  | var b =>
      intro A k αs τs _ _
      simp only [Value.substDecl, TypeDecl.tyArg_map_open]
      cases T_d.tyArg τs b with
      | none => simp only [Option.getD_none, Option.map_none, Value.openLft]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, hlist fs ih A k αs τs h hk]
  | mutBorrow α p c ihp ihc =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ihp A k αs τs h.2.1 hk, ihc A k αs τs h.2.2 hk]
  | shrBorrow α τ ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | mutLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | shrLoan α τ ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        ih A k αs τs h.2 hk]
  | resLoan α p c β f ihp ihc ihf =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.2.1, ihp A k αs τs h.2.1 hk,
        ihc A k αs τs h.2.2.1 hk, ihf A k αs τs h.2.2.2.2 hk]
  | resBorrow α p β f ihp ihf =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, LftVar.openLft_substLftVar hk a h.1,
        LftVar.openLft_substLftVar hk a h.2.2.1, ihp A k αs τs h.2.1 hk,
        ihf A k αs τs h.2.2.2 hk]
  | box τ ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, ih A k αs τs h hk]
  | adt U βs fs ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, hlist fs ih A k αs τs h.2 hk, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => LftVar.openLft_substLftVar hk a (h.1 β hβ))
  | cons U m fs gs ihf ihg =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, hlist fs ihf A k αs τs h.1 hk,
        hlist gs ihg A k αs τs h.2 hk]
  | bot τ ih =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, ih A k αs τs h hk]
  | fnPtr n C fs τ ihs ih =>
      intro A k αs τs h hk
      have hk1 : (n :: A).length ≤ k + 1 := by simp only [List.length_cons]; omega
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (·.bind (LftVar.openLft (k + 1) a)) =
          (αs.map (·.bind (LftVar.openLft k a))).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun α _ => LftVar.openLft_shift (Nat.zero_le k) a α)
      have hτs : (τs.map (Value.shiftLft 0)).map (Value.openLft (k + 1) a) =
          (τs.map (Value.openLft k a)).map (Value.shiftLft 0) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun τ _ => Value.openLft_shiftLft_comm a τ (Nat.zero_le k))
      simp only [Value.substDecl, Value.openLft, hlist fs ihs (n :: A) (k + 1) _ _ h.2.1 hk1,
        ih (n :: A) (k + 1) _ _ h.2.2 hk1, hαs, hτs, LftVarConstraint.openLft,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [LftVar.openLft_substLftVar hk1 a (h.1 c hc).1,
        LftVar.openLft_substLftVar hk1 a (h.1 c hc).2, hαs]
      simp only [List.map_map, Function.comp_def]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A k αs τs h hk
      simp only [Value.substDecl, Value.openLft, ih₀ A k αs τs h.1 hk, ih₁ A k αs τs h.2 hk]

/-! ### `Value.openK` -/

section OpenKEqns

variable (βs : List Lifetime) (k : Nat)

@[simp] theorem Value.openK_lit (l : Literal.Ty) : (Value.lit l).openK βs k = .lit l := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]
@[simp] theorem Value.openK_var (a : String) : (Value.var a).openK βs k = .var a := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]
@[simp] theorem Value.openK_symbolic (s : SymbolId) (l : Literal.Ty) :
    (Value.symbolic s l).openK βs k = .symbolic s l := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]
@[simp] theorem Value.openK_tuple (τs : List Value) :
    (Value.tuple τs).openK βs k = .tuple (τs.map (Value.openK βs k)) := by
  simp [Value.openK, Value.mapOptLifetimes, Value.openLft, Function.comp_def]
@[simp] theorem Value.openK_mutBorrow (α : Option LftVar) (p c : Value) :
    (Value.mutBorrow α p c).openK βs k =
      .mutBorrow (LftVar.openK k βs α) (p.openK βs k) (c.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_shrBorrow (α : Option LftVar) (τ : Value) :
    (Value.shrBorrow α τ).openK βs k = .shrBorrow (LftVar.openK k βs α) (τ.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_mutLoan (α : Option LftVar) (τ : Value) :
    (Value.mutLoan α τ).openK βs k = .mutLoan (LftVar.openK k βs α) (τ.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_shrLoan (α : Option LftVar) (τ : Value) :
    (Value.shrLoan α τ).openK βs k = .shrLoan (LftVar.openK k βs α) (τ.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_resBorrow (α : Option LftVar) (p : Value) (β : Option LftVar)
    (f : Value) :
    (Value.resBorrow α p β f).openK βs k =
      .resBorrow (LftVar.openK k βs α) (p.openK βs k) (LftVar.openK k βs β) (f.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_resLoan (α : Option LftVar) (p c : Value) (β : Option LftVar)
    (f : Value) :
    (Value.resLoan α p c β f).openK βs k =
      .resLoan (LftVar.openK k βs α) (p.openK βs k) (c.openK βs k) (LftVar.openK k βs β)
        (f.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft, LftVar.openK]
@[simp] theorem Value.openK_box (τ : Value) : (Value.box τ).openK βs k = .box (τ.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]
@[simp] theorem Value.openK_bot (τ : Value) : (Value.bot τ).openK βs k = .bot (τ.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]
@[simp] theorem Value.openK_adt (T : String) (αs : List (Option LftVar)) (τs : List Value) :
    (Value.adt T αs τs).openK βs k =
      .adt T (αs.map (LftVar.openK k βs)) (τs.map (Value.openK βs k)) := by
  simp [Value.openK, Value.mapOptLifetimes, Value.openLft, Function.comp_def, LftVar.openK]
@[simp] theorem Value.openK_cons (T : String) (n : Nat) (τs υs : List Value) :
    (Value.cons T n τs υs).openK βs k =
      .cons T n (τs.map (Value.openK βs k)) (υs.map (Value.openK βs k)) := by
  simp [Value.openK, Value.mapOptLifetimes, Value.openLft, Function.comp_def]
@[simp] theorem Value.openK_fnPtr (n : Nat) (C : List LftVarConstraint) (τs : List Value)
    (τ : Value) :
    (Value.fnPtr n C τs τ).openK βs k =
      .fnPtr n (LftVarConstraint.openK (k + 1) βs C) (τs.map (Value.openK βs (k + 1)))
        (τ.openK βs (k + 1)) := by
  simp [Value.openK, Value.mapOptLifetimes, Value.openLft, Function.comp_def, LftVar.openK,
    LftVarConstraint.openK, LftVarConstraint.mapFree, LftVarConstraint.openLft]
@[simp] theorem Value.openK_ifThenElse (s : SymbolId) (τ₀ τ₁ : Value) :
    (Value.ifThenElse s τ₀ τ₁).openK βs k = .ifThenElse s (τ₀.openK βs k) (τ₁.openK βs k) := by
  simp only [Value.openK, Value.mapOptLifetimes, Value.openLft]

end OpenKEqns

@[simp] theorem Value.shape_openK (βs : List Lifetime) (k : Nat) (τ : Value) :
    (τ.openK βs k).shape = τ.shape := by
  rw [Value.openK, Value.shape_openLft, Value.shape_mapOptLifetimes]

theorem Value.WellFormedRec.openK {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List Lifetime) (k : Nat) {τ : Value} (h : τ.WellFormedRec D Δ) :
    (τ.openK βs k).WellFormedRec D Δ := by
  rw [Value.openK, Value.WellFormedRec.openLft_iff hD]
  exact (Compat.wellFormedRec_iff hD (Value.compat_mapOptLifetimesRec hD _ h)).mp h

/-- Compatibility survives `openK` on both sides. -/
theorem Compat.openK {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ τ' : Value}
    (h : Compat D τ τ') (hw : τ.WellFormedRec D Δ) (βs : List Lifetime) (k : Nat) :
    Compat D (τ.openK βs k) (τ'.openK βs k) :=
  (Compat.iff_shape (hw.openK hD βs k)
    (((Compat.wellFormedRec_iff hD h).mp hw).openK hD βs k)).mpr
    (by rw [Value.shape_openK, Value.shape_openK]; exact h.toShape)

/-- The fields of a well-formed declaration are locally closed. -/
private theorem TypeDecl.ctor_fields_LC_open {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.LC [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).1

/-- The field types of a declared constructor commute with `openK`. -/
theorem TypeDecl.openK_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option LftVar))
    (τs : List Value) (βs : List Lifetime) (k : Nat) :
    (T_d.fieldTypes n αs τs).map (Value.openK βs k) =
      T_d.fieldTypes n (αs.map (LftVar.openK k βs)) (τs.map (Value.openK βs k)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply, Value.openK]
  rw [Value.mapOptLifetimes_substDecl T_d _ rfl,
    Value.openLft_substDecl T_d _ f [] k _ _ (TypeDecl.ctor_fields_LC_open hD hd n hf)
      (Nat.zero_le k)]
  simp only [List.map_map, Function.comp_def]
  rfl

/-- `openK` below a binder commutes with opening that binder at fresh
    lifetimes outside `β⃗`. -/
theorem LftVar.openK_openBody {γs : List Lifetime} {βs : List Lifetime}
    (hγ : ∀ γ ∈ γs, γ ∉ βs) (k : Nat) (x : Option LftVar) :
    LftVar.openK (k + 1) βs (x.bind (LftVar.openLft 0 (γs.map some))) =
      (LftVar.openK (k + 1) βs x).bind (LftVar.openLft 0 (γs.map some)) := by
  have hγs : (γs.map some).map (Lifetime.killFree βs) = γs.map some := by
    simp only [List.map_map]
    refine (List.map_congr_left (fun γ hm => ?_)).trans rfl
    simp [Lifetime.killFree, hγ γ hm]
  rw [LftVar.openK_eq, LftVar.mapFree_openLft, hγs, LftVar.openLft_comm (by omega),
    LftVar.openK_eq]

theorem Value.openK_openBody {γs : List Lifetime} {βs : List Lifetime}
    (hγ : ∀ γ ∈ γs, γ ∉ βs) (k : Nat) (τ : Value) :
    (τ.openBody (γs.map some)).openK βs (k + 1) =
      (τ.openK βs (k + 1)).openBody (γs.map some) := by
  have hγs : (γs.map some).map (Lifetime.killFree βs) = γs.map some := by
    simp only [List.map_map]
    refine (List.map_congr_left (fun γ hm => ?_)).trans rfl
    simp [Lifetime.killFree, hγ γ hm]
  simp only [Value.openK, Value.openBody]
  rw [Value.mapOptLifetimes_openLft, hγs, Value.openLft_comm _ _ _ (by omega)]

theorem LftVarConstraint.openK_openBody {γs : List Lifetime} {βs : List Lifetime}
    (hγ : ∀ γ ∈ γs, γ ∉ βs) (k : Nat) (C : List LftVarConstraint) :
    LftVarConstraint.openK (k + 1) βs (LftVarConstraint.openBody (γs.map some) C) =
      LftVarConstraint.openBody (γs.map some) (LftVarConstraint.openK (k + 1) βs C) := by
  simp only [LftVarConstraint.openK, LftVarConstraint.openBody, LftVarConstraint.openLft,
    List.map_map, Function.comp_def, LftVar.openK_openBody hγ]

/-! ### Contexts -/

/-- Killing more, in a context with more constraints, is a weakening. -/
theorem Ctx.Le.killSet_of_sub {P P' : LftCtx} (hlive : P.live = P'.live)
    (hc : P.constraints ⊆ P'.constraints) {K K' : Finset Lifetime} (hK : K ⊆ K') :
    Ctx.Le (P.killSet K) (P'.killSet K') := by
  classical
  refine ⟨fun c hc' => (LftLe.assum (hc (Finset.mem_filter.mp hc').1)).killSet_mono K',
    fun x hx => ?_⟩
  by_cases hl : x ∈ P.live
  · have hk : ∃ α ∈ K, LftLe P (some (.free x)) (some (.free α)) := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨hl, hn⟩)
    obtain ⟨α, hα, hle⟩ := hk
    rcases LftLe.dead_or_of_constraints_subset hc hle with hd | hle'
    · cases hd with
      | mem hn => exact absurd hl hn
    · exact (LftDead.killSet_mem P' (hK hα)).leDead (hle'.killSet_mono K')
  · exact (LftDead.mem (by rw [← hlive]; exact hl)).killSet_mono K'

/-- Opening the dangling bound lifetimes of the constraints of a binder only
    adds constraints and kills. -/
theorem Ctx.Le.extend_openLft (Γ : LftCtx) (γs : List Lifetime) (j : Nat)
    (b : List (Option Lifetime)) (C : List LftVarConstraint) :
    Ctx.Le (Γ.extend γs C) (Γ.extend γs (LftVarConstraint.openLft j b C)) := by
  have hlive : (Γ.extendPre γs C).live = (Γ.extendPre γs (LftVarConstraint.openLft j b C)).live := by
    ext x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live]
  have hc : (Γ.extendPre γs C).constraints ⊆
      (Γ.extendPre γs (LftVarConstraint.openLft j b C)).constraints := by
    intro c hc
    rcases c with ⟨u, v⟩
    rcases LftCtx.mem_extendPre_constraints hc with h | ⟨⟨c₀, hc₀, hs, hl⟩, hu, hv⟩
    · exact Finset.mem_union_left _ h
    · refine LftCtx.mem_extendPre_constraints_of
        (c := ⟨c₀.shorter.bind (LftVar.openLft j b), c₀.longer.bind (LftVar.openLft j b)⟩)
        (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩) (by simp [hs, LftVar.openLft])
        (by simp [hl, LftVar.openLft]) (hlive ▸ hu) (hlive ▸ hv)
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  refine Ctx.Le.killSet_of_sub hlive hc (fun x hx => ?_)
  obtain ⟨hl, c, hcC, hs, hd⟩ := LftCtx.mem_extendKilled.mp hx
  refine LftCtx.mem_extendKilled.mpr ⟨hlive ▸ hl,
    ⟨c.shorter.bind (LftVar.openLft j b), c.longer.bind (LftVar.openLft j b)⟩,
    List.mem_map.mpr ⟨c, hcC, rfl⟩, by simp [hs, LftVar.openLft], ?_⟩
  rcases hcl : c.longer with _ | ⟨y⟩ | bb
  · exact .empty
  · rw [hcl] at hd
    cases hd with
    | mem hn => exact .mem (by rw [← hlive]; exact hn)
  · rw [hcl] at hd
    cases hd

/-- **Opening a binder along the free part of `openK`.** -/
theorem KMorph.extend {Γ Γ' : LftCtx} {βs γs : List Lifetime}
    (h : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ')
    (hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live) (C : List LftVarConstraint) :
    KMorph (LftVar.mapFree (Lifetime.killFree βs)) (Γ.extend γs C)
      (Γ'.extend γs (C.map (fun c => ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
        LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))) := by
  classical
  set s := LftVar.mapFree (Lifetime.killFree βs) with hs
  let s₀ : Option LftVar → Option LftVar := fun a =>
    match a with
    | some (.free x) => if x ∈ γs then none else s a
    | a => s a
  have hs₀γ : ∀ x ∈ γs, s₀ (some (.free x)) = none := fun x hx => if_pos hx
  have hs₀n : ∀ a, (∀ γ ∈ γs, a ≠ some (.free γ)) → s₀ a = s a := by
    intro a ha
    rcases a with _ | ⟨x⟩ | b
    · rfl
    · exact if_neg (fun hx => ha x hx rfl)
    · rfl
  have hdeadγ : ∀ x ∈ γs, LftDead Γ (some (.free x)) := fun x hx => .mem (hγΓ x hx)
  have hd₀ : ∀ {a}, LftDead Γ a → LftDead Γ' (s₀ a) := by
    intro a hd
    by_cases ha : ∃ γ ∈ γs, a = some (.free γ)
    · obtain ⟨γ, hγ, rfl⟩ := ha
      rw [hs₀γ γ hγ]
      exact .empty
    · simp only [not_exists, not_and] at ha
      rw [hs₀n a ha]
      exact h.lftDead hd
  have hle₀ : ∀ {a b}, LftLe Γ a b → LftLe Γ' (s₀ a) (s₀ b) := by
    intro a b hle
    by_cases ha : ∃ γ ∈ γs, a = some (.free γ)
    · obtain ⟨γ, hγ, rfl⟩ := ha
      rw [hs₀γ γ hγ]
      exact .deadLe .empty
    · simp only [not_exists, not_and] at ha
      by_cases hb : ∃ γ ∈ γs, b = some (.free γ)
      · obtain ⟨γ, hγ, rfl⟩ := hb
        rw [hs₀γ γ hγ]
        exact .deadLe (hd₀ ((hdeadγ γ hγ).leDead hle))
      · simp only [not_exists, not_and] at hb
        rw [hs₀n a ha, hs₀n b hb]
        exact h.lftLe hle
  have himg : ∀ a, ∀ γ ∈ γs, s₀ a ≠ some (.free γ) := by
    intro a γ hγ heq
    rcases a with _ | ⟨x⟩ | b
    · cases heq
    · by_cases hx : x ∈ γs
      · rw [hs₀γ x hx] at heq
        cases heq
      · have hne : ∀ γ' ∈ γs, (some (.free x) : Option LftVar) ≠ some (.free γ') := by
          rintro γ' hγ' he
          cases he
          exact hx hγ'
        rw [hs₀n _ hne] at heq
        rcases LftVar.mapFree_killFree_free βs x with h₀ | h₀
        · rw [hs, h₀] at heq
          cases heq
        · rw [hs, h₀] at heq
          cases heq
          exact hx hγ
    · cases heq
  obtain ⟨hle, hdead⟩ := LftCtx.extend_map (Γ_d := Γ) (Γ := Γ') (βs := γs) (C := C) s s₀
    hle₀ hd₀ himg (fun a ha => (hs₀n a ha).symm)
    (fun x => (LftVar.mapFree_killFree_free βs x).imp id (fun h₀ => ⟨x, h₀⟩)) hγΓ
  exact ⟨hle, hdead⟩

/-- The ADT lifetime condition of `Forgettable-Adt` along a morphism. -/
theorem KMorph.adtLftForgettable {f : Option LftVar → Option LftVar} {Γ Γ' : LftCtx}
    (h : KMorph f Γ Γ') (hf : f none = none) {D : DeclCtx} {T : String}
    {αs : List (Option LftVar)} (ha : AdtLftForgettable D Γ T αs) :
    AdtLftForgettable D Γ' T (αs.map f) := by
  obtain ⟨T_d, hd, αs₀, hlen, hcomp, hcons⟩ := ha
  refine ⟨T_d, hd, αs₀.map f, by simpa only [List.length_map], fun i hi => ?_,
    fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using h.lftComp (hcomp i hi)
  · have hle := h.lftLe (hcons c hc)
    simpa only [TypeDecl.lftArg_map (f := f) hf] using hle

/-- `filterLe` along `openK`, up to dead lifetimes. -/
theorem KMorph.filterLe_openK {Γ Γ' : LftCtx} {βs : List Lifetime}
    (h : KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ') (k : Nat)
    {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (LftVar.openK k βs),
      β ∈ LftSet.filterLe Γ' (LftVar.openK k βs μ) (Α.image (LftVar.openK k βs)) ∨
        LftDead Γ' β :=
  LftSet.filterLe_image (h.openK k).lftLe (LftVar.openK_free_ne_bound k βs)

/-- `Compat.openK` with the opening inferred. -/
theorem Compat.openK' {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ τ' : Value}
    (h : Compat D τ τ') (hw : τ.WellFormedRec D Δ) {βs : List Lifetime} {k : Nat} :
    Compat D (τ.openK βs k) (τ'.openK βs k) :=
  h.openK hD hw βs k

theorem LftVarConstraint.openK_eq_openLft_map (k : Nat) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.openK k βs C =
      LftVarConstraint.openLft k (βs.map some)
        (C.map (fun c => ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter, LftVar.mapFree (Lifetime.killFree βs) c.longer⟩)) := by
  simp only [LftVarConstraint.openK, LftVarConstraint.openLft, List.map_map, Function.comp_def,
    LftVar.openK]

/-! ### Opening preserves subtyping -/

/-- Unfold `Value.openK` on constructors. -/
local macro "simp_openK" : tactic => `(tactic| simp only [Value.openK_lit, Value.openK_var,
    Value.openK_symbolic, Value.openK_tuple, Value.openK_mutBorrow, Value.openK_shrBorrow,
    Value.openK_mutLoan, Value.openK_shrLoan, Value.openK_resBorrow, Value.openK_resLoan,
    Value.openK_box, Value.openK_bot, Value.openK_adt, Value.openK_cons, Value.openK_fnPtr,
    Value.openK_ifThenElse])

set_option hygiene false in
/-- The case analysis shared by both halves of `subtypeBlock_openK`. -/
local macro "openKCases" : tactic => `(tactic| (
      case literalValue =>
          intros; rename_i he₀ he₁ κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp_openK
          exact .symbolicElim rfl rfl
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp_openK
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse] using
              ih (κ := κ) hK (by simp only [Value.WellFormedRec]) (by simp only [Value.WellFormedRec]))
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .ifThenElse rfl rfl (ih₀ hK h₀.2.1 h₁.2.1) (ih₁ hK h₀.2.2 h₁.2.2)
      case fSymbolic =>
          intros; subst_vars
          simp_openK
          exact .symbolic rfl
      case fIfThenElse =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ κ Γ' hK h₀
          subst he
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .ifThenElse rfl (ih₀ hK h₀.2.1) (ih₁ hK h₀.2.2)
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, -, hp₀, hc₀, hf₀⟩ := h₀
          obtain ⟨-, -, hp₁, hc₁, hf₁⟩ := h₁
          simp_openK
          have hp := ihp (κ := κ) hK hp₁ hp₀
          rw [Finset.image_empty] at hp
          exact .resLoan rfl rfl ((hK.openK κ).lftLe hα) ((hK.openK κ).lftLe hβ) hp
            ((ihc hK hc₀ hc₁).change_alpha (hK.filterLe_openK κ)) (ihf hK hf₀ hf₁)
      case resBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, hp₀, hf₀⟩ := h₀
          obtain ⟨-, hp₁, hf₁⟩ := h₁
          simp_openK
          have hf := ihf (κ := κ) hK hf₁ hf₀
          rw [Finset.image_empty] at hf
          exact .resBorrow rfl rfl ((hK.openK κ).lftLe hα) ((hK.openK κ).lftLe hβ)
            ((ihp hK hp₀ hp₁).change_alpha (hK.filterLe_openK κ)) hf
      case resLoanActivate =>
          intros; rename_i he₀ he₁ hd hcf _ ih κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨hpc, -, hp₀, hc₀, -⟩ := h₀
          simp_openK
          apply Subtype.resLoanActivate rfl rfl ((hK.openK κ).lftDead hd) (Compat.openK' hD hcf hc₀)
          simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse, Finset.image_empty] using ih hK (by simp only [Value.WellFormedRec]; exact ⟨hpc, hp₀, hc₀⟩)
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp_openK
          exact .resBorrowActivate rfl rfl ((hK.openK κ).lftDead hd)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₁
          obtain ⟨-, -, hp₁, hc₁, -⟩ := h₁
          simp_openK
          exact .resLoanDeadRight rfl rfl ((hK.openK κ).lftDead hd)
            (Compat.openK' hD hpc hp₁) (Compat.openK' hD hcf hc₁)
      case resBorrowRight =>
          intros; rename_i he₀ he₁ κ Γ' hK _ _
          subst he₀; subst he₁
          simp_openK
          exact .resBorrowRight rfl rfl
      case fResLoan =>
          intros; rename_i hv _ _ ihc ihf κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨hpc, -, hp₀, hc₀, hf₀⟩ := h₀
          simp_openK
          apply Forgettable.resLoan rfl
          · simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse] using ihc hK (by simp only [Value.WellFormedRec]; exact ⟨hpc, hp₀, hc₀⟩)
          · simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse] using
              ihf hK (by simp only [Value.WellFormedRec]; exact hf₀)
      case fResBorrow =>
          intros; rename_i hv _ ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨hpf, hp₀, hf₀⟩ := h₀
          simp_openK
          apply Forgettable.resBorrow rfl
          simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse] using ih hK (by simp only [Value.WellFormedRec]; exact ⟨hpf.symm, hf₀, hp₀⟩)
      case refl =>
          intros; rename_i he₀ κ Γ' hK _ _
          exact .refl (by rw [he₀])
      case transRule =>
          intros; rename_i hs₀ _ ih₀ ih₁ κ Γ' hK h₀ h₂
          have hm := (hs₀.wellFormedRec_iff hD).mp h₀
          exact .transRule (ih₀ hK h₀ hm) (ih₁ hK hm h₂)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          have hsp := ihp (κ := κ) hK h₁.2.1 h₀.2.1
          rw [Finset.image_empty] at hsp
          exact .mutBorrow rfl rfl ((hK.openK κ).lftLe hge) hsp
            ((ihc hK h₀.2.2 h₁.2.2).change_alpha (hK.filterLe_openK κ))
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ihs κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .shrBorrow rfl rfl ((hK.openK κ).lftLe hge) (ihs hK h₀ h₁)
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .mutLoan rfl rfl ((hK.openK κ).lftLe hle) (ih hK h₀ h₁)
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          have hin := ih (κ := κ) hK h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl ((hK.openK κ).lftLe hle) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
            ((hK.openK κ).lftLe hle) (ih hK h₀ h₁)
      case box =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .box rfl rfl (ih hK h₀ h₁)
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi hK (h₀ _ (List.getElem_mem hi)) (h₁ _ (List.getElem_mem (hlen ▸ hi)))
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          exact .bot rfl rfl (ihf hK h₀) (Compat.openK' hD hcp h₁)
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .mutLoanDeadLeft rfl rfl ((hK.openK κ).lftDead hdead) (ih hK h₀ h₁)
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .shrLoanDeadLeft rfl rfl ((hK.openK κ).lftDead hdead) (ih hK h₀ h₁)
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          exact .mutLoanRight rfl rfl (ihsub (hK.kill_openK κ _) h₀ h₁) (ihf hK h₀)
      case mutLoanSame =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          exact .mutLoanSame rfl rfl (ih hK h₀ h₁)
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          have hin := ih (κ := κ) hK h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
      case adt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨_, h₀⟩ := h₀
          obtain ⟨_, h₁⟩ := h₁
          simp_openK
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact ((hK.openK κ).lftComp (hcomp i hi))
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj hK (h₀ _ (List.getElem_mem hj)) (h₁ _ (List.getElem_mem (hlenτ ▸ hj)))
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨hτ₀, -, hυ₀⟩ := h₀
          obtain ⟨-, -, hυ₁⟩ := h₁
          simp_openK
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk hK (hυ₀ _ (List.getElem_mem hk)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
      case consAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          have harity : ∀ τ ∈ τf, τ.WellFormedRec D Δ := by
            rw [← hτf]
            intro τ hτ
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
            exact TypeDecl.fieldTypes_wellFormedRec hD hd h₁ k hk
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨hτ₀, -, hυ₀⟩ := h₀
          simp_openK
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · rw [← TypeDecl.openK_fieldTypes hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf, List.getElem_map]
            exact ih k hk hK (hυ₀ _ (List.getElem_mem hk)) (harity _ (List.getElem_mem _))
      case adtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          have harity : ∀ τ ∈ τf, τ.WellFormedRec D Δ := by
            rw [← hτf]
            intro τ hτ
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
            exact TypeDecl.fieldTypes_wellFormedRec hD hd h₀ k hk
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, hτ₀⟩ := h₀
          obtain ⟨-, -, hυ₁⟩ := h₁
          simp_openK
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · rw [← TypeDecl.openK_fieldTypes hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf, List.getElem_map]
            exact ih k hk hK (harity _ (List.getElem_mem _)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
      case covariant =>
          intros; rename_i _ ih κ Γ' hK h₀ h₁
          have hs := ih (κ := κ) hK h₀ h₁
          rw [Finset.image_empty] at hs
          exact .covariant hs
      case contravariant =>
          intros; rename_i _ ih κ Γ' hK h₀ h₁
          have hs := ih (κ := κ) hK h₁ h₀
          rw [Finset.image_empty] at hs
          exact .contravariant hs
      case invariant =>
          intros; rename_i _ _ ih₀ ih₁ κ Γ' hK h₀ h₁
          have hs₀ := ih₀ (κ := κ) hK h₀ h₁
          have hs₁ := ih₁ (κ := κ) hK h₁ h₀
          rw [Finset.image_empty] at hs₀ hs₁
          exact .invariant hs₀ hs₁
      case fVar =>
          intros; rename_i hv htv κ Γ' hK h₀
          subst hv
          simp_openK
          exact .var rfl htv
      case fBox =>
          intros; rename_i hv _ ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .box rfl (ih hK h₀)
      case fTuple =>
          intros; rename_i hv _ ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi hK (h₀ _ (List.getElem_mem hi))
      case fLit =>
          intros; rename_i hv κ Γ' hK h₀
          subst hv
          simp_openK
          exact .lit rfl
      case fMutBorrow =>
          intros; rename_i hv _ _ ihsub ihf κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨-, hp₀, hc₀⟩ := h₀
          simp_openK
          have hsub := ihsub (κ := κ) (hK.kill_openK κ _) hc₀ hp₀
          have hfc := ihf (κ := κ) hK hc₀
          rw [Finset.image_empty] at hsub hfc
          exact .mutBorrow rfl hsub hfc
      case fShrBorrow =>
          intros; rename_i hv κ Γ' hK h₀
          subst hv
          simp_openK
          exact .shrBorrow rfl
      case fMutLoan =>
          intros; rename_i hv _ hcond ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .mutLoan rfl (ih hK h₀) (hcond.imp id (fun hd => ((hK.openK κ).lftDead hd)))
      case fShrLoan =>
          intros; rename_i hv _ hcond ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .shrLoan rfl (ih hK h₀) (hcond.imp id (fun hc => hc.imp
            (fun hd => ((hK.openK κ).lftDead hd))
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, ((hK.openK κ).lftLe hle)⟩)))
      case fAdt =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨_, h₀⟩ := h₀
          simp_openK
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_
            (fun j hj hcj => ?_)
          · exact (hK.openK κ).adtLftForgettable rfl hlftE
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            have hfj := ih j hj hcj (κ := κ) hK (h₀ _ (List.getElem_mem hj))
            rw [Finset.image_empty] at hfj
            exact hfj
      case fCons =>
          intros; rename_i hv hd hlenτ hn hlenυ _ ih κ Γ' hK h₀
          subst hv
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨-, -, h₀⟩ := h₀
          simp_openK
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk hK (h₀ _ (List.getElem_mem hk))
      case fStruct =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih κ Γ' hK h₀
          subst hv; subst hτf
          have harity := TypeDecl.fieldTypes_wellFormedRec (n := 0) hD hd h₀
          simp_openK
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.openK_fieldTypes hD hd _ _ _ _ _).symm
            (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk hK (harity k hk)
      case fBot =>
          intros; rename_i hv κ Γ' hK h₀
          subst hv
          simp_openK
          exact .bot rfl
      case fnPtr =>
          intro Γ Α w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨hτs₀, hτ₀⟩ := h₀
          obtain ⟨hτs₁, hτ₁⟩ := h₁
          simp only [Value.openK_fnPtr]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
            (L ∪ Γ.live ∪ βs.toFinset) ?_ ?_ ?_
          · intro γs hn hnd hγL
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map] at hle
            rw [← LftVarConstraint.openK_openBody hγβ, ← LftVarConstraint.openK_openBody hγβ]
            intro c hc
            simp only [LftVarConstraint.openK, List.mem_map] at hc
            obtain ⟨c₀, hc₀, rfl⟩ := hc
            exact hle.lftLe ((hE.openK (κ + 1)).lftLe
              (hC γs hn hnd (fun γ h => (hγL γ h).1.1) c₀ hc₀))
          · intro γs hn hnd hγL k hk
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hk'' : k < τs'.length := hlen ▸ hk'
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map,
              LftVarConstraint.openK_openBody hγβ] at hle
            simp only [List.getElem_map]
            rw [← Value.openK_openBody hγβ, ← Value.openK_openBody hγβ]
            have hs := ihargs γs hn hnd (fun γ h => (hγL γ h).1.1) k hk' (κ := κ + 1) hE
              ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hτs₁ _ (List.getElem_mem hk'')))
              ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hτs₀ _ (List.getElem_mem hk')))
            rw [Finset.image_empty] at hs
            exact Subtype.mono hle hs
          · intro γs hn hnd hγL
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map,
              LftVarConstraint.openK_openBody hγβ] at hle
            rw [← Value.openK_openBody hγβ, ← Value.openK_openBody hγβ]
            have hs := ihret γs hn hnd (fun γ h => (hγL γ h).1.1) (κ := κ + 1) hE
              ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hτ₀)
              ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hτ₁)
            rw [Finset.image_empty] at hs
            exact Subtype.mono hle hs
      case fFnPtr =>
          intros; rename_i hv κ Γ' hK h₀
          subst hv
          simp_openK
          exact .fnPtr rfl
      case sLiteralValue =>
          intros; rename_i he₀ he₁ κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse, Literal.Val.toType]
          exact .literalValue rfl rfl
      case sSymbolicElim =>
          intros; subst_vars
          simp_openK
          exact .symbolicElim rfl rfl
      case sSymbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp_openK
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.openK_lit, Value.openK_var, Value.openK_symbolic, Value.openK_tuple,
              Value.openK_mutBorrow, Value.openK_shrBorrow, Value.openK_mutLoan, Value.openK_shrLoan,
              Value.openK_resBorrow, Value.openK_resLoan, Value.openK_box, Value.openK_bot, Value.openK_adt,
              Value.openK_cons, Value.openK_fnPtr, Value.openK_ifThenElse] using
              ih (κ := κ) hK (by simp only [Value.WellFormedRec]) (by simp only [Value.WellFormedRec]))
      case sIfThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .ifThenElse rfl rfl (ih₀ hK h₀.2.1 h₁.2.1) (ih₁ hK h₀.2.2 h₁.2.2)
      case sResLoan =>
          intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, -, hp₀, hc₀, hf₀⟩ := h₀
          obtain ⟨-, -, -, hc₁, hf₁⟩ := h₁
          simp_openK
          exact .resLoan rfl rfl ((hK.openK κ).lftLe hα) ((hK.openK κ).lftLe hβ) (Compat.openK' hD hp hp₀)
            (ihc hK hc₀ hc₁) (ihf hK hf₀ hf₁)
      case sResBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, hp₀, hf₀⟩ := h₀
          obtain ⟨-, hp₁, hf₁⟩ := h₁
          simp_openK
          exact .resBorrow rfl rfl ((hK.openK κ).lftLe hα) ((hK.openK κ).lftLe hβ) (ihp hK hp₀ hp₁) (ihf hK hf₁ hf₀)
      case sResLoanActivate =>
          intros; rename_i he₀ he₁ hd hpc hcf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨-, -, hp₀, hc₀, -⟩ := h₀
          simp_openK
          exact .resLoanActivate rfl rfl ((hK.openK κ).lftDead hd)
            (Compat.openK' hD hpc hp₀) (Compat.openK' hD hcf hc₀)
      case sResBorrowActivate =>
          intros; rename_i he₀ he₁ hd κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp_openK
          exact .resBorrowActivate rfl rfl ((hK.openK κ).lftDead hd)
      case sResLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf κ Γ' hK h₀ h₁
          subst he₀; subst he₁
          simp only [Value.WellFormedRec] at h₁
          obtain ⟨-, -, hp₁, hc₁, -⟩ := h₁
          simp_openK
          exact .resLoanDeadRight rfl rfl ((hK.openK κ).lftDead hd)
            (Compat.openK' hD hpc hp₁) (Compat.openK' hD hcf hc₁)
      case sResBorrowRight =>
          intros; rename_i he₀ he₁ κ Γ' hK _ _
          subst he₀; subst he₁
          simp_openK
          exact .resBorrowRight rfl rfl
      case sRefl =>
          intros; rename_i heq κ Γ' hK _ _
          exact .refl (by rw [heq])
      case sTransRule =>
          intros; rename_i hs₀ _ ih₀ ih₁ κ Γ' hK h₀ h₂
          have hm := (hs₀.wellFormedRec_iff hD).mp h₀
          exact .transRule (ih₀ hK h₀ hm) (ih₁ hK hm h₂)
      case sMutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .mutBorrow rfl rfl ((hK.openK κ).lftLe hge) (ihp hK h₁.2.1 h₀.2.1) (ih hK h₀.2.2 h₁.2.2)
      case sShrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .shrBorrow rfl rfl ((hK.openK κ).lftLe hge) (ih hK h₀ h₁)
      case sMutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .mutLoan rfl rfl ((hK.openK κ).lftLe hle) (ih hK h₀ h₁)
      case sShrLoan =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .shrLoan rfl rfl (ih hK h₀ h₁)
      case sBox =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          exact .box rfl rfl (ih hK h₀ h₁)
      case sTuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          simp_openK
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi hK (h₀ _ (List.getElem_mem hi)) (h₁ _ (List.getElem_mem (hlen ▸ hi)))
      case sBot =>
          intros; rename_i hv₀ hv₁ hcp κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp_openK
          exact .bot rfl rfl (Compat.openK' hD hcp h₀)
      case sMutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .mutLoanDeadLeft rfl rfl ((hK.openK κ).lftDead hdead) (ih hK h₀ h₁)
      case sShrLoanLeft =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀
          simp_openK
          exact .shrLoanLeft rfl rfl (ih hK h₀ h₁)
      case sMutLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          exact .mutLoanRight rfl rfl (ih (hK.kill_openK κ _) h₀ h₁)
      case sShrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₁
          simp_openK
          exact .shrLoanRight rfl rfl (ih hK h₀ h₁)
      case sAdt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨_, h₀⟩ := h₀
          obtain ⟨_, h₁⟩ := h₁
          simp_openK
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact ((hK.openK κ).lftComp (hcomp i hi))
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj hK (h₀ _ (List.getElem_mem hj)) (h₁ _ (List.getElem_mem (hlenτ ▸ hj)))
      case sCons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨hτ₀, -, hυ₀⟩ := h₀
          obtain ⟨-, -, hυ₁⟩ := h₁
          simp_openK
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk hK (hυ₀ _ (List.getElem_mem hk)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
      case sConsAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          have harity : ∀ τ ∈ τf, τ.WellFormedRec D Δ := by
            rw [← hτf]
            intro τ hτ
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
            exact TypeDecl.fieldTypes_wellFormedRec hD hd h₁ k hk
          simp only [Value.WellFormedRec] at h₀
          obtain ⟨hτ₀, -, hυ₀⟩ := h₀
          simp_openK
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · rw [← TypeDecl.openK_fieldTypes hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf, List.getElem_map]
            exact ih k hk hK (hυ₀ _ (List.getElem_mem hk)) (harity _ (List.getElem_mem _))
      case sAdtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          have harity : ∀ τ ∈ τf, τ.WellFormedRec D Δ := by
            rw [← hτf]
            intro τ hτ
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
            exact TypeDecl.fieldTypes_wellFormedRec hD hd h₀ k hk
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨-, hτ₀⟩ := h₀
          obtain ⟨-, -, hυ₁⟩ := h₁
          simp_openK
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.openK' hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
          · rw [← TypeDecl.openK_fieldTypes hD hd, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.openK_fieldTypes hD hd, hτf, List.getElem_map]
            exact ih k hk hK (harity _ (List.getElem_mem _)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
      case sCovariant =>
          intros; rename_i _ ih κ Γ' hK h₀ h₁
          exact .covariant (ih hK h₀ h₁)
      case sContravariant =>
          intros; rename_i _ ih κ Γ' hK h₀ h₁
          exact .contravariant (ih hK h₁ h₀)
      case sInvariant =>
          intros; rename_i _ _ ih₀ ih₁ κ Γ' hK h₀ h₁
          exact .invariant (ih₀ hK h₀ h₁) (ih₁ hK h₁ h₀)
      case sFnPtr =>
          intro Γ w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret κ Γ' hK h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.WellFormedRec] at h₀ h₁
          obtain ⟨hτs₀, hτ₀⟩ := h₀
          obtain ⟨hτs₁, hτ₁⟩ := h₁
          simp only [Value.openK_fnPtr]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
            (L ∪ Γ.live ∪ βs.toFinset) ?_ ?_ ?_
          · intro γs hn hnd hγL
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map] at hle
            rw [← LftVarConstraint.openK_openBody hγβ, ← LftVarConstraint.openK_openBody hγβ]
            intro c hc
            simp only [LftVarConstraint.openK, List.mem_map] at hc
            obtain ⟨c₀, hc₀, rfl⟩ := hc
            exact hle.lftLe ((hE.openK (κ + 1)).lftLe
              (hC γs hn hnd (fun γ h => (hγL γ h).1.1) c₀ hc₀))
          · intro γs hn hnd hγL k hk
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hk'' : k < τs'.length := hlen ▸ hk'
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map,
              LftVarConstraint.openK_openBody hγβ] at hle
            simp only [List.getElem_map]
            rw [← Value.openK_openBody hγβ, ← Value.openK_openBody hγβ]
            exact SharedSubtype.mono hle
              (ihargs γs hn hnd (fun γ h => (hγL γ h).1.1) k hk' (κ := κ + 1) hE
                ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hτs₁ _ (List.getElem_mem hk'')))
                ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr (hτs₀ _ (List.getElem_mem hk'))))
          · intro γs hn hnd hγL
            simp only [Finset.mem_union, not_or, List.mem_toFinset] at hγL
            have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ h => (hγL γ h).2
            have hE := hK.extend (fun γ h => (hγL γ h).1.2)
              (LftVarConstraint.openBody (γs.map some) C')
            have hle := Ctx.Le.extend_openLft Γ' γs (κ + 1) (βs.map some)
              ((LftVarConstraint.openBody (γs.map some) C').map (fun c =>
                ⟨LftVar.mapFree (Lifetime.killFree βs) c.shorter,
                  LftVar.mapFree (Lifetime.killFree βs) c.longer⟩))
            rw [← LftVarConstraint.openK_eq_openLft_map,
              LftVarConstraint.openK_openBody hγβ] at hle
            rw [← Value.openK_openBody hγβ, ← Value.openK_openBody hγβ]
            exact SharedSubtype.mono hle
              (ihret γs hn hnd (fun γ h => (hγL γ h).1.1) (κ := κ + 1) hE
                ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hτ₀)
                ((Value.WellFormedRec.openLft_iff hD _ _ 0).mpr hτ₁))))

/-- **Opening the dangling bound lifetimes preserves subtyping.** The free
    lifetimes `β⃗` are first removed (mapped to `∅`), then the dangling bound
    lifetimes `⟨κ, i⟩` are mapped to `β_i`, along any morphism of the
    contexts. -/
theorem subtypeBlock_openK {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (βs : List Lifetime) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        SharedSubtype D Δ Γ' (v₀.openK βs κ) (v₁.openK βs κ)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        Subtype D Δ Γ' (Α.image (LftVar.openK κ βs)) (v₀.openK βs κ) (v₁.openK βs κ)) Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
          v.WellFormedRec D Δ →
          Forgettable D Δ Γ' (Α.image (LftVar.openK κ βs)) inside (v.openK βs κ)) Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        SharedSubtype D Δ Γ' (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SharedSubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        Subtype D Δ Γ' (Α.image (LftVar.openK κ βs)) (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α inside v _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v.WellFormedRec D Δ →
        Forgettable D Δ Γ' (Α.image (LftVar.openK κ βs)) inside (v.openK βs κ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        SharedSubtype D Δ Γ' (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SharedSubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        Subtype D Δ Γ' (Α.image (LftVar.openK κ βs)) (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α inside v _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v.WellFormedRec D Δ →
        Forgettable D Δ Γ' (Α.image (LftVar.openK κ βs)) inside (v.openK βs κ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        SharedSubtype D Δ Γ' (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SharedSubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α v₀ v₁ _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
        Subtype D Δ Γ' (Α.image (LftVar.openK κ βs)) (v₀.openK βs κ) (v₁.openK βs κ))
      (fun Γ p τ τ' _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        τ.WellFormedRec D Δ → τ'.WellFormedRec D Δ →
        SubtypeV D Δ Γ' p (τ.openK βs κ) (τ'.openK βs κ))
      (fun Γ Α inside v _ => ∀ {κ : Nat} {Γ' : LftCtx}, KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ Γ' →
        v.WellFormedRec D Δ →
        Forgettable D Δ Γ' (Α.image (LftVar.openK κ βs)) inside (v.openK βs κ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  openKCases

/-! ### Opening a binder at lifetimes fresh for the context -/

/-- `Ξ ∪ {β⃗, ∅}` only makes `β⃗` live. -/
theorem LftCtx.extend_nil_live (Ξ : LftCtx) (βs : List Lifetime) :
    ∀ a, a ∈ (Ξ.extend βs []).live ↔ a ∈ Ξ.live ∨ a ∈ βs := by
  intro a
  rw [LftCtx.extend_eq_killSet]
  simp [LftCtx.killSet, LftCtx.extendKilled, LftCtx.mem_extendPre_live]

/-- Opening at lifetimes fresh for `Ξ`, made live, sends the orderings and the
    dead lifetimes of `Ξ` into `Ξ ∪ {β⃗, ∅}` along the free part of `openK`. -/
theorem KMorph.extend_nil {Ξ : LftCtx} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Ξ.live) :
    KMorph (LftVar.mapFree (Lifetime.killFree βs)) Ξ (Ξ.extend βs []) := by
  have hlive := LftCtx.extend_nil_live Ξ βs
  have hcons : ∀ c ∈ Ξ.constraints, c ∈ (Ξ.extend βs []).constraints := by
    intro c hc
    rw [LftCtx.extend_eq_killSet]
    simp [LftCtx.killSet, LftCtx.extendKilled, LftCtx.extendPre, hc]
  have hdead : ∀ {a}, LftDead Ξ a →
      LftDead (Ξ.extend βs []) (LftVar.mapFree (Lifetime.killFree βs) a) := by
    intro a hd
    cases hd with
    | empty => exact .empty
    | @mem x hx =>
        rcases LftVar.mapFree_killFree_free βs x with h | h
        · rw [h]
          exact .empty
        · rw [h]
          refine .mem (fun hl => ?_)
          rcases (hlive x).mp hl with h' | h'
          · exact hx h'
          · simp [LftVar.mapFree, Lifetime.killFree, h', LftVar.ofOpt] at h
  refine ⟨fun hle => ?_, hdead⟩
  induction hle with
  | refl heq => exact .refl (by rw [heq])
  | @assum x y hc =>
      have hx : x ∉ βs := fun h => hβ x h (Ξ.liveValid _ hc).1
      have hy : y ∉ βs := fun h => hβ y h (Ξ.liveValid _ hc).2
      simp only [LftVar.mapFree, Lifetime.killFree, if_neg hx, if_neg hy, LftVar.ofOpt]
      exact .assum (hcons _ hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- `Ξ ∪ {β⃗, ∅}` is weaker than any extension of `Ξ` at `β⃗`. -/
theorem Ctx.Le.extend_nil (Ξ : LftCtx) (βs : List Lifetime) (C : List LftVarConstraint) :
    Ctx.Le (Ξ.extend βs []) (Ξ.extend βs C) := by
  have hlive : (Ξ.extendPre βs []).live = (Ξ.extendPre βs C).live := by
    ext x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live]
  have hc : (Ξ.extendPre βs []).constraints ⊆ (Ξ.extendPre βs C).constraints := by
    intro c hc
    rcases c with ⟨u, v⟩
    rcases LftCtx.mem_extendPre_constraints hc with h | ⟨⟨c₀, hc₀, -, -⟩, -, -⟩
    · exact Finset.mem_union_left _ h
    · simp at hc₀
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  refine Ctx.Le.killSet_of_sub hlive hc (fun x hx => ?_)
  obtain ⟨-, c, hcC, -⟩ := LftCtx.mem_extendKilled.mp hx
  simp at hcC

/-- The free part of `openK` fixes a lifetime none of whose free lifetimes is in
    `β⃗`. -/
theorem LftVar.mapFree_killFree_of_fresh {βs : List Lifetime} {α : Option LftVar}
    (h : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes α) :
    LftVar.mapFree (Lifetime.killFree βs) α = α := by
  rcases α with _ | ⟨x⟩ | b
  · rfl
  · have hx : x ∉ βs := fun hm => h x hm (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp [LftVar.mapFree, Lifetime.killFree, hx, LftVar.ofOpt]
  · rfl

/-- The free part of `openK` fixes a type in which no lifetime of `β⃗` occurs,
    layout annotations included. -/
theorem Value.mapOptLifetimes_killFree_of_fresh {βs : List Lifetime} (τ : Value) :
    (∀ β ∈ βs, β ∉ τ.allLifetimes) → τ.mapOptLifetimes (Lifetime.killFree βs) = τ := by
  have hlist : ∀ (τs : List Value),
      (∀ τ ∈ τs, (∀ β ∈ βs, β ∉ τ.allLifetimes) →
        τ.mapOptLifetimes (Lifetime.killFree βs) = τ) →
      (∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) →
      τs.map (Value.mapOptLifetimes (Lifetime.killFree βs)) = τs := by
    intro τs ih h
    refine (List.map_congr_left (fun τ hτ => ?_)).trans (List.map_id τs)
    exact ih τ hτ (fun β hβ hm => h β hβ (Values.mem_foldl_allLifetimes hτ hm))
  induction τ using Value.induct with
  | lit l => intro _; simp only [Value.mapOptLifetimes]
  | var a => intro _; simp only [Value.mapOptLifetimes]
  | symbolic s l => intro _; simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, hlist τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1.1),
        ihp (fun β hβ => (h β hβ).1.2), ihc (fun β hβ => (h β hβ).2)]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun β hβ => (h β hβ).1), ih (fun β hβ => (h β hβ).2)]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.1.1.1),
        ihp (fun b hb => (h b hb).1.1.1.2), ihc (fun b hb => (h b hb).1.1.2),
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.2),
        ihf (fun b hb => (h b hb).2)]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.1.1),
        ihp (fun b hb => (h b hb).1.1.2),
        LftVar.mapFree_killFree_of_fresh (fun b hb => (h b hb).1.2),
        ihf (fun b hb => (h b hb).2)]
  | box τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      have hαs : αs.map (LftVar.mapFree (Lifetime.killFree βs)) = αs := by
        refine (List.map_congr_left (fun α hα => ?_)).trans (List.map_id αs)
        refine LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1 ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hm⟩
      simp only [Value.mapOptLifetimes, hαs, hlist τs ih (fun β hβ => (h β hβ).2)]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes, hlist τs ihτ (fun β hβ => (h β hβ).1),
        hlist υs ihυ (fun β hβ => (h β hβ).2)]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      have hC : LftVarConstraint.mapFree (Lifetime.killFree βs) C = C := by
        refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id C)
        rw [LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1.1
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)),
          LftVar.mapFree_killFree_of_fresh (fun β hβ hm => (h β hβ).1.1
            (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩))]
        rfl
      simp only [Value.mapOptLifetimes, hC, hlist τs ihs (fun β hβ => (h β hβ).1.2),
        ih (fun β hβ => (h β hβ).2)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.mapOptLifetimes, ih₀ (fun β hβ => (h β hβ).1),
        ih₁ (fun β hβ => (h β hβ).2)]

/-- Opening a binder at lifetimes fresh for `Γ`, with any constraints, sends the
    orderings and the dead lifetimes of `Γ` into the extended context along the
    free part of `openK`. -/
theorem KMorph.extend_fresh {Γ : LftCtx} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint) :
    KMorph (LftVar.mapFree (Lifetime.killFree βs)) Γ (Γ.extend βs C) :=
  (KMorph.extend_nil hβ).mono (Ctx.Le.extend_nil Γ βs C)

/-- A shared-subtyping derivation between well-formed types that do not mention
    the fresh lifetimes `β⃗`, and that opening the binder `0` leaves alone,
    survives opening a binder at `β⃗`. -/
theorem SharedSubtype.extend_fresh {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint)
    {a b : Value} (h : SharedSubtype D Δ Γ a b)
    (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hoa : a.openLft 0 (βs.map some) = a) (hob : b.openLft 0 (βs.map some) = b)
    (hfa : ∀ β ∈ βs, β ∉ a.allLifetimes) (hfb : ∀ β ∈ βs, β ∉ b.allLifetimes) :
    SharedSubtype D Δ (Γ.extend βs C) a b := by
  have h' := (subtypeBlock_openK hD βs).1 h (κ := 0) (KMorph.extend_fresh hβ C) hwa hwb
  rwa [Value.openK, Value.openK, Value.mapOptLifetimes_killFree_of_fresh a hfa,
    Value.mapOptLifetimes_killFree_of_fresh b hfb, hoa, hob] at h'

/-- `SharedSubtype.extend_fresh`, for subtyping at the empty index. -/
theorem Subtype.extend_fresh {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ.live) (C : List LftVarConstraint)
    {a b : Value} (h : Subtype D Δ Γ ∅ a b)
    (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hoa : a.openLft 0 (βs.map some) = a) (hob : b.openLft 0 (βs.map some) = b)
    (hfa : ∀ β ∈ βs, β ∉ a.allLifetimes) (hfb : ∀ β ∈ βs, β ∉ b.allLifetimes) :
    Subtype D Δ (Γ.extend βs C) ∅ a b := by
  have h' := (subtypeBlock_openK hD βs).2.1 h (κ := 0) (KMorph.extend_fresh hβ C) hwa hwb
  rwa [Finset.image_empty, Value.openK, Value.openK,
    Value.mapOptLifetimes_killFree_of_fresh a hfa,
    Value.mapOptLifetimes_killFree_of_fresh b hfb, hoa, hob] at h'

end BorrowCheck.BC

end
