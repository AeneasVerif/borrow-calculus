module

public import BorrowCheck.BL.Spec.HerLaws
public import BorrowCheck.BL.Spec.HerBuild
public import BorrowCheck.BL.Spec.HerInvert
public import BorrowCheck.BL.Spec.SuppFin
public import BorrowCheck.BL.Spec.Cut

@[expose] public section

/-! Existential-atom reachability (`ExIn`, `ExInK`), settlement preservation when no live atom of
    the bound dies (`Share.leHf_settlesOn_of_max_absent`), and borrow-free path replacement /
    packing (`SharePath`, `Share.ReplaceAt`, `Share.packAtPath`) for `Reorg.forgetMutBorrow`. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w}

/-! ### Existential atom occurrence predicates -/

/-- `ExIn P σ`: an owned `.ex as _` node reachable through tuples, variants, pointers, pins, `.ex`,
    and non-loan continuations (never entering `.edit` contents/promises) packs an atom satisfying `P`.
    Matches the positions where `rawI` directly owns `ExAtom`. -/
inductive ExIn (P : A → Prop) : Share A K B → Prop
  | here {as : List A} {σ : Share A K B} : (∃ a ∈ as, P a) → ExIn P (.ex as σ)
  | ex {as : List A} {σ : Share A K B} : ExIn P σ → ExIn P (.ex as σ)
  | tuple {σs : List (Share A K B)} {σ : Share A K B} : σ ∈ σs → ExIn P σ → ExIn P (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {p : Nat × List (Share A K B)} {σ : Share A K B} :
      p ∈ alts → σ ∈ p.2 → ExIn P σ → ExIn P (.variant b alts)
  | ptr {b : B} {σ : Share A K B} : ExIn P σ → ExIn P (.ptr b σ)
  | pin {x : Nat} {σ : Share A K B} : ExIn P σ → ExIn P (.pin x σ)
  | cont {π : Access A K B} {a : A} {σ : Share A K B} : π ≠ .none → ExIn P σ → ExIn P (.life π a σ)

/-- `ExInK P σ`: an `.ex as _` node reachable along any `DueK` path (including inside `.edit` contents)
    packs an atom satisfying `P`. -/
inductive ExInK (P : A → Prop) : Share A K B → Prop
  | here {as : List A} {σ : Share A K B} : (∃ a ∈ as, P a) → ExInK P (.ex as σ)
  | ex {as : List A} {σ : Share A K B} : ExInK P σ → ExInK P (.ex as σ)
  | tuple {σs : List (Share A K B)} {σ : Share A K B} : σ ∈ σs → ExInK P σ → ExInK P (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {p : Nat × List (Share A K B)} {σ : Share A K B} :
      p ∈ alts → σ ∈ p.2 → ExInK P σ → ExInK P (.variant b alts)
  | ptr {b : B} {σ : Share A K B} : ExInK P σ → ExInK P (.ptr b σ)
  | pin {x : Nat} {σ : Share A K B} : ExInK P σ → ExInK P (.pin x σ)
  | cont {π : Access A K B} {a : A} {σ : Share A K B} : π ≠ .none → ExInK P σ → ExInK P (.life π a σ)
  | content {C P' : Share A K B} {a : A} {σ : Share A K B} : ExInK P C → ExInK P (.life (.edit C P') a σ)

abbrev ExInAtom (σ : Share A K B) (a : A) : Prop := ExIn (· = a) σ

theorem ExIn.mono {P Q : A → Prop} (hPQ : ∀ a, P a → Q a) {σ : Share A K B} (h : ExIn P σ) : ExIn Q σ := by
  induction h with
  | here hex => obtain ⟨a, ha, hp⟩ := hex; exact .here ⟨a, ha, hPQ a hp⟩
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hp hm _ ih => exact .variant hp hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih

theorem ExIn.toExInK {P : A → Prop} {σ : Share A K B} (h : ExIn P σ) : ExInK P σ := by
  induction h with
  | here hex => exact .here hex
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hp hm _ ih => exact .variant hp hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih

theorem ExInK.mono {P Q : A → Prop} (hPQ : ∀ a, P a → Q a) {σ : Share A K B} (h : ExInK P σ) : ExInK Q σ := by
  induction h with
  | here hex => obtain ⟨a, ha, hp⟩ := hex; exact .here ⟨a, ha, hPQ a hp⟩
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hp hm _ ih => exact .variant hp hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | content _ ih => exact .content ih

/-! ### Settlement preservation when no live atom of the bound dies -/

section SettleOnAbsent
variable [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

omit [Worlds W A] [LeafLe W K] in
/-- A `DueK` due of a share whose `DueK`-reachable `.ex` nodes have no dead atoms lifts to a `DueP`
    due along an `ExAlive` path. -/
theorem Share.DueK.posn_exAlive {d : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (ho : σ.DueK d o) (hnex : ¬ ExInK (fun a => d a = true) σ) :
    ∃ π k, σ.DueP d (π, k, o) ∧ PStep.ExAlive π := by
  induction ho with
  | tuple hm _ ih =>
    obtain ⟨π, k, hp, ha⟩ := ih fun h => hnex (.tuple hm h)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨.tup i :: π, k, .tuple hi hp, ha⟩
  | variant ha hm _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.variant ha hm h)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨.alt _ j :: π, k, .variant ha hj hp, hal⟩
  | ptr _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.ptr h)
    exact ⟨.ptr :: π, k, .ptr hp, hal⟩
  | pin _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.pin h)
    exact ⟨π, k, .pin hp, hal⟩
  | cont hπ _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.cont hπ h)
    exact ⟨π, k, .cont hp, hal⟩
  | here hd => exact ⟨[], .here, .here hd, trivial⟩
  | hereTop hd hn => exact ⟨[], .top, .hereTop hd hn, trivial⟩
  | content _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.content h)
    exact ⟨.content :: π, k, .content hp, hal⟩
  | @ex as σ' _ _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih fun h => hnex (.ex h)
    have hall : as.all (fun a => !d a) = true := by
      refine List.all_eq_true.2 fun a ha => ?_
      cases hda : d a
      · rfl
      · exact absurd (.here ⟨a, ha, hda⟩) hnex
    exact ⟨.ex (as.all fun a => !d a) :: π, k, .ex hp, ⟨hall, hal⟩⟩

/-- If `σ.SettlesLiveH v`, every `N`-atom is dead in `v`, and no `DueK`-reachable `.ex` node in `σ`
    packs an atom dead in `v`, then `σ.SettlesOnKH v N`. -/
theorem Share.settlesOnKH_of_settlesLiveH {v : W} {N : A → Bool} {σ : Share A K B}
    (hN : ∀ a, N a = true → dead v a = true)
    (hnex : ¬ ExInK (fun a => dead v a = true) σ)
    (hs : σ.SettlesLiveH v) : σ.SettlesOnKH v N := by
  intro o ho
  obtain ⟨π, k, hp, hal⟩ := (ho.mono hN).posn_exAlive hnex
  exact hs π k o.1 o.2 hp hal

/-- If `σ` has no `N`-atoms at all, `σ.SettlesOnKH v N` holds vacuously. -/
theorem Share.settlesOnKH_of_atomsL {v : W} {N : A → Bool} {σ : Share A K B}
    (habs : ∀ a ∈ σ.atomsL, N a = false) : σ.SettlesOnKH v N := by
  intro o ho
  obtain ⟨a, ha, hNa⟩ := Share.DueK.atom ho
  rw [habs a ha] at hNa
  cases hNa

omit [LeafLe W K] in
/-- If no live atom of `τ` dies between `w` and `v` (`w ≤ v`), then every `ExAlive` due of `τ`
    at `v` was already an `ExAlive` due of `τ` at `w`. -/
theorem Share.dueP_back_of_no_new_die {w v : W} (hwv : w ≤ v) {τ : Share A K B}
    {x : List PStep × DKind × (Share A K B × Share A K B)}
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hd : τ.DueP (dead v) x) (hal : PStep.ExAlive x.1) :
    τ.DueP (dead w) x := by
  induction hd with
  | tuple hi _ ih =>
    have hmem := List.mem_of_getElem? hi
    exact .tuple hi (ih (fun a ha => hno a (by simpa [Share.atomsL] using ⟨_, hmem, ha⟩)) hal)
  | variant ha hj _ ih =>
    have hmem := List.mem_of_getElem? hj
    exact .variant ha hj (ih (fun a ha' => hno a (by simpa [Share.atomsL] using ⟨_, _, ha, _, hmem, ha'⟩)) hal)
  | ptr _ ih =>
    exact .ptr (ih (fun a ha => hno a (by simpa [Share.atomsL] using ha)) hal)
  | pin _ ih =>
    exact .pin (ih (fun a ha => hno a (by simpa [Share.atomsL] using ha)) hal)
  | cont _ ih =>
    exact .cont (ih (fun a ha => hno a (by simp [Share.atomsL, ha])) hal)
  | @here C P a σ hda =>
    have hdw : dead w a = true := by
      cases hw : dead w a
      · have := hno a (by simp [Share.atomsL]) hw; rw [hda] at this; cases this
      · rfl
    exact .here hdw
  | @hereTop C P a σ hda hn =>
    have hdw : dead w a = true := by
      cases hw : dead w a
      · have := hno a (by simp [Share.atomsL]) hw; rw [hda] at this; cases this
      · rfl
    exact .hereTop hdw hn
  | content _ ih =>
    exact .content (ih (fun a ha => hno a (by simp [Share.atomsL, Access.atomsL, ha])) hal)
  | @ex as σ' π' k' o' _ ih =>
    have hallv : as.all (fun a => !dead v a) = true := hal.1
    have hallw : as.all (fun a => !dead w a) = true := by
      refine List.all_eq_true.2 fun a ha => ?_
      have hv := List.all_eq_true.1 hallv a ha
      cases hw : dead w a
      · rfl
      · have := dead_mono hwv hw; simp [this] at hv
    have heq : as.all (fun a => !dead v a) = as.all (fun a => !dead w a) := hallv.trans hallw.symm
    rw [heq]
    exact .ex (ih (fun a ha => hno a (by simp [Share.atomsL, ha])) hal.2)
  | @nom0 b kc as ts alt j σ' π' k' o' halt h0 hj _ ih =>
    have hmem := List.mem_of_getElem? hj
    refine .nom0 halt h0 hj (ih (fun a ha => hno a ?_) hal)
    rcases Leaf.unfoldEx_inst_atoms b kc as ts halt (fun i => (h0 ▸ i).elim0) hmem ha with h | ⟨τ₀, hτ₀, h⟩ | ⟨i, _⟩
    · simp [Share.atomsL, h]
    · simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩
    · exact ((h0 ▸ i) : Fin 0).elim0
  | @nomEx b kc as ts alt γs j σ' π' k' o' halt hpos hj _ ih =>
    have hmem := List.mem_of_getElem? hj
    have hallv : (List.ofFn γs).all (fun a => !dead v a) = true := hal.1
    have hγalive : ∀ i : Fin alt.exCount, dead v (γs i) = false := fun i => by
      have hi := List.all_eq_true.1 hallv (γs i) (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa using hi
    have hallw : (List.ofFn γs).all (fun a => !dead w a) = true := by
      refine List.all_eq_true.2 fun a ha => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      cases hw : dead w (γs i)
      · rfl
      · have := dead_mono hwv hw; rw [hγalive i] at this; cases this
    have heq : (List.ofFn γs).all (fun a => !dead v a) = (List.ofFn γs).all (fun a => !dead w a) :=
      hallv.trans hallw.symm
    rw [heq]
    refine .nomEx halt hpos hj (ih (fun a ha hwa => ?_) hal.2)
    rcases Leaf.unfoldEx_inst_atoms b kc as ts halt γs hmem ha with h | ⟨τ₀, hτ₀, h⟩ | ⟨i, rfl⟩
    · exact hno a (by simp [Share.atomsL, h]) hwa
    · exact hno a (by simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩) hwa
    · exact hγalive i

/-- If no live atom of `τ` dies between `w` and `v`, then `τ.SettlesLiveH w` transfers to `v`. -/
theorem Share.settlesLiveH_of_no_new_die {w v : W} {τ : Share A K B}
    (hwv : w ≤ v)
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hs : τ.SettlesLiveH w) : τ.SettlesLiveH v :=
  fun π k C P hd hal => leHf_mono (hs π k C P (Share.dueP_back_of_no_new_die hwv hno hd hal) hal) hwv

/-- If `w ⊩ σ ≤ₕ τ`, `w ≤ v`, no live atom of `τ` dies between `w` and `v`, and `τ.SettlesLiveH w`,
    then `σ.SettlesLiveH v`. -/
theorem Share.leHf_settlesLiveH_of_no_new_die {w v : W} {σ τ : Share A K B}
    (hle : w ⊩ σ ≤ₕ τ) (hwv : w ≤ v)
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hs : τ.SettlesLiveH w) : σ.SettlesLiveH v :=
  Share.settleLive_antitoneH hle hwv (Share.settlesLiveH_of_no_new_die hwv hno hs)

/-- Main L0 lemma for `HReadyInv` preservation across `lend`/`put`/`share`:
    if `w ⊩ σ ≤ₕ τ`, `w ≤ v`, every `N`-atom is dead in `v`, no live atom of `τ` dies between `w`
    and `v`, `τ.SettlesLiveH w`, and no `DueK`-reachable `.ex` node in `σ` carries an atom dead
    in `v`, then `σ.SettlesOnKH v N`. -/
theorem Share.leHf_settlesOn_of_max_absent {w v : W} {σ τ : Share A K B} {N : A → Bool}
    (hle : w ⊩ σ ≤ₕ τ) (hwv : w ≤ v)
    (hN_dead : ∀ a, N a = true → dead v a = true)
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hs : τ.SettlesLiveH w)
    (hnex : ¬ ExInK (fun a => dead v a = true) σ) :
    σ.SettlesOnKH v N :=
  Share.settlesOnKH_of_settlesLiveH hN_dead hnex (Share.leHf_settlesLiveH_of_no_new_die hle hwv hno hs)

end SettleOnAbsent

/-! ### Borrow-free path replacement and existential packing (`Reorg.forgetMutBorrow`) -/

/-- A path descending only through owned value structure (boxes/pointers, pins, tuples, single-ctor
    variants, and `.ex` wrappers) — never through borrows or loans. -/
inductive SharePath where
  | empty
  | ptr (p : SharePath)
  | pin (p : SharePath)
  | tup (i : Nat) (p : SharePath)
  | con (f : Nat) (p : SharePath)
  | ex (p : SharePath)
  deriving DecidableEq

/-- `Share.ReplaceAt σ_sub τ_sub p σ τ`: `τ` is obtained from `σ` by replacing the sub-share
    `σ_sub` at borrow-free path `p` with `τ_sub`. -/
inductive Share.ReplaceAt (σ_sub τ_sub : Share A K B) : SharePath → Share A K B → Share A K B → Prop
  | empty : ReplaceAt σ_sub τ_sub .empty σ_sub τ_sub
  | ptr {p b σ τ} : ReplaceAt σ_sub τ_sub p σ τ →
      ReplaceAt σ_sub τ_sub (.ptr p) (.ptr b σ) (.ptr b τ)
  | pin {p x σ τ} : ReplaceAt σ_sub τ_sub p σ τ →
      ReplaceAt σ_sub τ_sub (.pin p) (.pin x σ) (.pin x τ)
  | tup {p i σs τs σ τ} :
      σs.length = τs.length → i < σs.length →
      σs[i]? = some σ → τs[i]? = some τ →
      (∀ j, j ≠ i → σs[j]? = τs[j]?) →
      ReplaceAt σ_sub τ_sub p σ τ →
      ReplaceAt σ_sub τ_sub (.tup i p) (.tuple σs) (.tuple τs)
  | con {p b n f υs υs' σ τ} :
      υs.length = υs'.length → f < υs.length →
      υs[f]? = some σ → υs'[f]? = some τ →
      (∀ j, j ≠ f → υs[j]? = υs'[j]?) →
      ReplaceAt σ_sub τ_sub p σ τ →
      ReplaceAt σ_sub τ_sub (.con f p) (.variant b [(n, υs)]) (.variant b [(n, υs')])
  | ex {p as σ τ} : ReplaceAt σ_sub τ_sub p σ τ →
      ReplaceAt σ_sub τ_sub (.ex p) (.ex as σ) (.ex as τ)

/-- Functional packing at a borrow-free path: wraps the target sub-share in `.ex as` (or leaves it
    unchanged if `as = []`). -/
def Share.packAtPath (as : List A) : SharePath → Share A K B → Share A K B
  | .empty, σ => if as.isEmpty then σ else .ex as σ
  | .ptr p, .ptr b σ => .ptr b (σ.packAtPath as p)
  | .pin p, .pin x σ => .pin x (σ.packAtPath as p)
  | .tup i p, .tuple σs =>
    if h : i < σs.length then .tuple (σs.set i ((σs[i]).packAtPath as p)) else .tuple σs
  | .con f p, .variant b [(n, υs)] =>
    if h : f < υs.length then .variant b [(n, υs.set f ((υs[f]).packAtPath as p))] else .variant b [(n, υs)]
  | .ex p, .ex bs σ => .ex bs (σ.packAtPath as p)
  | _, σ => σ

section ReplaceAtProps
variable [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
private theorem forall₂_of_replace {R : Share A K B → Share A K B → Prop}
    (hrefl : ∀ x, R x x) {i : Nat} {σs τs : List (Share A K B)} {σ τ : Share A K B}
    (hlen : σs.length = τs.length) (hσ : σs[i]? = some σ) (hτ : τs[i]? = some τ)
    (hother : ∀ j, j ≠ i → σs[j]? = τs[j]?) (hR : R σ τ) : List.Forall₂ R σs τs := by
  refine List.forall₂_iff_get.2 ⟨hlen, fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem]
  by_cases hj : j = i
  · subst hj
    have e1 : σs[j] = σ := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hσ)
    have e2 : τs[j] = τ := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hτ)
    rw [e1, e2]; exact hR
  · have e := hother j hj
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
    rw [Option.some.inj e]; exact hrefl _

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
theorem Share.ReplaceAt.pinOf_eq {p : SharePath} {σ σ_sub τ_sub τ : Share A K B}
    (h : Share.ReplaceAt σ_sub τ_sub p σ τ) (hp : p ≠ .empty) : σ.pinOf = τ.pinOf := by
  cases h with
  | empty => exact absurd rfl hp
  | ptr _ | pin _ | tup _ _ _ _ _ _ | con _ _ _ _ _ _ | ex _ => rfl

/-- Simpler `LeHf` congruence along any `SharePath` whose `.ex` nodes (if any) are absent and whose
    inner replacement preserves `pinOf` (always true when replacing `.variant` by `.ex` or `.nom`!). -/
def SharePath.noEx : SharePath → Bool
  | .empty => true
  | .ptr p | .pin p | .tup _ p | .con _ p => p.noEx
  | .ex _ => false

theorem Share.ReplaceAt.leHf {w : W} {p : SharePath} {σ σ_sub τ_sub τ : Share A K B}
    (h : Share.ReplaceAt σ_sub τ_sub p σ τ) (hno : p.noEx = true)
    (hsub_pin : τ_sub.pinOf = Option.none ∨ σ_sub.pinOf = τ_sub.pinOf)
    (hle : w ⊩ σ_sub ≤ₕ τ_sub) : w ⊩ σ ≤ₕ τ := by
  induction h with
  | empty => exact hle
  | @ptr p' b σ' τ' h' ih =>
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    cases p' with
    | empty =>
      cases h'
      exact leHf_ptr hle hsub_pin
    | _ =>
      exact leHf_ptr (ih hno') (.inr (h'.pinOf_eq (by simp)))
  | pin _ ih =>
    exact leHf_trans pin_leHf (leHf_trans (ih (by simpa [SharePath.noEx] using hno)) leHf_pin)
  | tup hlen _ hσ hτ hother _ ih =>
    exact leHf_tuple (forall₂_of_replace (leHf_refl w) hlen hσ hτ hother (ih (by simpa [SharePath.noEx] using hno)))
  | con hlen _ hσ hτ hother _ ih =>
    refine leHf_variant fun a ha => ?_
    rw [List.mem_singleton] at ha; subst ha
    exact ⟨_, List.mem_singleton_self _, rfl,
      forall₂_of_replace (leHf_refl w) hlen hσ hτ hother (ih (by simpa [SharePath.noEx] using hno))⟩
  | ex _ _ => simp [SharePath.noEx] at hno

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
/-- `Share.packAtPath as p σ` realizes `Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ` whenever
    `as ≠ []` and `p` matches a valid sub-share `σ_sub` of `σ`. -/
theorem Share.ReplaceAt.packAtPath_eq {as : List A} (hne : as ≠ []) {p : SharePath}
    {σ σ_sub τ : Share A K B} (h : Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ) :
    σ.packAtPath as p = τ := by
  induction h with
  | empty =>
    cases as with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  | ptr _ ih => simp [Share.packAtPath, ih]
  | pin _ ih => simp [Share.packAtPath, ih]
  | @tup p' i σs τs σ' τ' hlen hi hσ hτ hother _ ih =>
    simp only [Share.packAtPath, hi, ↓reduceDIte, Share.tuple.injEq]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj1 : j < σs.length := by simpa using h1
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self]
      have e1 : σs[j] = σ' := Option.some.inj ((List.getElem?_eq_getElem hj1).symm.trans hσ)
      have e2 : τs[j] = τ' := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hτ)
      rw [e1, e2]; exact ih
    · rw [List.getElem_set_ne (Ne.symm hji)]
      have e := hother j hji
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem h2] at e
      exact Option.some.inj e
  | @con p' b n f υs υs' σ' τ' hlen hf hσ hτ hother _ ih =>
    simp only [Share.packAtPath, hf, ↓reduceDIte, Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj1 : j < υs.length := by simpa using h1
    by_cases hjf : j = f
    · subst hjf
      rw [List.getElem_set_self]
      have e1 : υs[j] = σ' := Option.some.inj ((List.getElem?_eq_getElem hj1).symm.trans hσ)
      have e2 : υs'[j] = τ' := Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hτ)
      rw [e1, e2]; exact ih
    · rw [List.getElem_set_ne (Ne.symm hjf)]
      have e := hother j hjf
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem h2] at e
      exact Option.some.inj e
  | ex _ ih => simp [Share.packAtPath, ih]

omit [Worlds W A] [LeafLe W K] in
theorem Share.ReplaceAt.layout_eq {p : SharePath} {σ σ_sub τ_sub τ : Share A K B}
    (h : Share.ReplaceAt σ_sub τ_sub p σ τ) (hl : σ_sub.layout = τ_sub.layout) : σ.layout = τ.layout := by
  induction h with
  | empty => exact hl
  | ptr _ ih => simp [Share.layout, ih]
  | pin _ ih => simp [Share.layout, ih]
  | tup hlen _ hσ hτ hother _ ih =>
    simp only [Share.layout_tuple, Layout.tuple.injEq]
    exact map_eq_of_forall₂ (forall₂_of_replace (R := fun x y => x.layout = y.layout) (fun _ => rfl) hlen hσ hτ hother ih)
  | con _ _ _ _ _ _ _ => rfl
  | ex _ ih => simp [Share.layout, ih]

omit [Worlds W A] [LeafLe W K] in
/-- Wrapping a sub-share in `.ex as` along a borrow-free path preserves all `Due` pairs. -/
theorem Share.ReplaceAt.due_of_pack {d : A → Bool} {p : SharePath} {as : List A}
    {σ σ_sub τ : Share A K B} {o : Share A K B × Share A K B}
    (h : Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ) (ho : τ.Due d o) : σ.Due d o := by
  induction h generalizing o with
  | empty => cases ho with | ex ho' => exact ho'
  | ptr _ ih => cases ho with | ptr ho' => exact .ptr (ih ho')
  | pin _ ih => cases ho with | pin ho' => exact .pin (ih ho')
  | @tup p' i σs τs σ' τ' hlen hi hσ hτ hother _ ih =>
    cases ho with
    | tuple hmem ho' =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      by_cases hji : j = i
      · subst hji
        rw [hτ] at hj; cases hj
        exact .tuple (List.mem_of_getElem? hσ) (ih ho')
      · have hEq := hother j hji
        rw [hj] at hEq
        exact .tuple (List.mem_of_getElem? hEq) ho'
  | @con p' b n f υs υs' σ' τ' hlen hf hσ hτ hother _ ih =>
    cases ho with
    | variant ha hmem ho' =>
      rw [List.mem_singleton] at ha; subst ha
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      by_cases hjf : j = f
      · subst hjf
        rw [hτ] at hj; cases hj
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hσ) (ih ho')
      · have hEq := hother j hjf
        rw [hj] at hEq
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hEq) ho'
  | ex _ ih => cases ho with | ex ho' => exact .ex (ih ho')

/-- Packing `.ex as` at a borrow-free path preserves full `SettlesH v` (used for `Forgettable` in
    `Reorg.forgetMutBorrow`). -/
theorem Share.ReplaceAt.settlesH_pack {v : W} {p : SharePath} {as : List A}
    {σ σ_sub τ : Share A K B} (h : Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ)
    (hs : σ.SettlesH v) : τ.SettlesH v := by
  intro π k C P hm
  obtain ⟨π', k', hm'⟩ := Share.Due.posn (h.due_of_pack hm.due)
  exact hs π' k' C P hm'

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
/-- Packing `.ex as` at a borrow-free path inserts `ExIn P` for every `P` matched by `as`. -/
theorem Share.ReplaceAt.exIn_self {P : A → Prop} {p : SharePath} {as : List A}
    {σ σ_sub τ : Share A K B} (h : Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ)
    (ha : ∃ a ∈ as, P a) : ExIn P τ := by
  induction h with
  | empty => exact .here ha
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | tup _ _ _ hτ _ _ ih => exact .tuple (List.mem_of_getElem? hτ) ih
  | con _ _ _ hτ _ _ ih => exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hτ) ih
  | ex _ ih => exact .ex ih

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
/-- Packing `.ex as` at a borrow-free path preserves all pre-existing `ExIn P`. -/
theorem Share.ReplaceAt.exIn_mono {P : A → Prop} {p : SharePath} {as : List A}
    {σ σ_sub τ : Share A K B} (h : Share.ReplaceAt σ_sub (.ex as σ_sub) p σ τ)
    (hex : ExIn P σ) : ExIn P τ := by
  induction h with
  | empty => exact .ex hex
  | ptr _ ih => cases hex with | ptr hex' => exact .ptr (ih hex')
  | pin _ ih => cases hex with | pin hex' => exact .pin (ih hex')
  | @tup p' i σs τs σ' τ' _ _ hσ hτ hother _ ih =>
    cases hex with
    | tuple hmem hex' =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      by_cases hji : j = i
      · subst hji; rw [hσ] at hj; cases hj
        exact .tuple (List.mem_of_getElem? hτ) (ih hex')
      · have hEq := hother j hji; rw [hj] at hEq
        exact .tuple (List.mem_of_getElem? hEq.symm) hex'
  | @con p' b n f υs υs' σ' τ' _ _ hσ hτ hother _ ih =>
    cases hex with
    | variant ha hmem hex' =>
      rw [List.mem_singleton] at ha; subst ha
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
      by_cases hjf : j = f
      · subst hjf; rw [hσ] at hj; cases hj
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hτ) (ih hex')
      · have hEq := hother j hjf; rw [hj] at hEq
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hEq.symm) hex'
  | ex _ ih =>
    cases hex with
    | here ha => exact .here ha
    | ex hex' => exact .ex (ih hex')

end ReplaceAtProps

/-! ### Live-existential real dues (`DueKLive`) and live-existential `N`-settlement (`SettlesOnLiveH`) -/

section DueKLiveSec
variable [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-- Real `N`-dues along paths that do not enter any `.ex as _` node packing an atom dead under `d`.
    Matches `ExCodes.settlesOnLive` in `Logic/IslandsEx.lean`. -/
inductive Share.DueKLive (d N : A → Bool) : Share A K B → Share A K B × Share A K B → Prop
  | tuple {σs : List (Share A K B)} {σ o} : σ ∈ σs → DueKLive d N σ o → DueKLive d N (.tuple σs) o
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {a σ o} :
      a ∈ alts → σ ∈ a.2 → DueKLive d N σ o → DueKLive d N (.variant b alts) o
  | ptr {b : B} {σ o} : DueKLive d N σ o → DueKLive d N (.ptr b σ) o
  | pin {x : Nat} {σ o} : DueKLive d N σ o → DueKLive d N (.pin x σ) o
  | cont {π : Access A K B} {a : A} {σ o} : π ≠ .none → DueKLive d N σ o → DueKLive d N (.life π a σ) o
  | here {C P : Share A K B} {a : A} {σ} : N a → DueKLive d N (.life (.edit C P) a σ) (C, P)
  | hereTop {C P : Share A K B} {a : A} {σ} : N a → σ.isNone = false →
      DueKLive d N (.life (.edit C P) a σ) (C, .none C.layout)
  | content {C P : Share A K B} {a : A} {σ o} : DueKLive d N C o → DueKLive d N (.life (.edit C P) a σ) o
  | ex {as : List A} {σ o} : (∀ a ∈ as, d a = false) → DueKLive d N σ o → DueKLive d N (.ex as σ) o

def Share.duesKLive (d N : A → Bool) (σ : Share A K B) : Set (Share A K B × Share A K B) :=
  {o | σ.DueKLive d N o}

/-- Edit atoms reachable along `DueKLive` paths (skipping `.life .none` promises and dead `.ex` subtrees). -/
inductive Share.LiveEditAtom (d : A → Bool) : Share A K B → A → Prop
  | tuple {σs : List (Share A K B)} {σ a} : σ ∈ σs → LiveEditAtom d σ a → LiveEditAtom d (.tuple σs) a
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {p σ a} :
      p ∈ alts → σ ∈ p.2 → LiveEditAtom d σ a → LiveEditAtom d (.variant b alts) a
  | ptr {b : B} {σ a} : LiveEditAtom d σ a → LiveEditAtom d (.ptr b σ) a
  | pin {x : Nat} {σ a} : LiveEditAtom d σ a → LiveEditAtom d (.pin x σ) a
  | cont {π : Access A K B} {b : A} {σ a} : π ≠ .none → LiveEditAtom d σ a → LiveEditAtom d (.life π b σ) a
  | here {C P : Share A K B} {a : A} {σ} : LiveEditAtom d (.life (.edit C P) a σ) a
  | content {C P : Share A K B} {b : A} {σ a} : LiveEditAtom d C a → LiveEditAtom d (.life (.edit C P) b σ) a
  | ex {as : List A} {σ a} : (∀ b ∈ as, d b = false) → LiveEditAtom d σ a → LiveEditAtom d (.ex as σ) a

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.toDueK {d N : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (ho : σ.DueKLive d N o) : σ.DueK N o := by
  induction ho with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | here hN => exact .here hN
  | hereTop hN hn => exact .hereTop hN hn
  | content _ ih => exact .content ih
  | ex _ _ ih => exact .ex ih

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.toDue {d N : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (ho : σ.DueKLive d N o) : σ.Due N o :=
  ho.toDueK.toDue

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.mono_N {d N N' : A → Bool} (hNN' : ∀ a, N a = true → N' a = true)
    {σ : Share A K B} {o : Share A K B × Share A K B} (ho : σ.DueKLive d N o) : σ.DueKLive d N' o := by
  induction ho with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | here hN => exact .here (hNN' _ hN)
  | hereTop hN hn => exact .hereTop (hNN' _ hN) hn
  | content _ ih => exact .content ih
  | ex hal _ ih => exact .ex hal ih

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.anti_d {d d' N : A → Bool} (hdd' : ∀ a, d' a = false → d a = false)
    {σ : Share A K B} {o : Share A K B × Share A K B} (ho : σ.DueKLive d' N o) : σ.DueKLive d N o := by
  induction ho with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | here hN => exact .here hN
  | hereTop hN hn => exact .hereTop hN hn
  | content _ ih => exact .content ih
  | ex hal _ ih => exact .ex (fun a ha => hdd' a (hal a ha)) ih

omit [Worlds W A] [LeafLe W K] in
/-- A `DueKLive d N` due lifts directly to a `DueP d` due along an `ExAlive` path — no `¬ ExInK` needed! -/
theorem Share.DueKLive.posn_exAlive {d N : A → Bool} (hNd : ∀ a, N a = true → d a = true)
    {σ : Share A K B} {o : Share A K B × Share A K B} (ho : σ.DueKLive d N o) :
    ∃ π k, σ.DueP d (π, k, o) ∧ PStep.ExAlive π := by
  induction ho with
  | tuple hm _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨.tup i :: π, k, .tuple hi hp, hal⟩
  | variant ha hm _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨.alt _ j :: π, k, .variant ha hj hp, hal⟩
  | ptr _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    exact ⟨.ptr :: π, k, .ptr hp, hal⟩
  | pin _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    exact ⟨π, k, .pin hp, hal⟩
  | cont _ _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    exact ⟨π, k, .cont hp, hal⟩
  | here hN => exact ⟨[], .here, .here (hNd _ hN), trivial⟩
  | hereTop hN hn => exact ⟨[], .top, .hereTop (hNd _ hN) hn, trivial⟩
  | content _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    exact ⟨.content :: π, k, .content hp, hal⟩
  | @ex as _ _ hlive _ ih =>
    obtain ⟨π, k, hp, hal⟩ := ih
    have hall : as.all (fun a => !d a) = true :=
      List.all_eq_true.2 fun a ha => by rw [hlive a ha]; rfl
    exact ⟨.ex (as.all fun a => !d a) :: π, k, .ex hp, ⟨hall, hal⟩⟩

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.liveEditAtom {d N : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (ho : σ.DueKLive d N o) : ∃ a, σ.LiveEditAtom d a ∧ N a = true := by
  induction ho with
  | tuple hm _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .tuple hm ha, hN⟩
  | variant ha hm _ ih => obtain ⟨a, ha', hN⟩ := ih; exact ⟨a, .variant ha hm ha', hN⟩
  | ptr _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .ptr ha, hN⟩
  | pin _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .pin ha, hN⟩
  | cont hπ _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .cont hπ ha, hN⟩
  | here hN => exact ⟨_, .here, hN⟩
  | hereTop hN _ => exact ⟨_, .here, hN⟩
  | content _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .content ha, hN⟩
  | ex hal _ ih => obtain ⟨a, ha, hN⟩ := ih; exact ⟨a, .ex hal ha, hN⟩

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
theorem Share.LiveEditAtom.mem_atomsL {d : A → Bool} {σ : Share A K B} {a : A}
    (h : σ.LiveEditAtom d a) : a ∈ σ.atomsL := by
  induction h with
  | tuple hm _ ih => exact by simpa [Share.atomsL] using ⟨_, hm, ih⟩
  | variant ha hm _ ih => exact by simpa [Share.atomsL] using ⟨_, _, ha, _, hm, ih⟩
  | ptr _ ih => simpa [Share.atomsL] using ih
  | pin _ ih => simpa [Share.atomsL] using ih
  | cont _ _ ih => simp [Share.atomsL, ih]
  | here => simp [Share.atomsL]
  | content _ ih => simp [Share.atomsL, Access.atomsL, ih]
  | ex _ _ ih => simp [Share.atomsL, ih]

omit [Worlds W A] [Leaf K B] [LeafLe W K] in
theorem Share.LiveEditAtom.anti_d {d d' : A → Bool} (hdd' : ∀ b, d' b = false → d b = false)
    {σ : Share A K B} {a : A} (h : σ.LiveEditAtom d' a) : σ.LiveEditAtom d a := by
  induction h with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | here => exact .here
  | content _ ih => exact .content ih
  | ex hal _ ih => exact .ex (fun b hb => hdd' b (hal b hb)) ih

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.atom {d N : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}
    (ho : σ.DueKLive d N o) : ∃ a ∈ σ.atomsL, N a = true :=
  Share.DueK.atom ho.toDueK

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueKLive.mem_atomsL [DecidableEq A] {d : A → Bool} {σ : Share A K B} {a : A}
    {o : Share A K B × Share A K B} (ho : σ.DueKLive d (fun x => decide (x = a)) o) : a ∈ σ.atomsL :=
  Share.DueK.mem_atomsL ho.toDueK

omit [Worlds W A] [LeafLe W K] in
theorem Share.Cut.dueKLive {d N : A → Bool} {σ ρ : Share A K B} {o : Share A K B × Share A K B}
    (hc : Share.Cut σ ρ) (ho : σ.DueKLive d N o) : ρ.DueKLive d N o := by
  induction ho generalizing ρ with
  | tuple hm _ ih =>
    cases hc with
    | refl => exact .tuple hm (ih .refl)
    | tuple hs =>
      obtain ⟨ρ', hρ', hc'⟩ := forall₂_mem_left hs hm
      exact .tuple hρ' (ih hc')
  | variant ha hm _ ih =>
    cases hc with
    | refl => exact .variant ha hm (ih .refl)
    | con hs =>
      simp only [List.mem_singleton] at ha; subst ha
      obtain ⟨ρ', hρ', hc'⟩ := forall₂_mem_left hs hm
      exact .variant (List.mem_singleton_self _) hρ' (ih hc')
  | ptr _ ih =>
    cases hc with
    | refl => exact .ptr (ih .refl)
    | ptr hc => exact .ptr (ih hc)
  | pin _ ih =>
    cases hc with
    | refl => exact .pin (ih .refl)
    | pin hc => exact .pin (ih hc)
  | cont hπ _ ih =>
    cases hc with
    | refl => exact .cont hπ (ih .refl)
    | cont hc _ => exact .cont hπ (ih hc)
    | «show» hc => exact .cont hπ (ih hc)
    | loan => exact (hπ rfl).elim
  | here ha =>
    cases hc with
    | refl => exact .here ha
    | cont _ => exact .here ha
  | hereTop ha hn =>
    cases hc with
    | refl => exact .hereTop ha hn
    | @cont _ _ _ _ ρ _ hρ =>
      refine .hereTop ha ?_
      cases e : ρ.isNone
      · rfl
      · rw [hρ e] at hn; cases hn
  | content h _ =>
    cases hc with
    | refl => exact .content h
    | cont _ => exact .content h
  | ex hal _ ih =>
    cases hc with
    | refl => exact .ex hal (ih .refl)
    | ex hc => exact .ex hal (ih hc)

/-- Live-existential `N`-settlement at `LeHf`: every real `N`-due of `σ` along a path that does not
    cross any `.ex` node packing an atom dead at `v` settles at `v`. -/
def Share.SettlesOnLiveH (v : W) (N : A → Bool) (σ : Share A K B) : Prop :=
  ∀ o, σ.DueKLive (dead v) N o → v ⊩ o.1 ≤ₕ o.2

theorem Share.settlesOnLiveH_of_settlesOnKH {v : W} {N : A → Bool} {σ : Share A K B}
    (h : σ.SettlesOnKH v N) : σ.SettlesOnLiveH v N :=
  fun o ho => h o ho.toDueK

theorem Share.settlesOnLiveH_of_settlesH {v : W} {N : A → Bool} {σ : Share A K B}
    (hN : ∀ a, N a = true → dead v a = true) (h : σ.SettlesH v) : σ.SettlesOnLiveH v N :=
  Share.settlesOnLiveH_of_settlesOnKH (settlesOnKH_of_settlesH hN h)

theorem Share.settlesOnLiveH_of_funded {v : W} {N : A → Bool} {σ : Share A K B}
    (hN : ∀ a, N a = true → dead v a = true) (h : σ.SettlesOnKH v (dead v)) : σ.SettlesOnLiveH v N :=
  Share.settlesOnLiveH_of_settlesOnKH (h.mono hN)

theorem Share.settlesOnLiveH_of_settlesLiveH {v : W} {N : A → Bool} {σ : Share A K B}
    (hN : ∀ a, N a = true → dead v a = true) (h : σ.SettlesLiveH v) : σ.SettlesOnLiveH v N := by
  intro o ho
  obtain ⟨π, k, hp, hal⟩ := ho.posn_exAlive hN
  exact h π k o.1 o.2 hp hal

theorem Share.settlesOnLiveH_of_atomsL {v : W} {N : A → Bool} {σ : Share A K B}
    (habs : ∀ a ∈ σ.atomsL, N a = false) : σ.SettlesOnLiveH v N :=
  Share.settlesOnLiveH_of_settlesOnKH (Share.settlesOnKH_of_atomsL habs)

theorem Share.settlesOnLiveH_of_no_liveEditAtom {v : W} {N : A → Bool} {σ : Share A K B}
    (habs : ∀ a, σ.LiveEditAtom (dead v) a → N a = false) : σ.SettlesOnLiveH v N := by
  intro o ho
  obtain ⟨a, ha, hNa⟩ := ho.liveEditAtom
  rw [habs a ha] at hNa
  cases hNa

theorem Share.settlesOnLiveH_mono_N {v : W} {N N' : A → Bool} {σ : Share A K B}
    (hNN' : ∀ a, N a = true → N' a = true) (h : σ.SettlesOnLiveH v N') : σ.SettlesOnLiveH v N :=
  fun o ho => h o (ho.mono_N hNN')

/-- `SettlesOnLiveH` is monotone in the world: as more atoms die, fewer `.ex` subtrees remain live
    and existing `LeHf` proofs transfer forward. -/
theorem Share.settlesOnLiveH_world_mono {w v : W} {N : A → Bool} {σ : Share A K B}
    (hwv : w ≤ v) (h : σ.SettlesOnLiveH w N) : σ.SettlesOnLiveH v N := by
  intro o ho
  have hdd : ∀ a, dead v a = false → dead w a = false := fun a hv => by
    cases hw : dead w a
    · rfl
    · have := dead_mono hwv hw; rw [hv] at this; cases this
  exact leHf_mono (h o (ho.anti_d hdd)) hwv

theorem Share.settlesOnLiveH_of_cut {v : W} {N : A → Bool} {σ ρ : Share A K B}
    (hc : Share.Cut σ ρ) (h : ρ.SettlesOnLiveH v N) : σ.SettlesOnLiveH v N :=
  fun o ho => h o (hc.dueKLive ho)

/-- If every atom in `τ.atomsL` is live at `w`, then `τ` has no `ExAlive` dues at `w`, hence
    `τ.SettlesLiveH w` holds vacuously. -/
theorem Share.settlesLiveH_of_all_live {w : W} {τ : Share A K B}
    (hall : ∀ a ∈ τ.atomsL, dead w a = false) : τ.SettlesLiveH w := by
  intro π k C P hd hal
  suffices False from this.elim
  have haux : ∀ {σ : Share A K B} {x : List PStep × DKind × (Share A K B × Share A K B)},
      σ.DueP (dead w) x → PStep.ExAlive x.1 → (∀ a ∈ σ.atomsL, dead w a = false) → False := by
    intro σ x hx
    induction hx with
    | tuple hi _ ih =>
      intro hal' hall'
      exact ih hal' fun a ha => hall' a (by simpa [Share.atomsL] using ⟨_, List.mem_of_getElem? hi, ha⟩)
    | variant ha hj _ ih =>
      intro hal' hall'
      exact ih hal' fun a ha' => hall' a (by simpa [Share.atomsL] using ⟨_, _, ha, _, List.mem_of_getElem? hj, ha'⟩)
    | ptr _ ih => intro hal' hall'; exact ih hal' fun a ha => hall' a (by simpa [Share.atomsL] using ha)
    | pin _ ih => intro hal' hall'; exact ih hal' fun a ha => hall' a (by simpa [Share.atomsL] using ha)
    | cont _ ih => intro hal' hall'; exact ih hal' fun a ha => hall' a (by simp [Share.atomsL, ha])
    | @here _ _ a _ hda =>
      intro _ hall'
      have := hall' a (by simp [Share.atomsL]); rw [hda] at this; cases this
    | @hereTop _ _ a _ hda _ =>
      intro _ hall'
      have := hall' a (by simp [Share.atomsL]); rw [hda] at this; cases this
    | content _ ih => intro hal' hall'; exact ih hal' fun a ha => hall' a (by simp [Share.atomsL, Access.atomsL, ha])
    | ex _ ih => intro hal' hall'; exact ih hal'.2 fun a ha => hall' a (by simp [Share.atomsL, ha])
    | @nom0 b kc as ts alt j _ _ _ _ halt h0 hj _ ih =>
      intro hal' hall'
      have hmem := List.mem_of_getElem? hj
      refine ih hal' fun a ha => ?_
      rcases Leaf.unfoldEx_inst_atoms b kc as ts halt (fun i => (h0 ▸ i).elim0) hmem ha with
        h | ⟨τ₀, hτ₀, h⟩ | ⟨i, _⟩
      · exact hall' a (by simp [Share.atomsL, h])
      · exact hall' a (by simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩)
      · exact ((h0 ▸ i) : Fin 0).elim0
    | @nomEx b kc as ts alt γs j _ _ _ _ halt _ hj _ ih =>
      intro hal' hall'
      have hmem := List.mem_of_getElem? hj
      have hγalive : ∀ i : Fin alt.exCount, dead w (γs i) = false := fun i => by
        have hi := List.all_eq_true.1 hal'.1 (γs i) (List.mem_ofFn.2 ⟨i, rfl⟩)
        simpa using hi
      refine ih hal'.2 fun a ha => ?_
      rcases Leaf.unfoldEx_inst_atoms b kc as ts halt γs hmem ha with
        h | ⟨τ₀, hτ₀, h⟩ | ⟨i, rfl⟩
      · exact hall' a (by simp [Share.atomsL, h])
      · exact hall' a (by simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩)
      · exact hγalive i
  exact haux hd hal hall

/-- Live-existential `N`-settlement transfer under `w ⊩ σ ≤ₕ τ`: requires NO `¬ ExInK` premise! -/
theorem Share.leHf_settlesOnLiveH_of_no_new_die {w v : W} {σ τ : Share A K B} {N : A → Bool}
    (hle : w ⊩ σ ≤ₕ τ) (hwv : w ≤ v)
    (hN_dead : ∀ a, N a = true → dead v a = true)
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hs : τ.SettlesLiveH w) : σ.SettlesOnLiveH v N :=
  Share.settlesOnLiveH_of_settlesLiveH hN_dead (Share.leHf_settlesLiveH_of_no_new_die hle hwv hno hs)

/-- Localized version of `Share.leHf_settlesOnLiveH_of_no_new_die`: does not require full
    `τ.SettlesLiveH w`, only that any `τ`-due at `w` matching an `ExAlive` `N`-due path of `σ`
    settles at `w`. -/
theorem Share.leHf_settlesOnLiveH_of_tau_due_settles {w v : W} {σ τ : Share A K B} {N : A → Bool}
    (hle : w ⊩ σ ≤ₕ τ) (hwv : w ≤ v)
    (hN_dead : ∀ a, N a = true → dead v a = true)
    (hno : ∀ a ∈ τ.atomsL, dead w a = false → dead v a = false)
    (hτ : ∀ π k C' P', (∃ C P, σ.DueKLive (dead v) N (C, P) ∧ σ.DueP (dead v) (π, k, (C, P)) ∧ PStep.ExAlive π) →
      τ.DueP (dead w) (π, k, (C', P')) → w ⊩ C' ≤ₕ P') :
    σ.SettlesOnLiveH v N := by
  intro ⟨C, P⟩ ho
  obtain ⟨π, k, hp, hal⟩ := ho.posn_exAlive hN_dead
  rcases (leHf_iff.1 hle).2 v hwv π k C P hp with hCP | ⟨C', P', hp', hCC', hP'P⟩
  · exact hCP
  · have hp'w : τ.DueP (dead w) (π, k, (C', P')) := Share.dueP_back_of_no_new_die hwv hno hp' hal
    exact leHf_trans (leHf_trans hCC' (leHf_mono (hτ π k C' P' ⟨C, P, ho, hp, hal⟩ hp'w) hwv)) hP'P

/-- Corollary when all atoms of `τ` are live at `w` (no `τ.SettlesLiveH w` premise needed). -/
theorem Share.leHf_settlesOnLiveH_of_all_live {w v : W} {σ τ : Share A K B} {N : A → Bool}
    (hle : w ⊩ σ ≤ₕ τ) (hwv : w ≤ v)
    (hN_dead : ∀ a, N a = true → dead v a = true)
    (hall : ∀ a ∈ τ.atomsL, dead v a = false) : σ.SettlesOnLiveH v N :=
  Share.leHf_settlesOnLiveH_of_no_new_die hle hwv hN_dead (fun a ha _ => hall a ha)
    (Share.settlesLiveH_of_all_live fun a ha => by
      cases hw : dead w a
      · rfl
      · have := dead_mono hwv hw; rw [hall a ha] at this; cases this)

/-! ### Structural characterization of `SettlesOnLiveH` (for `ExLaws.fits_readyOnLiveX`) -/

@[simp] theorem Share.settlesOnLiveH_val {v : W} {N : A → Bool} {k : K} :
    (Share.val k : Share A K B).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho⟩

@[simp] theorem Share.settlesOnLiveH_empty {v : W} {N : A → Bool} {L : Layout B} :
    (Share.empty L : Share A K B).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho⟩

@[simp] theorem Share.settlesOnLiveH_none {v : W} {N : A → Bool} {L : Layout B} :
    (Share.none L : Share A K B).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho⟩

@[simp] theorem Share.settlesOnLiveH_fn {v : W} {N : A → Bool} {n : FnNode K} {as : List A} {b : B} :
    (Share.fn n as b : Share A K B).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho⟩

@[simp] theorem Share.settlesOnLiveH_nom {v : W} {N : A → Bool} {b : B} {kc : K} {as : List A}
    {σs : List (Share A K B)} :
    (Share.nom b kc as σs : Share A K B).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho⟩

@[simp] theorem Share.settlesOnLiveH_tuple {v : W} {N : A → Bool} {σs : List (Share A K B)} :
    (Share.tuple σs).SettlesOnLiveH v N ↔ ∀ σ ∈ σs, σ.SettlesOnLiveH v N :=
  ⟨fun h σ hσ o ho => h o (.tuple hσ ho), fun h o ho => by cases ho with | tuple hσ ho => exact h _ hσ o ho⟩

@[simp] theorem Share.settlesOnLiveH_variant {v : W} {N : A → Bool} {b : B}
    {alts : List (Nat × List (Share A K B))} :
    (Share.variant b alts).SettlesOnLiveH v N ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.SettlesOnLiveH v N :=
  ⟨fun h a ha σ hσ o ho => h o (.variant ha hσ ho),
   fun h o ho => by cases ho with | variant ha hσ ho => exact h _ ha _ hσ o ho⟩

@[simp] theorem Share.settlesOnLiveH_ptr {v : W} {N : A → Bool} {b : B} {σ : Share A K B} :
    (Share.ptr b σ).SettlesOnLiveH v N ↔ σ.SettlesOnLiveH v N :=
  ⟨fun h o ho => h o (.ptr ho), fun h o ho => by cases ho with | ptr ho => exact h o ho⟩

@[simp] theorem Share.settlesOnLiveH_pin {v : W} {N : A → Bool} {x : Nat} {σ : Share A K B} :
    (Share.pin x σ).SettlesOnLiveH v N ↔ σ.SettlesOnLiveH v N :=
  ⟨fun h o ho => h o (.pin ho), fun h o ho => by cases ho with | pin ho => exact h o ho⟩

theorem Share.settlesOnLiveH_ex_dead {v : W} {N : A → Bool} {as : List A} {σ : Share A K B}
    (hdead : ∃ a ∈ as, dead v a = true) : (Share.ex as σ).SettlesOnLiveH v N := by
  intro o ho
  cases ho with
  | ex hal _ =>
    obtain ⟨a, ha, hd⟩ := hdead
    have := hal a ha; rw [hd] at this; cases this

theorem Share.settlesOnLiveH_ex_live {v : W} {N : A → Bool} {as : List A} {σ : Share A K B}
    (hlive : ∀ a ∈ as, dead v a = false) :
    (Share.ex as σ).SettlesOnLiveH v N ↔ σ.SettlesOnLiveH v N :=
  ⟨fun h o ho => h o (.ex hlive ho), fun h o ho => by cases ho with | ex _ ho => exact h o ho⟩

@[simp] theorem Share.settlesOnLiveH_life_none {v : W} {N : A → Bool} {a : A} {σ : Share A K B} :
    (Share.life .none a σ).SettlesOnLiveH v N ↔ True :=
  ⟨fun _ => trivial, fun _ _ ho => by cases ho with | cont hπ _ => exact (hπ rfl).elim⟩

@[simp] theorem Share.settlesOnLiveH_life_show {v : W} {N : A → Bool} {a : A} {σ : Share A K B} :
    (Share.life .show a σ).SettlesOnLiveH v N ↔ σ.SettlesOnLiveH v N :=
  ⟨fun h o ho => h o (.cont (by simp) ho), fun h o ho => by cases ho with | cont _ ho => exact h o ho⟩

@[simp] theorem Share.settlesOnLiveH_life_read {v : W} {N : A → Bool} {T : Share A K B} {a : A} {σ : Share A K B} :
    (Share.life (.read T) a σ).SettlesOnLiveH v N ↔ σ.SettlesOnLiveH v N :=
  ⟨fun h o ho => h o (.cont (by simp) ho), fun h o ho => by cases ho with | cont _ ho => exact h o ho⟩

@[simp] theorem Share.settlesOnLiveH_life_edit {v : W} {N : A → Bool} {C P : Share A K B} {a : A} {σ : Share A K B} :
    (Share.life (.edit C P) a σ).SettlesOnLiveH v N ↔
      C.SettlesOnLiveH v N ∧ (N a = true → v ⊩ C ≤ₕ P) ∧
        (N a = true → σ.isNone = false → v ⊩ C ≤ₕ .none C.layout) ∧ σ.SettlesOnLiveH v N := by
  constructor
  · intro h
    exact ⟨fun o ho => h o (.content ho),
      fun hN => h (C, P) (.here hN),
      fun hN hn => h (C, .none C.layout) (.hereTop hN hn),
      fun o ho => h o (.cont (by simp) ho)⟩
  · rintro ⟨hC, hCP, hCT, hσ⟩ o ho
    cases ho with
    | here hN => exact hCP hN
    | hereTop hN hn => exact hCT hN hn
    | content ho => exact hC o ho
    | cont _ ho => exact hσ o ho

end DueKLiveSec

end BorrowCheck.BL
