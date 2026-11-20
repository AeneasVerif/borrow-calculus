module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Path

/-!
# The activated-node fact `act_realized`: the definitions (round m269A)

`reports/bc3-wA-m269.md`. The definitions of the stored form of `act_realized`, moved unchanged
(same names) from `Typing/ActRealizedKit257.lean` (round m260A, K1), so that the step relations of
the End exit and of the fold pass, which the kit imports, can carry the node fact of what they
write (`reports/bc3-wC-m261.md`, correction 1):

* `RStep_m257I`, `RWalk_m257I`: structural walks of a BC type, with the loan lifetimes passed;
* `KillsLe0_m257I`, `TyRef0_m257I`: "keeps the kills", context-free;
* `Value.loanView_m257I`, `Value.IsResNode_m257I`;
* `Value.ArlOk0_m257I`, `Value.ArbOk0_m257I`: the fact at an activated node;
* `Value.ActRealized0_m257I`, `Env.ActRealized0_m257I`: the stored conjunct;
* `Value.ActNodeOk0_m269A` (new): the fact of an activated node `u` for a content `c`;
* the node-level lemmas the producers of those step relations use (new, round m269A).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- A step of a (fold-free) type path. -/
inductive RStep_m257I where
  | deref
  | field (k : Nat)
  | branch (s : SymbolicId) (b : Bool)
  | res

/-- The structural walk of a BC type along a fold-free type path, with the list of the loan
    lifetimes it passes. -/
inductive RWalk_m257I : BC.Ty → List RStep_m257I → List (Option Lifetime) → Prop
  | nil {τ : BC.Ty} : RWalk_m257I τ [] []
  | box {τ : BC.Ty} {π : List RStep_m257I} {K : List (Option Lifetime)} :
      RWalk_m257I τ π K → RWalk_m257I (.box τ) (.deref :: π) K
  | mutBorrow {α : Option BC.LftVar} {τp τc : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      RWalk_m257I τc π K → RWalk_m257I (.mutBorrow α τp τc) (.deref :: π) K
  | resBorrow {α β : Option BC.LftVar} {τc τf : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      RWalk_m257I τc π K → RWalk_m257I (.resBorrow α τc β τf) (.deref :: π) K
  | tuple {τs : List BC.Ty} {k : Nat} {τ : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      τs[k]? = some τ → RWalk_m257I τ π K → RWalk_m257I (.tuple τs) (.field k :: π) K
  | cons {T : String} {n : Nat} {τs υs : List BC.Ty} {k : Nat} {υ : BC.Ty}
      {π : List RStep_m257I} {K : List (Option Lifetime)} :
      υs[k]? = some υ → RWalk_m257I υ π K → RWalk_m257I (.cons T n τs υs) (.field k :: π) K
  | ite {s : SymbolicId} {b : Bool} {τ₀ τ₁ : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      RWalk_m257I (if b then τ₀ else τ₁) π K →
      RWalk_m257I (.ifThenElse s τ₀ τ₁) (.branch s b :: π) K
  | mutLoan {α : Option BC.LftVar} {a : Option Lifetime} {τ : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      α = BC.LftVar.ofOpt a → RWalk_m257I τ π K → RWalk_m257I (.mutLoan α τ) π (a :: K)
  | shrLoan {α : Option BC.LftVar} {τ : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      RWalk_m257I τ π K → RWalk_m257I (.shrLoan α τ) π K
  | resFut {α β : Option BC.LftVar} {b : Option Lifetime} {τp τc τf : BC.Ty}
      {π : List RStep_m257I} {K : List (Option Lifetime)} :
      β = BC.LftVar.ofOpt b → RWalk_m257I τf π K →
      RWalk_m257I (.resLoan α τp τc β τf) π (b :: K)
  | resCur {α β : Option BC.LftVar} {τp τc τf : BC.Ty} {π : List RStep_m257I}
      {K : List (Option Lifetime)} :
      RWalk_m257I τc π K → RWalk_m257I (.resLoan α τp τc β τf) (.res :: π) K

/-- `K'` keeps the kills of `K`, up to `∅`. -/
def KillsLe0_m257I (K K' : List (Option Lifetime)) : Prop := ∀ a ∈ K, a = none ∨ a ∈ K'

/-- **`τ'` keeps the kills of `τ`**, context-free. -/
def TyRef0_m257I (τ τ' : BC.Ty) : Prop :=
  ∀ (π : List RStep_m257I) (K : List (Option Lifetime)), RWalk_m257I τ π K →
    ∃ K', RWalk_m257I τ' π K' ∧ KillsLe0_m257I K K'

theorem TyRef0_m257I.refl (τ : BC.Ty) : TyRef0_m257I τ τ :=
  fun _ K h => ⟨K, h, fun _ ha => .inr ha⟩

theorem TyRef0_m257I.trans {τ τ' τ'' : BC.Ty} (h : TyRef0_m257I τ τ')
    (h' : TyRef0_m257I τ' τ'') : TyRef0_m257I τ τ'' := by
  intro π K hw
  obtain ⟨K', hw', hk⟩ := h π K hw
  obtain ⟨K'', hw'', hk'⟩ := h' π K' hw'
  refine ⟨K'', hw'', fun a ha => ?_⟩
  rcases hk a ha with rfl | hm
  · exact .inl rfl
  · exact hk' a hm

/-- Two types with the same walks (same kill lists): the first keeps the kills of the second. -/
theorem TyRef0_m257I.of_walks_m269A {τ τ' : BC.Ty}
    (h : ∀ π K, RWalk_m257I τ π K → RWalk_m257I τ' π K) : TyRef0_m257I τ τ' :=
  fun π K hw => ⟨K, h π K hw, fun _ ha => .inr ha⟩

/-- Congruence through a mutable loan layer of the same lifetime. -/
theorem TyRef0_m257I.mutLoan_m269A {α : Option BC.LftVar} {τ τ' : BC.Ty}
    (h : TyRef0_m257I τ τ') : TyRef0_m257I (.mutLoan α τ) (.mutLoan α τ') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, fun _ ha => by simp at ha⟩
  | mutLoan he hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      refine ⟨_ :: K', .mutLoan he hw', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (List.mem_cons_self ..)
      · rcases hk x hx with hn | hm
        · exact .inl hn
        · exact .inr (List.mem_cons_of_mem _ hm)

/-- Congruence through a mutable borrow (the walk enters the current). -/
theorem TyRef0_m257I.mutBorrow_m269A {α : Option BC.LftVar} {p p' c c' : BC.Ty}
    (h : TyRef0_m257I c c') : TyRef0_m257I (.mutBorrow α p c) (.mutBorrow α p' c') := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, fun _ ha => by simp at ha⟩
  | mutBorrow hw =>
      obtain ⟨K', hw', hk⟩ := h _ _ hw
      exact ⟨K', .mutBorrow hw', hk⟩

/-- Proof-only (round m275B): the type standing for a cut subtree in the spine view. Only its
    walks matter (the empty one, `RWalk_m257I.bot_m275B`); a closed constant, so that every type
    operation (renaming, ending, expansion) maps it to itself. -/
abbrev cutTy_m275B : BC.Ty := .bot (.tuple [])

-- The pinned views are named, though unused, to mirror `Value.toBC`.
set_option linter.unusedVariables false in
/-- Proof-only (round m275B, design `reports/bc3-wI-m271.md` cp. 4): **the spine view** of a value,
    the view the node facts compare. It is `Value.toBC` except at the nodes whose content the folded
    spine never enters (`Value.FoldedSpineAlong`, `SpineA_m257I`): a virtual mutable loan keeps its
    loan head and its content is cut (`VML(α₀, α, n, τ_f, τs) ↦ mut_loan α ⊥`); a dead, pinned or
    cyclic mutable borrow (a borrow BC sees as dead) is cut whole (`DMB / PMB / CMB ↦ ⊥`; m271
    cut the current of a dead borrow only, `mut_borrow α p ⊥`: the remaining `[deref]` walk is not
    dominated when WRAP-DR wraps a node whose image is not a mutable borrow); an activated
    reserved loan keeps its re-check layers and its stored current is cut (`ARL(α, p, c, β, f, _)
    ↦ ⌊α res (p|⊥) β f⌋`: the spine continues into the child at the re-check type,
    `Value.aView_m257I`). The cut is the constant `cutTy_m275B` (m271's scratch writes
    `⊥(latestFuture τ_f τs)`: same walks). The stored currents of `CMB` / `ARL` are cut so that the
    End rules writing them from a content's `toBC` (ReorgEnd-MutableBorrow-Cyclic,
    ReorgEnd-ReservedBorrow-Activate) keep the spine views of the nodes above. Its walks are walks
    of `toBC` (`RWalk_m257I.toBC_of_spineView_m275B`). -/
def Value.spineView_m275B : Value → BC.Ty
  | .lit none lv => .lit lv.toBC
  | .lit (some (_, false)) lv => .lit lv.toBC
  | .lit (some (s, true)) lv => .symbolic s lv.toBC
  | .var name _ => .var name
  | .tuple vs => .tuple (vs.map Value.spineView_m275B)
  | .mutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .mutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .mutBorrow _ _ α τ_p_0 τ_p v_c => .mutBorrow α τ_p v_c.spineView_m275B
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c _ => cutTy_m275B
  | .cyclicMutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .cyclicMutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .cyclicMutBorrow _ _ β τ_p_0 τ_p τ_c_0 τ_c _ => cutTy_m275B
  | .pinnedMutBorrow _ _ β _ τ_p τ_c _ => cutTy_m275B
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan (some α) cutTy_m275B
  | .fakeMutLoan α v => .mutLoan α v.spineView_m275B
  | .shrLoan true _ α v => .shrLoan α v.spineView_m275B
  | .shrLoan false _ _ v => v.spineView_m275B
  | .shrBorrow _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow α τ₀ τ _ => .shrBorrow α τ
  | .resBorrow true _ _ α τ_p τs _ β τ_f_0 τ_f =>
      .resBorrow (some α) (latestFuture τ_p τs) β τ_f
  | .resBorrow false _ _ _ τ_p τs _ β τ_f_0 τ_f =>
      .mutBorrow β τ_f (latestFuture τ_p τs)
  | .activatedResBorrow α τ_p β τ_f _ => .resBorrow α τ_p β τ_f
  | .cyclicResBorrow _ _ _ β τ_f_0 τ_f τ_p τs => .mutBorrow β τ_f (latestFuture τ_p τs)
  | .resLoan true _ _ α τ_p v_c _ _ β τ_f τs =>
      .resLoan α τ_p v_c.spineView_m275B β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ true _ β τ_f τs =>
      .mutLoan β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ false _ _ τ_f τs =>
      latestFuture τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f _ => .resLoan α τ_p cutTy_m275B β τ_f
  | .cyclicResLoan true _ _ _ β τ_f τs _ => .mutLoan (some β) (latestFuture τ_f τs)
  | .cyclicResLoan false _ _ _ _ τ_f τs _ => latestFuture τ_f τs
  | .box v => .box v.spineView_m275B
  | .adt Τ n true _ τs vs _ _ _ =>
      .cons Τ n τs (vs.map Value.spineView_m275B)
  | .adt Τ _ false (some (αs, _)) τs _ _ _ _ => .adt Τ αs τs
  | .adt Τ _ false none τs _ _ _ _ => .adt Τ [] τs
  | .bot _ τ => .bot τ
  | .fnPtr f τs τ_fn τ_fn_0 => τ_fn
  | .ifThenElse s b v τ_i_0 τ =>
      if b then .ifThenElse s v.spineView_m275B τ else .ifThenElse s τ v.spineView_m275B

/-- The walks of `⊥`: the empty one only. -/
theorem RWalk_m257I.bot_m275B {A : BC.Ty} {π : List RStep_m257I} {K : List (Option Lifetime)}
    (h : RWalk_m257I (.bot A) π K) : π = [] ∧ K = [] := by
  cases h
  exact ⟨rfl, rfl⟩

/-- **A walk of the spine view is a walk of the BC view** (same path, same kills): the spine view
    only cuts. -/
theorem RWalk_m257I.toBC_of_spineView_m275B :
    ∀ (w : Value) {π : List RStep_m257I} {K : List (Option Lifetime)},
      RWalk_m257I w.spineView_m275B π K → RWalk_m257I w.toBC π K
  | .tuple vs, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | @tuple _ k τ _ _ hk hw =>
          rw [List.getElem?_map] at hk
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hk
          have hvs : sizeOf v < sizeOf vs := List.sizeOf_lt_of_mem (List.mem_of_getElem? hv)
          exact .tuple (by rw [List.getElem?_map, hv]; rfl)
            (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .adt T n true hd τs vs ηs ζ φ, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | @cons _ _ _ _ k υ _ _ hk hw =>
          rw [List.getElem?_map] at hk
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hk
          have hvs : sizeOf v < sizeOf vs := List.sizeOf_lt_of_mem (List.mem_of_getElem? hv)
          exact .cons (by rw [List.getElem?_map, hv]; rfl)
            (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .adt T n false hd τs vs ηs ζ φ, π, K, h => by
      cases hd with
      | none => simpa only [Value.spineView_m275B, Value.toBC] using h
      | some hd =>
          obtain ⟨αs, θ₀⟩ := hd
          simpa only [Value.spineView_m275B, Value.toBC] using h
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | mutBorrow hw => exact .mutBorrow (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o, π, K, h => by
      simp only [Value.spineView_m275B] at h
      obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B h
      exact .nil
  | .virtualMutLoan α₀ α v τ_f τs, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | mutLoan he hw =>
          obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B hw
          exact .mutLoan he .nil
  | .fakeMutLoan α v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | mutLoan he hw => exact .mutLoan he (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .shrLoan vis ℓ α v, π, K, h => by
      cases vis with
      | true =>
          simp only [Value.spineView_m275B] at h
          simp only [Value.toBC]
          cases h with
          | nil => exact .nil
          | shrLoan hw => exact .shrLoan (RWalk_m257I.toBC_of_spineView_m275B v hw)
      | false =>
          simp only [Value.spineView_m275B] at h
          simp only [Value.toBC]
          exact RWalk_m257I.toBC_of_spineView_m275B v h
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs, π, K, h => by
      cases res with
      | true =>
          simp only [Value.spineView_m275B] at h
          simp only [Value.toBC]
          cases h with
          | nil => exact .nil
          | resFut he hw => exact .resFut he hw
          | resCur hw => exact .resCur (RWalk_m257I.toBC_of_spineView_m275B v hw)
      | false =>
          cases vis with
          | true => simpa only [Value.spineView_m275B, Value.toBC] using h
          | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .box v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | box hw => exact .box (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .ifThenElse s b v τ_i_0 τ, π, K, h => by
      cases b with
      | true =>
          simp only [Value.spineView_m275B, if_true] at h
          simp only [Value.toBC, if_true]
          cases h with
          | nil => exact .nil
          | @ite _ c _ _ _ _ hw =>
              cases c with
              | true => exact .ite (RWalk_m257I.toBC_of_spineView_m275B v hw)
              | false => exact .ite hw
      | false =>
          simp only [Value.spineView_m275B, Bool.false_eq_true, if_false] at h
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          cases h with
          | nil => exact .nil
          | @ite _ c _ _ _ _ hw =>
              cases c with
              | true => exact .ite hw
              | false => exact .ite (RWalk_m257I.toBC_of_spineView_m275B v hw)
  | .lit q lv, π, K, h => by
      rcases q with _ | ⟨s, _ | _⟩
      · simpa only [Value.spineView_m275B, Value.toBC] using h
      · simpa only [Value.spineView_m275B, Value.toBC] using h
      · simpa only [Value.spineView_m275B, Value.toBC] using h
  | .var name v, π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .mutLoan vis ℓ α₀ α τ_f τs, π, K, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicMutLoan vis ℓ Α α τ_f τs, π, K, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B h
      exact .nil
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B h
      exact .nil
  | .shrBorrow .., π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .deadShrBorrow .., π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f, π, K, h => by
      cases res with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .activatedResBorrow .., π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicResBorrow .., π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .activatedResLoan α τ_p τ_c β τ_f v, π, K, h => by
      simp only [Value.spineView_m275B] at h
      simp only [Value.toBC]
      cases h with
      | nil => exact .nil
      | resFut he hw => exact .resFut he hw
      | resCur hw =>
          obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B hw
          exact .resCur .nil
  | .cyclicResLoan vis ℓ Α β₀ β τ_f τs v, π, K, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .bot o τ, π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .fnPtr .., π, K, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
termination_by w => sizeOf w
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- **`toBC`-facts transfer to the spine view**: a producer that proves the node fact on the BC
    view proves it on the spine view. -/
theorem TyRef0_m257I.spineView_of_toBC_m275B {w : Value} {τ : BC.Ty}
    (h : TyRef0_m257I w.toBC τ) : TyRef0_m257I w.spineView_m275B τ :=
  fun π K hw => h π K (RWalk_m257I.toBC_of_spineView_m275B w hw)

/-- The type through which a loan-spine step reads a value: a live reservation and an activated
    reserved loan are read at their future (the content of the first is typed by its own current;
    the stored current of the second types no value). -/
def Value.loanView_m257I : Value → BC.Ty
  | .resLoan true _ _ _ _ _ _ _ β τ_f τs => .mutLoan (BC.LftVar.ofOpt β) (latestFuture τ_f τs)
  | .activatedResLoan _ _ _ β τ_f _ => .mutLoan (BC.LftVar.ofOpt β) τ_f
  | v => v.toBC

/-- A live reservation or an activated reserved loan. -/
def Value.IsResNode_m257I : Value → Prop
  | .resLoan true .. => True
  | .activatedResLoan .. => True
  | _ => False

/-- The fact at an activated reserved loan, stored form. Round m275B: it compares the child's SPINE
    view (`Value.spineView_m275B`), no longer its BC view (`reports/bc3-wI-m271.md` cp. 3–4: the
    BC view of a virtual mutable loan written by WRAP-V-TOP through a reservation's future breaks
    the fact; the spine view keeps the loan head only). -/
def Value.ArlOk0_m257I (β : Option Lifetime) (τ_f : BC.Ty) (w : Value) : Prop :=
  TyRef0_m257I w.spineView_m275B (.mutLoan (BC.LftVar.ofOpt β) τ_f) ∨
    (w.IsResNode_m257I ∧ TyRef0_m257I w.loanView_m257I (.mutLoan (BC.LftVar.ofOpt β) τ_f))

/-- The fact at an activated reserved borrow, stored form (the child's spine view, round m275B). -/
def Value.ArbOk0_m257I (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (w : Value) : Prop :=
  TyRef0_m257I w.spineView_m275B (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_p)

/-- `act_realized` on a value, stored form. -/
def Value.ActRealized0_m257I (v : Value) : Prop :=
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResLoan α τ_p τ_c β τ_f c) →
      c.ArlOk0_m257I β τ_f) ∧
  (∀ (Q : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (c : Value), Read v Q (.activatedResBorrow α τ_p β τ_f c) →
      c.ArbOk0_m257I τ_p β τ_f)

/-- **THE CANDIDATE STORED CONJUNCT `act_realized(Ω)`** (final): every binding of every frame;
    no lifetime context, no declaration context. -/
def Env.ActRealized0_m257I (Ω : Env) : Prop :=
  ∀ (b : BC.Binder) (root : Value), (b, root) ∈ Ω.bindings → root.ActRealized0_m257I

/-- Proof-only (round m269A): **the node fact of an activated node `u` for the content `c`**:
    `ArlOk0` at an activated reserved loan, `ArbOk0` at an activated reserved borrow (with `u`'s
    stored types; `u`'s own content is ignored), nothing at any other node. The clause of the
    content-rewriting steps below an activated node (`Env.ExitWrapVStep`,
    `Env.ExitWrapDRStepAct`) is that this fact for the old content gives it for the new one. -/
def Value.ActNodeOk0_m269A : Value → Value → Prop
  | .activatedResLoan _ _ _ β τ_f _, c => c.ArlOk0_m257I β τ_f
  | .activatedResBorrow _ τ_p β τ_f _, c => c.ArbOk0_m257I τ_p β τ_f
  | _, _ => True

/-! ## Node-level lemmas (round m269A) -/

/-- **The node fact of an activated reserved loan under a change of its future type that keeps
    the kills** (`reports/bc3-wC-m261.md`, `Value.ArlOk0_m261C.actLower`). -/
theorem Value.ArlOk0_m257I.retarget_m269A {β : Option Lifetime} {τ_f τ'_f : BC.Ty} {c : Value}
    (h : c.ArlOk0_m257I β τ_f) (hτ : TyRef0_m257I τ_f τ'_f) : c.ArlOk0_m257I β τ'_f := by
  rcases h with h | ⟨hr, h⟩
  · exact .inl (h.trans (TyRef0_m257I.mutLoan_m269A hτ))
  · exact .inr ⟨hr, h.trans (TyRef0_m257I.mutLoan_m269A hτ)⟩

/-- The same at an activated reserved borrow, for its stored promise. -/
theorem Value.ArbOk0_m257I.retarget_m269A {β : Option Lifetime} {τ_p τ'_p τ_f : BC.Ty}
    {c : Value} (h : c.ArbOk0_m257I τ_p β τ_f) (hτ : TyRef0_m257I τ_p τ'_p) :
    c.ArbOk0_m257I τ'_p β τ_f :=
  TyRef0_m257I.trans h (TyRef0_m257I.mutBorrow_m269A hτ)


namespace Value.ActRealized0_m257I

/-- `act_realized` passes to a value read below. -/
theorem of_read_m269A {v w : Value} {P : PathElems} (hr : Read v P w)
    (h : v.ActRealized0_m257I) : w.ActRealized0_m257I :=
  ⟨fun Q α τ_p τ_c β τ_f c hx => h.1 (P ++ Q) α τ_p τ_c β τ_f c (hr.append hx),
    fun Q α τ_p β τ_f c hx => h.2 (P ++ Q) α τ_p β τ_f c (hr.append hx)⟩

/-- `act_realized` from the children and the head. -/
theorem intro_m269A {v : Value}
    (hc : ∀ (e : PathElem) (c : Value), v.childAt e = some c → c.ActRealized0_m257I)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResLoan α τ_p τ_c β τ_f c → c.ArlOk0_m257I β τ_f)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), v = .activatedResBorrow α τ_p β τ_f c → c.ArbOk0_m257I τ_p β τ_f) :
    v.ActRealized0_m257I := by
  constructor
  · intro Q α τ_p τ_c β τ_f c hx
    cases Q with
    | nil => exact ha α τ_p τ_c β τ_f c (Read.det hx (.base rfl rfl)).symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).1 Q' α τ_p τ_c β τ_f c hx'
  · intro Q α τ_p β τ_f c hx
    cases Q with
    | nil => exact hb α τ_p β τ_f c (Read.det hx (.base rfl rfl)).symm
    | cons e Q' =>
        obtain ⟨c₀, hc₀, hx'⟩ := Read.cons_iff.mp hx
        exact (hc e c₀ hc₀).2 Q' α τ_p β τ_f c hx'

/-- A node whose children are values read in a realized value `v`, with no activated head, is
    realized (a wrapper of `v`, a flag flip of `v`, a folded value keeping `v`'s fields). -/
theorem of_reads_m269A {v w : Value} (hR : v.ActRealized0_m257I)
    (hc : ∀ (e : PathElem) (c : Value), w.childAt e = some c → ∃ P, Read v P c)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  intro_m269A (fun e c h => let ⟨_, hP⟩ := hc e c h; hR.of_read_m269A hP)
    (fun α τ_p τ_c β τ_f c h => (ha α τ_p τ_c β τ_f c h).elim)
    (fun α τ_p β τ_f c h => (hb α τ_p β τ_f c h).elim)

/-- An activated reserved loan over a realized child satisfying the node fact. -/
theorem arl_m269A {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (hc : c.ActRealized0_m257I) (hn : c.ArlOk0_m257I β τ_f) :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).ActRealized0_m257I := by
  refine intro_m269A (fun e c' h => ?_) (fun _ _ _ _ _ c' h => ?_) (fun _ _ _ _ _ h => by cases h)
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact h ▸ hc
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  · injection h with h₁ h₂ h₃ h₄ h₅ h₆
    subst h₄ h₅ h₆
    exact hn

/-- The child of a realized activated reserved loan satisfies the node fact. -/
theorem arlOk_m269A {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (h : (Value.activatedResLoan α τ_p τ_c β τ_f c).ActRealized0_m257I) :
    c.ArlOk0_m257I β τ_f :=
  h.1 [] α τ_p τ_c β τ_f c (.base rfl rfl)

/-- The child of a realized activated reserved borrow satisfies the node fact. -/
theorem arbOk_m269A {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (h : (Value.activatedResBorrow α τ_p β τ_f c).ActRealized0_m257I) :
    c.ArbOk0_m257I τ_p β τ_f :=
  h.2 [] α τ_p β τ_f c (.base rfl rfl)

/-- A node with the children of a realized node, and no activated head, is realized. -/
theorem of_sameChildren_m269A {v w : Value} (hR : v.ActRealized0_m257I)
    (hch : ∀ e, w.childAt e = v.childAt e)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  of_reads_m269A hR (fun e c h => ⟨[e], Read.cons_iff.mpr ⟨c, (hch e) ▸ h, .base rfl rfl⟩⟩) ha hb

/-- A wrapper whose only child is a realized value, with no activated head, is realized. -/
theorem of_wrap_m269A {v w : Value} (hR : v.ActRealized0_m257I)
    (hch : ∀ e c, w.childAt e = some c → c = v)
    (ha : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c : Value), w ≠ .activatedResBorrow α τ_p β τ_f c) :
    w.ActRealized0_m257I :=
  of_reads_m269A hR (fun e c h => ⟨[], hch e c h ▸ .base rfl rfl⟩) ha hb

/-- The `⊥`-wrap of a realized value. -/
theorem bot_m269A {N : Value} (A : BC.Ty) (h : N.ActRealized0_m257I) :
    (Value.bot (some N) A).ActRealized0_m257I :=
  of_wrap_m269A h (fun e c hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- A dead mutable borrow retaining a realized value. -/
theorem deadMutBorrow_m269A {N : Value} (β : Option Lifetime) (τ_p₀ τ_p τ_c₀ τ_c : BC.Ty)
    (h : N.ActRealized0_m257I) :
    (Value.deadMutBorrow β τ_p₀ τ_p τ_c₀ τ_c (some N)).ActRealized0_m257I :=
  of_wrap_m269A h (fun e c hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- A dead shared borrow retaining a realized value. -/
theorem deadShrBorrow_m269A {N : Value} (β : Option Lifetime) (τ₀ τ : BC.Ty)
    (h : N.ActRealized0_m257I) :
    (Value.deadShrBorrow β τ₀ τ (some N)).ActRealized0_m257I :=
  of_wrap_m269A h (fun e c hc => by
      cases e with
      | bot => exact (Option.some.inj hc).symm
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- A reserved loan with the content of a realized reserved loan (any flag, any stored data). -/
theorem resLoan_m269A {res res' : Bool} {ℓ ℓ' : LoanId} {α₀ α₀' β₀ β₀' : Lifetime}
    {α α' β β' : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty} {τs τs' : List BC.Ty}
    {vis vis' : Bool} {v_c : Value}
    (h : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ActRealized0_m257I) :
    (Value.resLoan res' ℓ' α₀' α' τ_p' v_c vis' β₀' β' τ_f' τs').ActRealized0_m257I :=
  of_sameChildren_m269A h
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- A shared loan with the content of a realized shared loan (any flag, any stored data). -/
theorem shrLoan_m269A {vis vis' : Bool} {ℓ ℓ' : LoanId} {α α' : Option Lifetime} {w : Value}
    (h : (Value.shrLoan vis ℓ α w).ActRealized0_m257I) :
    (Value.shrLoan vis' ℓ' α' w).ActRealized0_m257I :=
  of_sameChildren_m269A h
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- An ADT value with the fields of a realized ADT value (any header, any stored data). -/
theorem adt_m269A {T T' : String} {n n' : Nat} {c c' : Bool} {hd hd' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime}
    {φ φ' : Bool} (h : (Value.adt T n c hd τs vs ηs ζ φ).ActRealized0_m257I) :
    (Value.adt T' n' c' hd' τs' vs ηs' ζ' φ').ActRealized0_m257I :=
  of_sameChildren_m269A h
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

end Value.ActRealized0_m257I

end BorrowCheck.LLBCA

end
