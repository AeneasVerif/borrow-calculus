module

public import BorrowCheck.BL.Spec.SoundPort
public import BorrowCheck.BL.Spec.NomUnfold

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! BC's `Ty.Moveable` and `Copy` read through `shareIn ι`: two classes of shares, one meaning per judgement, one
    record with a field per rule, and the theorem by induction on BC's derivation. -/

namespace BorrowCheck.BL

open Worlds (dead)

section Notions

variable {W A K B : Type} [Leaf K B]

/-- One step of `Movable`, with `P` for the parts. -/
def Share.MovStep [Worlds W A] (w : W) (P : Share A K B → Prop) : Share A K B → Prop
  | .val _ | .empty _ | .ptr _ _ | .fn _ _ _ => True
  | .tuple σs => ∀ σ ∈ σs, P σ
  | .variant _ alts => ∀ a ∈ alts, ∀ σ ∈ a.2, P σ
  | .ex _ σ => P σ
  | .life _ a σ => dead w a ∧ P σ
  | .nom b kc as σs => ∀ alt ∈ Leaf.unfoldEx b kc as σs, ∀ γs : Fin alt.exCount → A, ∀ σ ∈ alt.inst γs, P σ
  | _ => False

theorem Share.MovStep.mono [Worlds W A] {w v : W} {P Q : Share A K B → Prop} (hPQ : ∀ σ, P σ → Q σ) (hv : w ≤ v) :
    ∀ {σ : Share A K B}, σ.MovStep w P → σ.MovStep v Q
  | .val _, _ | .empty _, _ | .ptr _ _, _ | .fn _ _ _, _ => trivial
  | .tuple _, h => fun σ hσ => hPQ σ (h σ hσ)
  | .variant _ _, h => fun a ha σ hσ => hPQ σ (h a ha σ hσ)
  | .ex _ _, h => hPQ _ h
  | .life _ _ _, h => ⟨Worlds.dead_mono hv h.1, hPQ _ h.2⟩
  | .nom _ _ _ _, h => fun alt halt γs σ hσ => hPQ σ (h alt halt γs σ hσ)
  | .none _, h | .pin _ _, h => h.elim

/-- The ownership of the place is carried by the value read: a value, a pointer, the empty variant, through
    lives that are over, through the unfolding of a declared type. Coinductive: a declared type may contain
    itself without a pointer. -/
def Share.Movable [Worlds W A] (w : W) : Share A K B → Prop :=
  OrderHom.gfp ⟨Share.MovStep w, fun _ _ h _ => Share.MovStep.mono (fun σ hσ => Pi.le_def.1 h σ hσ) le_rfl⟩

/-- One step of `Dup`, with `P` for the parts. -/
def Share.DupStep (P : Share A K B → Prop) : Share A K B → Prop
  | .val _ | .fn _ _ _ => True
  | .ptr b (.life (.read _) _ (.none _)) => Leaf.isRef (K := K) b = true
  | .tuple σs => ∀ σ ∈ σs, P σ
  | .variant _ alts => ∀ a ∈ alts, ∀ σ ∈ a.2, P σ
  | .life .show _ σ => P σ
  | .nom b kc as σs => NomAlt.allZero (Leaf.unfoldEx b kc as σs) = true ∧ ∀ a ∈ Leaf.unfold b kc as σs, ∀ σ ∈ a.2, P σ
  | _ => False

theorem Share.DupStep.mono {P Q : Share A K B → Prop} (hPQ : ∀ σ, P σ → Q σ) :
    ∀ {σ : Share A K B}, σ.DupStep P → σ.DupStep Q
  | .val _, _ | .fn _ _ _, _ => trivial
  | .tuple _, h => fun σ hσ => hPQ σ (h σ hσ)
  | .variant _ _, h => fun a ha σ hσ => hPQ σ (h a ha σ hσ)
  | .nom _ _ _ _, h => ⟨h.1, fun a ha σ hσ => hPQ σ (h.2 a ha σ hσ)⟩
  | .ptr _ (.life (.read _) _ (.none _)), h => h
  | .life .show _ _, h => hPQ _ h
  | .empty _, h | .none _, h | .pin _ _, h | .ex _ _, h | .life .none _ _, h | .life (.edit _ _) _ _, h | .life (.read _) _ _, h => h.elim
  | .ptr _ (.val _), h | .ptr _ (.empty _), h | .ptr _ (.tuple _), h | .ptr _ (.variant _ _), h
  | .ptr _ (.ptr _ _), h | .ptr _ (.none _), h | .ptr _ (.pin _ _), h | .ptr _ (.ex _ _), h
  | .ptr _ (.nom _ _ _ _), h | .ptr _ (.fn _ _ _), h => h.elim
  | .ptr _ (.life .none _ _), h | .ptr _ (.life (.edit _ _) _ _), h | .ptr _ (.life .show _ _), h => h.elim
  | .ptr _ (.life (.read _) _ (.val _)), h | .ptr _ (.life (.read _) _ (.empty _)), h
  | .ptr _ (.life (.read _) _ (.tuple _)), h | .ptr _ (.life (.read _) _ (.variant _ _)), h
  | .ptr _ (.life (.read _) _ (.ptr _ _)), h | .ptr _ (.life (.read _) _ (.life _ _ _)), h
  | .ptr _ (.life (.read _) _ (.pin _ _)), h | .ptr _ (.life (.read _) _ (.ex _ _)), h
  | .ptr _ (.life (.read _) _ (.nom _ _ _ _)), h | .ptr _ (.life (.read _) _ (.fn _ _ _)), h => h.elim

/-- The value read may be duplicated: no owning pointer, shared borrows, through a lender's `show` (the value
    read is the content) and through the unfolding of a declared type; never a hollow `.empty`. Coinductive. -/
def Share.Dup : Share A K B → Prop :=
  OrderHom.gfp ⟨Share.DupStep, fun _ _ h _ => Share.DupStep.mono fun σ hσ => Pi.le_def.1 h σ hσ⟩

namespace Share.Movable
variable [Worlds W A] {w v : W} {σ : Share A K B}

theorem iff : σ.Movable w ↔ σ.MovStep w (Share.Movable w) :=
  Iff.of_eq (congrFun (OrderHom.map_gfp (⟨Share.MovStep w, fun _ _ h _ =>
    Share.MovStep.mono (fun σ => @h σ) le_rfl⟩ : (Share A K B → Prop) →o (Share A K B → Prop))).symm σ)

theorem coind (P : Share A K B → Prop) (h : ∀ σ, P σ → σ.MovStep w P) (hσ : P σ) : σ.Movable w :=
  OrderHom.le_gfp (⟨Share.MovStep w, fun _ _ h _ => Share.MovStep.mono (fun σ hσ => Pi.le_def.1 h σ hσ) le_rfl⟩ :
    (Share A K B → Prop) →o (Share A K B → Prop)) (fun σ => h σ) σ hσ

theorem val (k : K) : (Share.val k : Share A K B).Movable w := iff.2 trivial
theorem empty (L : Layout B) : (Share.empty L : Share A K B).Movable w := iff.2 trivial
theorem ptr (b : B) (σ : Share A K B) : (Share.ptr b σ).Movable w := iff.2 trivial
theorem fn (n : FnNode K) (as : List A) (b : B) : (Share.fn n as b : Share A K B).Movable w := iff.2 trivial
theorem tuple {σs : List (Share A K B)} (h : ∀ σ ∈ σs, σ.Movable w) : (Share.tuple σs).Movable w := iff.2 h
theorem variant {b : B} {alts : List (Nat × List (Share A K B))} (h : ∀ a ∈ alts, ∀ σ ∈ a.2, σ.Movable w) :
    (Share.variant b alts).Movable w := iff.2 h
theorem ex {as : List A} (h : σ.Movable w) : (Share.ex as σ).Movable w := iff.2 h
theorem life {π : Access A K B} {a : A} (ha : dead w a) (h : σ.Movable w) : (Share.life π a σ).Movable w :=
  iff.2 ⟨ha, h⟩

theorem not_none {L : Layout B} : ¬ (Share.none L : Share A K B).Movable w := fun h => iff.1 h

end Share.Movable

namespace Share.Dup
variable {σ : Share A K B}

theorem iff : σ.Dup ↔ σ.DupStep Share.Dup :=
  Iff.of_eq (congrFun (OrderHom.map_gfp (⟨Share.DupStep, fun _ _ h _ => Share.DupStep.mono fun σ hσ => Pi.le_def.1 h σ hσ⟩ :
    (Share A K B → Prop) →o (Share A K B → Prop))).symm σ)

theorem coind (P : Share A K B → Prop) (h : ∀ σ, P σ → σ.DupStep P) (hσ : P σ) : σ.Dup :=
  OrderHom.le_gfp (⟨Share.DupStep, fun _ _ h _ => Share.DupStep.mono fun σ hσ => Pi.le_def.1 h σ hσ⟩ :
    (Share A K B → Prop) →o (Share A K B → Prop)) (fun σ => h σ) σ hσ

theorem val (k : K) : (Share.val k : Share A K B).Dup := iff.2 (by simp [Share.DupStep])
theorem fn (n : FnNode K) (as : List A) (b : B) : (Share.fn n as b : Share A K B).Dup := iff.2 (by simp [Share.DupStep])
theorem tuple {σs : List (Share A K B)} (h : ∀ σ ∈ σs, σ.Dup) : (Share.tuple σs).Dup := iff.2 h
theorem variant {b : B} {alts : List (Nat × List (Share A K B))} (h : ∀ a ∈ alts, ∀ σ ∈ a.2, σ.Dup) :
    (Share.variant b alts).Dup := iff.2 h
theorem reader {b : B} (hk : Leaf.isRef (K := K) b = true) (T : Share A K B) (a : A) (L : Layout B) :
    (Share.ptr b (.life (.read T) a (.none L))).Dup :=
  iff.2 (by simpa [Share.DupStep] using hk)

end Share.Dup

/-- A movable share has no gap now: nothing in it is missing or lent. -/
theorem Share.Movable.complete [Worlds W A] {w : W} {σ : Share A K B} (h : σ.Movable w) :
    σ.complete (Worlds.dead w) := by
  intro g
  induction g with
  | none => exact Share.Movable.not_none h
  | live _ hd => have := (Share.Movable.iff.1 h).1; rw [this] at hd; cases hd
  | liveEdit hd _ => have := (Share.Movable.iff.1 h).1; rw [this] at hd; cases hd
  | dead _ _ ih => exact ih (Share.Movable.iff.1 h).2
  | pin _ _ => exact (Share.Movable.iff.1 h).elim
  | tuple hm _ ih => exact ih ((Share.Movable.iff.1 h) _ hm)
  | variant ha hm _ ih => exact ih ((Share.Movable.iff.1 h) _ ha _ hm)
  | ex _ _ ih => exact ih (Share.Movable.iff.1 h)
  | nom ha hm _ ih => exact ih ((Share.Movable.iff.1 h) _ ha _ _ hm)

mutual
theorem Share.movable_absurdOf [Worlds W A] (w : W) : ∀ L : Layout B, (Share.absurdOf L : Share A K B).Movable w
  | .base _ => .variant (by simp)
  | .ptr b L => .ptr b _
  | .tuple Ls => by
    rw [Share.absurdOf_tuple]
    exact .tuple fun σ hσ => Share.movable_absurdOfs w Ls σ (by simpa using hσ)

theorem Share.movable_absurdOfs [Worlds W A] (w : W) :
    ∀ Ls : List (Layout B), ∀ σ ∈ Ls.map (Share.absurdOf (A := A) (K := K)), σ.Movable w
  | [] => by simp
  | L :: Ls => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨Share.movable_absurdOf w L, Share.movable_absurdOfs w Ls⟩
end

end Notions

theorem movable_symLeaf [Adts] {W A : Type} [Worlds W A] {w : W} (c : BC.Literal.Val) (l : BC.Literal.Ty) :
    (symLeaf c l : Share A FromBC.BCLeaf BC.Shape).Movable w := by
  unfold symLeaf; split
  · exact .val _
  · exact .variant (by simp)

theorem dup_symLeaf [Adts] {A : Type} (c : BC.Literal.Val) (l : BC.Literal.Ty) : (symLeaf c l : Share A FromBC.BCLeaf BC.Shape).Dup := by
  unfold symLeaf; split
  · exact .val _
  · exact .variant (by simp)

namespace Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share

variable [Adts]

section Meanings

variable (W A : Type) [Worlds W A]

/-- The type variables that may be moved are read as movable shares. -/
def Moves (Δ : TyVarCtx) (T : TyArgs A) (w : W) : Prop := ∀ a, TyVarMove Δ a → (T.ty a).Movable w

/-- The type variables that may be copied are read as duplicable shares. -/
def Copies (Δ : TyVarCtx) (T : TyArgs A) : Prop := ∀ a, TyVarCopy Δ a → (T.ty a).Dup

/-- The meaning of `Ty.Moveable`: a movable share wherever the empty lifetime is over. -/
def MoveSem (Δ : TyVarCtx) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), Moves W A Δ ι.args w → dead w (ι.lft Option.none) → (shareIn ι τ).Movable w

/-- The meaning of `Copy` on a formed type: the copy is read where the original is, and duplicable. -/
def CopySem (D : DeclCtx) (Δ : TyVarCtx) (τ τ' : Ty) : Prop :=
  τ.Formed D → ∀ (ι : Interp A) (w : W), Copies A Δ ι.args → w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧ (shareIn ι τ').Dup

end Meanings

section Laws

variable (W A : Type) [Worlds W A] (D : DeclCtx) (Δ : TyVarCtx)

/-- One field per rule of `Ty.Moveable`. -/
structure MoveableLaws : Prop where
  lit : ∀ {v : Ty} {τ_lit : Literal.Ty}, v = .lit τ_lit → MoveSem W A Δ v
  var : ∀ {v : Ty} {a : String}, v = .var a → TyVarMove Δ a → MoveSem W A Δ v
  mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}, v = .mutBorrow α τ_p τ_c → MoveSem W A Δ v
  shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .shrBorrow α τ → MoveSem W A Δ v
  resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}, v = .resBorrow α τ_p β τ_f → MoveSem W A Δ v
  box : ∀ {v τ : Ty}, v = .box τ → MoveSem W A Δ v
  bot : ∀ {v τ : Ty}, v = .bot τ → MoveSem W A Δ v
  fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}, v = .fnPtr n C τs τ → MoveSem W A Δ v
  tuple : ∀ {v : Ty} {τs : List Ty}, v = .tuple τs → (∀ i (hi : i < τs.length), MoveSem W A Δ τs[i]) → MoveSem W A Δ v
  adt : ∀ {v : Ty} {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List (Option Lifetime)} {τs : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.move = some C → τs.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), C[j]? = some true → MoveSem W A Δ τs[j]) → MoveSem W A Δ v
  cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty}, v = .cons T n τs υs → (∀ k (hk : k < υs.length), MoveSem W A Δ υs[k]) → MoveSem W A Δ v
  mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .mutLoan α τ → LftVar.ofOpt α = Option.none → MoveSem W A Δ τ → MoveSem W A Δ v
  shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .shrLoan α τ → LftVar.ofOpt α = Option.none → MoveSem W A Δ τ → MoveSem W A Δ v
  resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, v = .resLoan α τ_p τ_c β τ_f → LftVar.ofOpt α = Option.none → LftVar.ofOpt β = Option.none → MoveSem W A Δ τ_f → MoveSem W A Δ v
  symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v = .symbolic s τ_lit → MoveSem W A Δ v
  ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty}, v = .ifThenElse s τ₀ τ₁ → MoveSem W A Δ τ₀ → MoveSem W A Δ τ₁ → MoveSem W A Δ v
  variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}, v = .variants T τs V → (∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), MoveSem W A Δ υs[k]) → MoveSem W A Δ v

/-- One field per rule of `Copy`. -/
structure CopyLaws : Prop where
  lit : ∀ {v v' : Ty} {τ_lit : Literal.Ty}, v = .lit τ_lit → v' = .lit τ_lit → CopySem W A D Δ v v'
  var : ∀ {v v' : Ty} {a : String}, v = .var a → v' = .var a → TyVarCopy Δ a → CopySem W A D Δ v v'
  shrBorrow : ∀ {v v' : Ty} {α : Lifetime} {τ : Ty}, v = .shrBorrow (some α) τ → v' = .shrBorrow (some α) τ → CopySem W A D Δ v v'
  tuple : ∀ {v v' : Ty} {τs τs' : List Ty}, v = .tuple τs → v' = .tuple τs' → (hlen : τs.length = τs'.length) → (∀ i (hi : i < τs.length), CopySem W A D Δ τs[i] τs'[i]) → CopySem W A D Δ v v'
  shrLoan : ∀ {v v' : Ty} {α : Option Lifetime} {τ : Ty}, v = .shrLoan α τ → CopySem W A D Δ τ v' → CopySem W A D Δ v v'
  symbolic : ∀ {v v' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v = .symbolic s τ_lit → v' = .symbolic s τ_lit → CopySem W A D Δ v v'
  ifThenElse : ∀ {v v' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}, v = .ifThenElse s τ₀ τ₁ → v' = .ifThenElse s τ'₀ τ'₁ → CopySem W A D Δ τ₀ τ'₀ → CopySem W A D Δ τ₁ τ'₁ → CopySem W A D Δ v v'
  fnPtr : ∀ {v v' : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}, v = .fnPtr n C τs τ → v' = .fnPtr n C τs τ → CopySem W A D Δ v v'
  adt : ∀ {v v' : Ty} {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List Lifetime} {τs : List Ty}, v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs → v' = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.copy = some C → τs.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) → CopySem W A D Δ v v'
  cons : ∀ {v v' : Ty} {T : String} {n : Nat} {τs υs υs' : List Ty}, v = .cons T n τs υs → v' = .cons T n τs υs' → (hlen : υs.length = υs'.length) → (∀ k (hk : k < υs.length), CopySem W A D Δ υs[k] υs'[k]) → CopySem W A D Δ v v'
  variants : ∀ {v v' : Ty} {T : String} {τs : List Ty} {V V' : List (Option (List Ty))}, v = .variants T τs V → v' = .variants T τs V' → V.length = V'.length → (∀ n, Variants.lookup V n = Option.none ↔ Variants.lookup V' n = Option.none) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → υs.length = υs'.length) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → ∀ k (hk : k < υs.length) (hk' : k < υs'.length), CopySem W A D Δ υs[k] υs'[k]) → CopySem W A D Δ v v'

end Laws

variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx}

theorem moveable_sound (L : MoveableLaws W A D Δ) {τ : Ty} (h : Ty.Moveable D Δ τ) : MoveSem W A Δ τ := by
  induction h with
  | lit e => exact L.lit e
  | var e h => exact L.var e h
  | mutBorrow e => exact L.mutBorrow e
  | shrBorrow e => exact L.shrBorrow e
  | resBorrow e => exact L.resBorrow e
  | box e => exact L.box e
  | bot e => exact L.bot e
  | fnPtr e => exact L.fnPtr e
  | tuple e _ ih => exact L.tuple e ih
  | adt e hd hm hl _ ih => exact L.adt e hd hm hl ih
  | cons e _ ih => exact L.cons e ih
  | mutLoan e hα _ ih => exact L.mutLoan e hα ih
  | shrLoan e hα _ ih => exact L.shrLoan e hα ih
  | resLoan e hα hβ _ ih => exact L.resLoan e hα hβ ih
  | symbolic e => exact L.symbolic e
  | ifThenElse e _ _ ih₀ ih₁ => exact L.ifThenElse e ih₀ ih₁
  | variants e _ ih => exact L.variants e ih

theorem copy_sound (L : CopyLaws W A D Δ) {τ τ' : Ty} (h : Copy D Δ τ τ') : CopySem W A D Δ τ τ' := by
  induction h with
  | lit e e' => exact L.lit e e'
  | var e e' h => exact L.var e e' h
  | shrBorrow e e' => exact L.shrBorrow e e'
  | tuple e e' hlen _ ih => exact L.tuple e e' hlen ih
  | shrLoan e _ ih => exact L.shrLoan e ih
  | symbolic e e' => exact L.symbolic e e'
  | ifThenElse e e' _ _ ih₀ ih₁ => exact L.ifThenElse e e' ih₀ ih₁
  | fnPtr e e' => exact L.fnPtr e e'
  | adt e e' hd hc hl h => exact L.adt e e' hd hc hl h
  | cons e e' hlen _ ih => exact L.cons e e' hlen ih
  | variants e e' hlenV hnone hlenυ _ ih => exact L.variants e e' hlenV hnone hlenυ ih

section Fields

theorem copies_raw {ι : Interp A} : Copies A Δ ι.raw.args := fun _ _ => .variant (by simp)

theorem CopySem.shape_eq {τ τ' : Ty} (h : CopySem W A D Δ τ τ') (hf : τ.Formed D) (ι : Interp A) (w : W) :
    τ.shape = τ'.shape := by
  have := shapeOf_of_leR (h hf ι.raw w copies_raw).1
  rwa [Interp.shapeOf_raw, Interp.shapeOf_raw] at this

theorem ofOpt_eq_none {α : Option Lifetime} (h : LftVar.ofOpt α = Option.none) : α = Option.none := by
  cases α
  · rfl
  · simp [LftVar.ofOpt] at h

section Decl

variable {ι : Interp A}

theorem lt_of_mem_ctor_types {T_d : TypeDecl} {n : Nat} {υ : Ty} (hυ : υ ∈ (T_d.ctor n).types) :
    n < T_d.constructors.length := by
  simp only [TypeDecl.ctor] at hυ
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hυ; simp [Constructor.types] at hυ
  | some C => exact (List.getElem?_eq_some_iff.1 hn).1

theorem mem_unfold_shareIn_adt [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
    (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {a : Nat × List (Share A BCLeaf Shape)} {σ : Share A BCLeaf Shape}
    (ha : a ∈ Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs))
      (ι.lft Option.none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))
    (hσ : σ ∈ a.2) :
    ∃ n, ∃ υ ∈ (T_d.ctor n).types, σ = shareIn (ι.subst (T_d.substParams αs τs)) υ := by
  rw [unfold_shareIn_adt hd αs τs hz, declAlts_eq hD hd hlen] at ha
  unfold instAlts at ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  have hn' : n < T_d.constructors.length := by simpa using hn
  have hc : T_d.constructors[n] = T_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  simp only [List.getElem_mapIdx, hc, List.mem_map] at hσ
  obtain ⟨υ, hυ, rfl⟩ := hσ
  exact ⟨n, υ, hυ, shareIn_subst_wf (hD.ctor_wellFormed hd n hυ)⟩

theorem mem_unfoldEx_shareIn_adt [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
    {alt : NomAlt A BCLeaf Shape} {γs : Fin alt.exCount → A} {σ : Share A BCLeaf Shape}
    (ha : alt ∈ Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs))
      (ι.lft Option.none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))
    (hσ : σ ∈ alt.inst γs) :
    ∃ (n : Nat) (γs' : Fin (T_d.ctor n).exists.length → A), ∃ υ ∈ (T_d.ctor n).types,
      σ = shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs γs') υ := by
  rw [unfoldEx_shareIn_adt hd] at ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  have hn' : n < T_d.constructors.length := by simpa [declAltsEx] using hn
  have hc : T_d.constructors[n] = T_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  have heq := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
    (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hn'
  have hmem : ∀ (alt' : NomAlt A BCLeaf Shape) (e : alt' = (declAltsEx T_d (τs.map ι.shapeOf) (ι.argSks τs)
      (ι.lft none) (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))[n]'hn)
      (γs : Fin alt'.exCount → A), σ ∈ alt'.inst γs →
      ∃ (γs' : Fin (T_d.ctor n).exists.length → A), ∃ υ ∈ (T_d.ctor n).types,
        σ = shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs γs') υ := by
    intro alt' e γs hmem'
    rw [heq] at e; subst e
    rw [declAltsEx_inst T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
      (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hn' γs] at hmem'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hmem'
    have hC : ∀ (C : Constructor) (eC : C = T_d.ctor n) (γs : Fin C.exists.length → A) (hυ' : υ ∈ C.types),
        ∃ (γs' : Fin (T_d.ctor n).exists.length → A), ∃ υ' ∈ (T_d.ctor n).types,
          shareR (declLftExists T_d C (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
              ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs))) γs)
            (declShp T_d (τs.map ι.shapeOf)) (declCk T_d (ι.argSks τs))
            (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
            (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ =
            shareIn (declInterpExists ι T_d (T_d.ctor n) αs τs γs') υ' := by
      rintro C rfl γs hυ'
      exact ⟨γs, υ, hυ', declFieldExists_interp hD hd hlen γs hυ'⟩
    exact hC T_d.constructors[n] hc γs hυ
  obtain ⟨γs', υ, hυ, hσ⟩ := hmem _ rfl γs hσ
  exact ⟨n, γs', υ, hυ, hσ⟩

theorem substParams_tyVars_name {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs : List (Option Lifetime)} {τs : List Ty} {i : Nat} (hi : i < T_d.typeVars.length) (hiτ : i < τs.length) :
    (T_d.substParams αs τs).tyVars T_d.typeVars[i].name = τs[i] := by
  have h : (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = T_d.typeVars[i].name)) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simpa using hi, by simp, fun j hj => ?_⟩
    simp only [List.getElem_map, decide_eq_true_eq]
    intro e
    have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := i) (hi := by simp; omega) (hj := by simpa using hi)).1
      (by simpa using e)
    omega
  simp only [TypeDecl.substParams, Subst.ofParams]
  rw [h]
  simp [List.getElem?_eq_getElem hiτ]

theorem tyVarMove_ctxMove {T_d : TypeDecl} {C : List Bool} (hC : T_d.move = some C) {a : String}
    (h : TyVarMove T_d.tyVarCtxMove a) :
    ∃ i, ∃ hi : i < T_d.typeVars.length, C[i]? = some true ∧ T_d.typeVars[i].name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtxMove, TypeDecl.tyVarCtx, Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, _, e⟩ | ⟨i, hi, C', hC', hi', e⟩
  · simp at e
  · rw [hC] at hC'
    cases hC'
    exact ⟨i, hi, hi', by simp at e; exact e.symm⟩

theorem tyVarCopy_ctxCopy {T_d : TypeDecl} {C : List Bool} (hC : T_d.copy = some C) {a : String}
    (h : TyVarCopy T_d.tyVarCtxCopy a) :
    ∃ i, ∃ hi : i < T_d.typeVars.length, C[i]? = some true ∧ T_d.typeVars[i].name = a := by
  simp only [TyVarCopy, TypeDecl.tyVarCtxCopy, TypeDecl.tyVarCtx, Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, _, e⟩ | ⟨i, hi, C', hC', hi', e⟩
  · simp at e
  · rw [hC] at hC'
    cases hC'
    exact ⟨i, hi, hi', by simp at e; exact e.symm⟩

variable (D) in
/-- The shares the coinduction for `Movable` keeps: movable ones, those of moveable types whose movable
    variables are kept, and lives over them that are over. -/
inductive MovP (w : W) : Share A BCLeaf Shape → Prop
  | base {σ : Share A BCLeaf Shape} : σ.Movable w → MovP w σ
  | ty {Δ : TyVarCtx} {ι : Interp A} {τ : Ty} : Ty.Moveable D Δ τ → (∀ a, TyVarMove Δ a → MovP w (ι.args.ty a)) →
      dead w (ι.lft Option.none) → MovP w (shareIn ι τ)
  | life {π : Access A BCLeaf Shape} {a : A} {σ : Share A BCLeaf Shape} : dead w a → MovP w σ →
      MovP w (.life π a σ)

theorem movStep_adt [AdtsDecls D] (hD : D.WellFormed) {w : W} {P : Share A BCLeaf Shape → Prop}
    (hP : ∀ {Δ : TyVarCtx} {ι : Interp A} {τ : Ty}, Ty.Moveable D Δ τ → (∀ a, TyVarMove Δ a → P (ι.args.ty a)) →
      dead w (ι.lft Option.none) → P (shareIn ι τ))
    {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hC : T_d.move = some C) (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < τs.length), C[j]? = some true → P (shareIn ι τs[j])) (hn : dead w (ι.lft Option.none)) :
    (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).MovStep w P := by
  rw [shareIn_adt']
  intro alt ha γs σ hσ
  obtain ⟨n, γs', υ, hυ, rfl⟩ := mem_unfoldEx_shareIn_adt hD hd hlen ha hσ
  have hwf := hD.typeDecl hd
  refine hP (Δ := T_d.tyVarCtxMove) ?_ (fun x hx => ?_) (by simpa [declLftExists] using hn)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    rw [Constructor.getElem_types]
    exact hwf.2.2.2.1 C hC n (lt_of_mem_ctor_types hυ) k (by simpa [Constructor.length_types] using hk)
  · obtain ⟨i, hi, hCi, rfl⟩ := tyVarMove_ctxMove hC hx
    rw [declInterpExists_args, Interp.subst_ty, substParams_tyVars_name (hD.lookup_nodup hd).2 hi (hlen ▸ hi)]
    exact hargs i (hlen ▸ hi) hCi

theorem movStep_of_movable {w : W} {P : Share A BCLeaf Shape → Prop} (hP : ∀ σ, σ.Movable w → P σ)
    {σ : Share A BCLeaf Shape} (h : σ.Movable w) : σ.MovStep w P :=
  Share.MovStep.mono hP le_rfl (Share.Movable.iff.1 h)

theorem movStep_of_movP [AdtsDecls D] (hD : D.WellFormed)
    {w : W} {σ : Share A BCLeaf Shape} (h : MovP D w σ) : σ.MovStep w (MovP D w) := by
  induction h with
  | base h => exact movStep_of_movable (fun _ => .base) h
  | life ha _ _ => exact ⟨ha, by assumption⟩
  | @ty Δ' ι τ hτ hargs hn ih =>
    induction hτ with
    | lit e => subst e; rw [shareIn_lit]; trivial
    | var e h => subst e; rw [shareIn_var]; exact ih _ h
    | mutBorrow e => subst e; rw [shareIn_mutBorrow]; trivial
    | shrBorrow e => subst e; rw [shareIn_shrBorrow']; trivial
    | resBorrow e => subst e; rw [shareIn_resBorrow]; trivial
    | box e => subst e; rw [shareIn_box]; trivial
    | bot e => subst e; rw [shareIn_bot]; trivial
    | fnPtr e => subst e; rw [shareIn_fnPtr']; trivial
    | tuple e hs _ =>
      subst e
      rw [shareIn_tuple]
      intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .ty (hs i hi) hargs hn
    | adt e hd hC hl hs _ =>
      subst e
      exact movStep_adt hD (fun h₁ h₂ h₃ => .ty h₁ h₂ h₃) hd hC hl (fun j hj hc => .ty (hs j hj hc) hargs hn) hn
    | cons e hs _ =>
      subst e
      rw [shareIn_cons]
      intro a ha σ hσ
      rw [List.mem_singleton] at ha
      subst ha
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .ty (hs i hi) hargs hn
    | mutLoan e hα hτ' _ =>
      subst e
      obtain rfl := ofOpt_eq_none hα
      rw [shareIn_mutLoan]
      exact ⟨hn, .ty hτ' hargs hn⟩
    | shrLoan e hα hτ' _ =>
      subst e
      obtain rfl := ofOpt_eq_none hα
      rw [shareIn_shrLoan']
      exact ⟨hn, .ty hτ' hargs hn⟩
    | @resLoan _ α β τ_p τ_c τ_f e hα hβ hf _ =>
      subst e
      obtain rfl := ofOpt_eq_none hα
      obtain rfl := ofOpt_eq_none hβ
      by_cases he : τ_c.shape = τ_f.shape
      · rw [shareIn_resLoan he]
        exact ⟨hn, .life hn (.ty hf hargs hn)⟩
      · rw [shareIn_resLoan_ne he]
        exact movStep_of_movable (fun _ => .base) (movable_absurdOf w _)
    | symbolic e => subst e; rw [shareIn_symbolic]; exact movStep_of_movable (fun _ => .base) (movable_symLeaf _ _)
    | ifThenElse e _ _ ih₀ ih₁ =>
      subst e
      rw [shareIn_ifThenElse]
      split
      · split
        · exact ih₀
        · exact ih₁
      · trivial
    | variants e hs _ =>
      subst e
      rw [shareIn_variants]
      intro a ha σ hσ
      obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
      rw [heq] at hσ
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact .ty (hs a.1 υs hlu k hk) hargs hn

/-- `MoveableLaws.adt`, for recursive declarations too. -/
theorem moveable_adt [AdtsDecls D] (hD : D.WellFormed) :
    ∀ {v : Ty} {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.move = some C → τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → MoveSem W A Δ τs[j]) → MoveSem W A Δ v := by
  rintro v T T_d C αs τs rfl hd hC hl hs ι w hm hn
  refine Share.Movable.coind (fun σ => MovP D w σ ∨ σ = shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) ?_ (.inr rfl)
  rintro σ (h | rfl)
  · exact Share.MovStep.mono (fun _ => .inl) le_rfl (movStep_of_movP hD h)
  · exact Share.MovStep.mono (fun _ => .inl) le_rfl
      (movStep_adt hD (fun h₁ h₂ h₃ => .ty h₁ h₂ h₃) hd hC hl (fun j hj hc => .base (hs j hj hc ι w hm hn)) hn)

variable (D) in
/-- The shares the coinduction for `Dup` keeps: duplicable ones and those of formed copyable types whose
    copyable variables are kept. -/
inductive DupP : Share A BCLeaf Shape → Prop
  | base {σ : Share A BCLeaf Shape} : σ.Dup → DupP σ
  | ty {Δ : TyVarCtx} {ι : Interp A} {τ : Ty} : Copyable D Δ τ → τ.Formed D →
      (∀ a, TyVarCopy Δ a → DupP (ι.args.ty a)) → DupP (shareIn ι τ)

theorem dupStep_of_dup {P : Share A BCLeaf Shape → Prop} (hP : ∀ σ, σ.Dup → P σ)
    {σ : Share A BCLeaf Shape} (h : σ.Dup) : σ.DupStep P :=
  Share.DupStep.mono hP (Share.Dup.iff.1 h)

theorem dupStep_adt [AdtsDecls D] (hD : D.WellFormed) {P : Share A BCLeaf Shape → Prop}
    (hP : ∀ {Δ : TyVarCtx} {ι : Interp A} {τ : Ty}, Copyable D Δ τ → τ.Formed D →
      (∀ a, TyVarCopy Δ a → P (ι.args.ty a)) → P (shareIn ι τ))
    {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hC : T_d.copy = some C) (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < τs.length), C[j]? = some true → P (shareIn ι τs[j])) :
    (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).DupStep P := by
  have hwf := hD.typeDecl hd
  have hz : ∀ ctor ∈ T_d.constructors, ctor.exists = [] := by
    intro ctor hctor
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hctor
    have h0 := (hwf.2.2.2.2.1 C hC n hn).1
    simpa [TypeDecl.ctorExists, TypeDecl.ctor, List.getElem?_eq_getElem hn] using h0
  rw [shareIn_adt']
  refine ⟨by rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz, ?_⟩
  intro a ha σ hσ
  obtain ⟨n, υ, hυ, rfl⟩ := mem_unfold_shareIn_adt hD hd hlen hz ha hσ
  refine hP (Δ := T_d.tyVarCtxCopy) ?_ (hD.ctor_formed hd n υ hυ) (fun x hx => ?_)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    rw [Constructor.getElem_types]
    exact (hwf.2.2.2.2.1 C hC n (lt_of_mem_ctor_types hυ)).2 k (by simpa [Constructor.length_types] using hk)
  · obtain ⟨i, hi, hCi, rfl⟩ := tyVarCopy_ctxCopy hC hx
    rw [Interp.subst_ty, substParams_tyVars_name (hD.lookup_nodup hd).2 hi (hlen ▸ hi)]
    exact hargs i (hlen ▸ hi) hCi

theorem dupStep_of_dupP [AdtsDecls D] (hD : D.WellFormed)
    {σ : Share A BCLeaf Shape} (h : DupP D σ) : σ.DupStep (DupP D) := by
  induction h with
  | base h => exact dupStep_of_dup (fun _ => .base) h
  | @ty Δ' ι τ hτ hf hargs ih =>
    induction hτ with
    | lit e => subst e; rw [shareIn_lit]; trivial
    | var e h => subst e; rw [shareIn_var]; exact ih _ h
    | shrBorrow e => subst e; rw [shareIn_shrBorrow']; exact dupStep_of_dup (fun _ => .base) (.reader rfl _ _ _)
    | shrLoan e hτ' _ => subst e; rw [shareIn_shrLoan']; exact .ty hτ' ((Ty.Formed.shrLoan_iff ..).1 hf) hargs
    | tuple e hs _ =>
      subst e
      rw [shareIn_tuple]
      intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .ty (hs i hi) ((Ty.Formed.tuple_iff _).1 hf _ hτ) hargs
    | symbolic e => subst e; rw [shareIn_symbolic]; exact dupStep_of_dup (fun _ => .base) (dup_symLeaf _ _)
    | ifThenElse e _ _ ih₀ ih₁ =>
      subst e
      obtain ⟨hf₀, hf₁, he⟩ := (Ty.Formed.ifThenElse_iff ..).1 hf
      rw [shareIn_ifThenElse, ite_eq_left he]
      split
      · exact ih₀ hf₀
      · exact ih₁ hf₁
    | fnPtr e => subst e; rw [shareIn_fnPtr']; trivial
    | adt e hd hC hl hs _ =>
      subst e
      exact dupStep_adt hD (fun h₁ h₂ h₃ => .ty h₁ h₂ h₃) hd hC hl
        (fun j hj hc => .ty (hs j hj hc) (((Ty.Formed.adt_iff ..).1 hf).2 _ (List.getElem_mem _)) hargs)
    | cons e hs _ =>
      subst e
      rw [shareIn_cons]
      intro a ha σ hσ
      rw [List.mem_singleton] at ha
      subst ha
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .ty (hs i hi) (((Ty.Formed.cons_iff ..).1 hf).2 _ hτ) hargs
    | variants e hs _ =>
      subst e
      rw [shareIn_variants]
      intro a ha σ hσ
      obtain ⟨υs, hn, heq⟩ := mem_shareVariants_iff.mp ha
      rw [heq] at hσ
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact .ty (hs a.1 υs hn k hk) (((Ty.Formed.variants_iff ..).1 hf).2 υs (Variants.lookup_mem hn) _ hυ) hargs

/-- `CopyLaws.adt`, for recursive declarations too. -/
theorem copy_adt [AdtsDecls D] (hD : D.WellFormed) :
    ∀ {v v' : Ty} {T : String} {T_d : TypeDecl} {C : List Bool} {αs : List Lifetime} {τs : List Ty},
      v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs → v' = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d → T_d.copy = some C → τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) → CopySem W A D Δ v v' := by
  rintro v v' T T_d C αs τs rfl rfl hd hC hl hs hf ι w hc
  refine ⟨leR_refl _ _, Share.Dup.coind (fun σ => DupP D σ ∨ σ = shareIn ι (.adt T _ τs)) ?_ (.inr rfl)⟩
  rintro σ (h | rfl)
  · exact Share.DupStep.mono (fun _ => .inl) (dupStep_of_dupP hD h)
  · exact Share.DupStep.mono (fun _ => .inl)
      (dupStep_adt hD (fun h₁ h₂ h₃ => .ty h₁ h₂ h₃) hd hC hl (fun j hj hcj => .ty (hs j hj hcj)
        (((Ty.Formed.adt_iff ..).1 hf).2 _ (List.getElem_mem _)) fun a ha => .base (hc a ha)))

end Decl

theorem MoveableLaws.of_wf [AdtsDecls D] (hD : D.WellFormed) : MoveableLaws W A D Δ where
  lit := by rintro v l rfl ι w - -; rw [shareIn_lit]; exact .val _
  var := by rintro v a rfl h ι w hm -; rw [shareIn_var]; exact hm a h
  mutBorrow := by rintro v α τ_p τ_c rfl ι w - -; rw [shareIn_mutBorrow]; exact .ptr _ _
  shrBorrow := by rintro v α τ rfl ι w - -; rw [shareIn_shrBorrow']; exact .ptr _ _
  resBorrow := by rintro v α β τ_p τ_f rfl ι w - -; rw [shareIn_resBorrow]; exact .ptr _ _
  box := by rintro v τ rfl ι w - -; rw [shareIn_box]; exact .ptr _ _
  bot := by rintro v τ rfl ι w - -; rw [shareIn_bot]; exact .empty _
  fnPtr := by rintro v n C τs τ rfl ι w - -; rw [shareIn_fnPtr']; exact .fn _ _ _
  tuple := by
    rintro v τs rfl ih ι w hm hn
    rw [shareIn_tuple]
    refine .tuple fun σ hσ => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi ι w hm hn
  adt := moveable_adt hD
  cons := by
    rintro v T n τs υs rfl ih ι w hm hn
    rw [shareIn_cons]
    refine .variant fun a ha σ hσ => ?_
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi ι w hm hn
  mutLoan := by
    rintro v α τ rfl hα h ι w hm hn
    obtain rfl := ofOpt_eq_none hα
    rw [shareIn_mutLoan]
    exact .life hn (h ι w hm hn)
  shrLoan := by
    rintro v α τ rfl hα h ι w hm hn
    obtain rfl := ofOpt_eq_none hα
    rw [shareIn_shrLoan']
    exact .life hn (h ι w hm hn)
  resLoan := by
    rintro v α β τ_p τ_c τ_f rfl hα hβ h ι w hm hn
    obtain rfl := ofOpt_eq_none hα
    obtain rfl := ofOpt_eq_none hβ
    by_cases he : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan he]
      exact .life hn (.life hn (h ι w hm hn))
    · rw [shareIn_resLoan_ne he]
      exact movable_absurdOf w _
  symbolic := by rintro v s l rfl ι w - -; rw [shareIn_symbolic]; exact BorrowCheck.BL.movable_symLeaf _ _
  ifThenElse := by
    rintro v s τ₀ τ₁ rfl h₀ h₁ ι w hm hn
    rw [shareIn_ifThenElse]
    split
    · split
      · exact h₀ ι w hm hn
      · exact h₁ ι w hm hn
    · exact .empty _
  variants := by
    rintro v T τs V rfl ih ι w hm hn
    rw [shareIn_variants]
    refine .variant fun a ha σ hσ => ?_
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    rw [heq] at hσ
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact ih a.1 υs hlu k hk ι w hm hn

theorem CopyLaws.of_wf [AdtsDecls D] (hD : D.WellFormed) : CopyLaws W A D Δ where
  lit := by rintro v v' l rfl rfl - ι w -; rw [shareIn_lit]; exact ⟨leR_refl _ _, .val _⟩
  var := by rintro v v' a rfl rfl h - ι w hc; rw [shareIn_var]; exact ⟨leR_refl _ _, hc a h⟩
  shrBorrow := by
    rintro v v' α τ rfl rfl - ι w -
    rw [shareIn_shrBorrow']
    exact ⟨leR_refl _ _, .reader rfl _ _ _⟩
  tuple := by
    rintro v v' τs τs' rfl rfl hlen h hf ι w hc
    have hf' := fun i (hi : i < τs.length) => (Ty.Formed.tuple_iff _).1 hf _ (List.getElem_mem hi)
    simp only [shareIn_tuple]
    refine ⟨leR_tuple (forall₂_of_getElem (by simpa using hlen) fun i h₁ h₂ => by
      simpa using (h i (by simpa using h₁) (hf' i (by simpa using h₁)) ι w hc).1), .tuple fun σ hσ => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact (h i (by omega) (hf' i (by omega)) ι w hc).2
  shrLoan := by
    rintro v v' α τ rfl h hf ι w hc
    have hf' := (Ty.Formed.shrLoan_iff ..).1 hf
    rw [shareIn_shrLoan']
    exact ⟨leR_trans show_leR (h hf' ι w hc).1, (h hf' ι w hc).2⟩
  symbolic := by
    rintro v v' s l rfl rfl - ι w -
    rw [shareIn_symbolic]
    exact ⟨leR_refl _ _, BorrowCheck.BL.dup_symLeaf _ _⟩
  ifThenElse := by
    rintro v v' τ₀ τ₁ τ'₀ τ'₁ s rfl rfl h₀ h₁ hf ι w hc
    obtain ⟨hf₀, hf₁, he⟩ := (Ty.Formed.ifThenElse_iff ..).1 hf
    rw [shareIn_ifThenElse, shareIn_ifThenElse, ite_eq_left he,
      ite_eq_left ((h₀.shape_eq hf₀ ι w).symm.trans (he.trans (h₁.shape_eq hf₁ ι w)))]
    split
    · exact h₀ hf₀ ι w hc
    · exact h₁ hf₁ ι w hc
  fnPtr := by rintro v v' n C τs τ rfl rfl - ι w -; rw [shareIn_fnPtr']; exact ⟨leR_refl _ _, .fn _ _ _⟩
  adt := copy_adt hD
  cons := by
    rintro v v' T n τs υs υs' rfl rfl hlen h hf ι w hc
    have hf' := fun k (hk : k < υs.length) => ((Ty.Formed.cons_iff ..).1 hf).2 _ (List.getElem_mem hk)
    simp only [shareIn_cons]
    refine ⟨leR_con (forall₂_of_getElem (by simpa using hlen) fun i h₁ h₂ => by
      simpa using (h i (by simpa using h₁) (hf' i (by simpa using h₁)) ι w hc).1), .variant fun a ha σ hσ => ?_⟩
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact (h i (by omega) (hf' i (by omega)) ι w hc).2
  variants := by
    rintro v v' T τs V V' rfl rfl hlenV hnone hlenυ h hf ι w hc
    have hfV := ((Ty.Formed.variants_iff ..).1 hf).2
    simp only [shareIn_variants]
    refine ⟨variant_leR_variant fun a ha => ?_, .variant fun a ha σ hσ => ?_⟩
    · obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
      have hne : Variants.lookup V' a.1 ≠ Option.none := fun h0 => by
        rw [(hnone a.1).mpr h0] at hlu; cases hlu
      obtain ⟨υs', hlu'⟩ := Option.ne_none_iff_exists'.mp hne
      refine ⟨(a.1, υs'.map (shareIn ι)), mem_shareVariants_iff.mpr ⟨υs', hlu', rfl⟩, rfl, ?_⟩
      rw [heq]
      refine forall₂_of_getElem (by simpa using hlenυ a.1 υs υs' ⟨hlu, hlu'⟩) fun k hk₁ hk₂ => ?_
      have hk : k < υs.length := by simpa using hk₁
      have hk' : k < υs'.length := by simpa using hk₂
      simp only [List.getElem_map]
      exact (h a.1 υs υs' ⟨hlu, hlu'⟩ k hk hk' (hfV υs (Variants.lookup_mem hlu) _ (List.getElem_mem hk)) ι w hc).1
    · obtain ⟨υs', hlu', heq⟩ := mem_shareVariants_iff.mp ha
      rw [heq] at hσ
      obtain ⟨υ', hυ', rfl⟩ := List.mem_map.1 hσ
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
      have hne : Variants.lookup V a.1 ≠ Option.none := fun h0 => by
        rw [(hnone a.1).mp h0] at hlu'; cases hlu'
      obtain ⟨υs, hlu⟩ := Option.ne_none_iff_exists'.mp hne
      have hk : k < υs.length := (hlenυ a.1 υs υs' ⟨hlu, hlu'⟩).symm ▸ hk'
      exact (h a.1 υs υs' ⟨hlu, hlu'⟩ k hk hk' (hfV υs (Variants.lookup_mem hlu) _ (List.getElem_mem hk)) ι w hc).2

theorem moveable_sound_wf [AdtsDecls D] (hD : D.WellFormed) {τ : Ty} (h : Ty.Moveable D Δ τ) : MoveSem W A Δ τ :=
  moveable_sound (MoveableLaws.of_wf hD) h

theorem copy_sound_wf [AdtsDecls D] (hD : D.WellFormed) {τ τ' : Ty} (h : Copy D Δ τ τ') (hf : τ.Formed D) :
    ∀ (ι : Interp A) (w : W), Copies A Δ ι.args → w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧ (shareIn ι τ').Dup :=
  copy_sound (CopyLaws.of_wf hD) h hf

theorem dup_of_copyable [AdtsDecls D] (hD : D.WellFormed) {τ : Ty} {ι : Interp A} (h : Copyable D Δ τ)
    (hf : τ.Formed D) (hc : Copies A Δ ι.args) : (shareIn ι τ).Dup :=
  Share.Dup.coind (DupP D) (fun _ hσ => dupStep_of_dupP hD hσ) (.ty h hf fun a ha => .base (hc a ha))

end Fields

end Sound

end BorrowCheck.BL
