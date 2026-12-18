module

public import BorrowCheck.BL.Spec.SoundAdt
public import BorrowCheck.BL.Spec.FnVarianceComp
public import BorrowCheck.BL.Spec.FnNodeSub

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The variance of a declared type: two nominal nodes of one declaration are ordered when their atoms and their
    arguments are, each by the variance its binder declares. One coinduction over `Cg`, the pairs of shares related
    position by position, with two kinds of nominal pairs: `nomV` (by the declared variances) and `nomT`
    (equivalent atoms, arguments related both ways). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A]

/-- Two atoms related at the polarity `q` from `w` on: covariant, the second dies with the first; contravariant,
    the first with the second; invariant, both. -/
def AtomV (q : Variance) (w : W) (a a' : A) : Prop :=
  (q ≠ .contravariant → ∀ u, w ≤ u → dead u a → dead u a') ∧
    (q ≠ .covariant → ∀ u, w ≤ u → dead u a' → dead u a)

namespace AtomV
variable {q r : Variance} {w v : W} {a a' : A}

theorem refl (q : Variance) (w : W) (a : A) : AtomV q w a a := ⟨fun _ _ _ => id, fun _ _ _ => id⟩

theorem of_le (hq : q ≤ r) (h : AtomV r w a a') : AtomV q w a a' := by
  obtain ⟨h1, h2⟩ := h
  rcases Variance.le_elim hq with rfl | rfl
  · exact ⟨fun _ => h1 (by decide), fun _ => h2 (by decide)⟩
  · exact ⟨h1, h2⟩

theorem swap (h : AtomV q w a a') : AtomV q.reverse w a' a := by
  obtain ⟨h1, h2⟩ := h
  cases q
  · exact ⟨fun h => (h rfl).elim, fun _ => h1 (by decide)⟩
  · exact ⟨fun _ => h2 (by decide), fun h => (h rfl).elim⟩
  · exact ⟨fun _ => h2 (by decide), fun _ => h1 (by decide)⟩

theorem future (h : AtomV q w a a') (hv : w ≤ v) : AtomV q v a a' :=
  ⟨fun hq u hu => h.1 hq u (hv.trans hu), fun hq u hu => h.2 hq u (hv.trans hu)⟩

end AtomV

variable [Adts]

/-- Shares of the BC instance. -/
abbrev Sh (A : Type) := Share A BCLeaf Shape

/-- `bs` keeps silence from left to right. -/
def SilB (bs : Rel W A BCLeaf Shape) : Prop :=
  ∀ w x y, bs w x y → ∀ u, w ≤ u → x.silent (dead u) → y.silent (dead u)

/-- `bs` keeps hollowness from left to right. -/
def HolB (bs : Rel W A BCLeaf Shape) : Prop :=
  ∀ w x y, bs w x y → ∀ u, w ≤ u → x.hollow (dead u) → y.hollow (dead u)

/-- Pairs of shares related position by position from `w` on, `bs` at the leaves. -/
inductive Cg (D : DeclCtx) (bs : Rel W A BCLeaf Shape) (w : W) : Sh A → Sh A → Prop
  | base {x y : Sh A} : bs w x y → Cg D bs w x y
  | eq {x : Sh A} : Cg D bs w x x
  | tuple {σs τs : List (Sh A)} (hlen : σs.length = τs.length)
      (h : ∀ i (h₁ : i < σs.length) (h₂ : i < τs.length), Cg D bs w σs[i] τs[i]) :
      Cg D bs w (.tuple σs) (.tuple τs)
  | con {b : Shape} {n : Nat} {σs τs : List (Sh A)} (hlen : σs.length = τs.length)
      (h : ∀ i (h₁ : i < σs.length) (h₂ : i < τs.length), Cg D bs w σs[i] τs[i]) :
      Cg D bs w (.con b n σs) (.con b n τs)
  | ptr {b : Shape} {σ τ : Sh A} : Cg D bs w σ τ → τ.pinOf = Option.none → Cg D bs w (.ptr b σ) (.ptr b τ)
  | loan {a a' : A} {σ σ' : Sh A} : (∀ u, w ≤ u → dead u a' → dead u a) → Cg D bs w σ σ' →
      Cg D bs w (.life .none a σ) (.life .none a' σ')
  | show {a a' : A} {σ σ' : Sh A} : (∀ u, w ≤ u → dead u a' → dead u a) → Cg D bs w σ σ' →
      Cg D bs w (.life .show a σ) (.life .show a' σ')
  | edit {a a' : A} {C C' P P' : Sh A} {L : Layout Shape} : (∀ u, w ≤ u → dead u a → dead u a') →
      Cg D bs w C C' → Cg D bs w P' P → Cg D bs w (.life (.edit C P) a (.none L)) (.life (.edit C' P') a' (.none L))
  | reserve {a a' : A} {C C' P P' σ σ' : Sh A} : (∀ u, w ≤ u → dead u a → dead u a') →
      Cg D bs w C C' → Cg D bs w P' P → Cg D bs w σ σ' →
      (SilB bs → HolB bs → ∀ u, w ≤ u → σ.silent (dead u) → σ'.silent (dead u)) →
      (σ'.isNone = true → σ.isNone = true) →
      Cg D bs w (.life (.edit C P) a σ) (.life (.edit C' P') a' σ')
  | read {a a' : A} {T T' : Sh A} {L : Layout Shape} : (∀ u, w ≤ u → dead u a → dead u a') → Cg D bs w T T' →
      Cg D bs w (.life (.read T) a (.none L)) (.life (.read T') a' (.none L))
  | nil {b : Shape} {kc kc' : BCLeaf} {as as' : List A} {σs σs' : List (Sh A)} : Leaf.unfoldEx b kc as σs = [] →
      Leaf.unfoldEx b kc' as' σs' = [] → Cg D bs w (.nom b kc as σs) (.nom b kc' as' σs')
  | nomV {U : String} {U_d : TypeDecl} {ss : List Shape} {kc kc' : BCLeaf} {a₀ : A} {as as' : List A}
      {σs σs' : List (Sh A)} (hU : D.HasTypeDecl U U_d)
      (hc : declCodeLen kc.argSks ≤ as.length) (hc' : declCodeLen kc'.argSks ≤ as'.length)
      (hlα : (declLfts kc.argSks as).length = (declLfts kc'.argSks as').length) (hlσ : σs.length = σs'.length)
      (hα : ∀ i (h₁ : i < (declLfts kc.argSks as).length) (h₂ : i < (declLfts kc'.argSks as').length),
        i < U_d.lifetimes.length → AtomV (U_d.lftVariance i) w (declLfts kc.argSks as)[i] (declLfts kc'.argSks as')[i])
      (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .contravariant →
        Cg D bs w σs[j] σs'[j])
      (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .covariant →
        Cg D bs w σs'[j] σs[j])
      (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
      (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        q ≠ .contravariant → Cg D bs w (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F))
      (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        q ≠ .covariant → Cg D bs w (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
      Cg D bs w (.nom (.adt U ss) kc (a₀ :: as) σs) (.nom (.adt U ss) kc' (a₀ :: as') σs')
  | nomT {U : String} {U_d : TypeDecl} {ss : List Shape} {kc kc' : BCLeaf} {a₀ : A} {as as' : List A}
      {σs σs' : List (Sh A)} (hU : D.HasTypeDecl U U_d) (hsil : SilB bs) (hhol : HolB bs)
      (hc : declCodeLen kc.argSks ≤ as.length) (hc' : declCodeLen kc'.argSks ≤ as'.length)
      (hlα : (declLfts kc.argSks as).length = (declLfts kc'.argSks as').length) (hlσ : σs.length = σs'.length)
      (hα : ∀ i (h₁ : i < (declLfts kc.argSks as).length) (h₂ : i < (declLfts kc'.argSks as').length),
        i < U_d.lifetimes.length → ∀ u, w ≤ u → (dead u (declLfts kc.argSks as)[i] ↔ dead u (declLfts kc'.argSks as')[i]))
      (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), Cg D bs w σs[j] σs'[j])
      (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), Cg D bs w σs'[j] σs[j])
      (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
      (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        Cg D bs w (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F))
      (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        Cg D bs w (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
      Cg D bs w (.nom (.adt U ss) kc (a₀ :: as) σs) (.nom (.adt U ss) kc' (a₀ :: as') σs')

namespace Cg
variable {D : DeclCtx} {bs : Rel W A BCLeaf Shape} {w v : W} {x y : Sh A}

theorem layout_eq (hbs : ∀ x y, bs w x y → x.layout = y.layout) (h : Cg D bs w x y) : x.layout = y.layout := by
  induction h with
  | base h => exact hbs _ _ h
  | eq => rfl
  | tuple hlen _ ih =>
    simp only [Share.layout_tuple]
    exact congrArg _ (List.ext_getElem (by simpa using hlen) fun i h₁ h₂ => by
      simpa using ih i (by simpa using h₁) (by simpa using h₂))
  | ptr _ _ ih => simp [ih]
  | loan _ _ ih | «show» _ _ ih => simpa using ih
  | reserve _ _ _ _ _ _ _ _ ih => simpa using ih
  | con | edit | read | nil | nomV | nomT => rfl

theorem future (hbs : ∀ x y, bs w x y → bs v x y) (hv : w ≤ v) (h : Cg D bs w x y) : Cg D bs v x y := by
  induction h with
  | base h => exact .base (hbs _ _ h)
  | eq => exact .eq
  | tuple hlen _ ih => exact .tuple hlen ih
  | con hlen _ ih => exact .con hlen ih
  | ptr _ hp ih => exact .ptr ih hp
  | loan ha _ ih => exact .loan (fun u hu => ha u (hv.trans hu)) ih
  | «show» ha _ ih => exact .show (fun u hu => ha u (hv.trans hu)) ih
  | edit ha _ _ ihC ihP => exact .edit (fun u hu => ha u (hv.trans hu)) ihC ihP
  | reserve ha _ _ _ hs hn ihC ihP ihσ =>
    exact .reserve (fun u hu => ha u (hv.trans hu)) ihC ihP ihσ (fun h₁ h₂ u hu => hs h₁ h₂ u (hv.trans hu)) hn
  | read ha _ ih => exact .read (fun u hu => ha u (hv.trans hu)) ih
  | nil h₁ h₂ => exact .nil h₁ h₂
  | nomV hU hc hc' hlα hlσ hα _ _ hp hp' _ _ ihf ihb ihFf ihFb =>
    exact .nomV hU hc hc' hlα hlσ (fun i h₁ h₂ hi => (hα i h₁ h₂ hi).future hv) ihf ihb hp hp' ihFf ihFb
  | nomT hU hsil hhol hc hc' hlα hlσ hα _ _ hp hp' _ _ ihf ihb ihFf ihFb =>
    exact .nomT hU hsil hhol hc hc' hlα hlσ (fun i h₁ h₂ hi u hu => hα i h₁ h₂ hi u (hv.trans hu)) ihf ihb hp hp'
      ihFf ihFb

theorem hollow (hhol : HolB bs) (h : Cg D bs w x y) : ∀ u, w ≤ u → x.hollow (dead u) → y.hollow (dead u) := by
  induction h with
  | base h => exact hhol _ _ _ h
  | eq => exact fun _ _ => id
  | tuple | con | nil | nomV | nomT => intro u _ hs; simp [Share.hollow] at hs
  | ptr _ hp ih =>
    intro u hu hs
    simp only [Share.hollow, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨hs.1.1, by simp [hp]⟩, ih u hu hs.2⟩
  | @loan a a' σ σ' ha _ ih =>
    intro u hu hs
    simp only [Share.hollow] at hs ⊢
    cases hd' : dead u a'
    · rfl
    · rw [ha u hu hd'] at hs
      simp only [Bool.not_true, Bool.false_or] at hs ⊢
      exact ih u hu hs
  | «show» ha _ ih => intro u hu hs; simp only [Share.hollow] at hs ⊢; exact ih u hu hs
  | edit ha | read ha =>
    intro u hu hs
    simp only [Share.hollow, Bool.and_eq_true] at hs ⊢
    exact ⟨ha u hu hs.1, hs.2⟩
  | reserve ha _ _ _ _ _ _ _ ih =>
    intro u hu hs
    simp only [Share.hollow, Bool.and_eq_true] at hs ⊢
    exact ⟨ha u hu hs.1, ih u hu hs.2⟩

theorem silent (hsil : SilB bs) (hhol : HolB bs) (h : Cg D bs w x y) :
    ∀ u, w ≤ u → x.silent (dead u) → y.silent (dead u) := by
  induction h with
  | base h => exact hsil _ _ _ h
  | eq => exact fun _ _ => id
  | tuple | con | ptr | nil | nomV | nomT => intro u _ hs; simp [Share.silent] at hs
  | @loan a a' σ σ' ha _ ih =>
    intro u hu hs
    simp only [Share.silent] at hs ⊢
    cases hd' : dead u a'
    · rfl
    · rw [ha u hu hd'] at hs
      simp only [Bool.not_true, Bool.false_or] at hs ⊢
      exact ih u hu hs
  | @«show» a a' σ σ' ha hc ih =>
    intro u hu hs
    simp only [Share.silent] at hs ⊢
    have hσ : σ.hollow (dead u) := by
      by_cases hd : dead u a = true
      · rw [ite_eq_left hd] at hs; exact Share.hollow_of_silent hs
      · rwa [ite_eq_right hd] at hs
    by_cases hd' : dead u a' = true
    · rw [ite_eq_left (ha u hu hd')] at hs; rw [ite_eq_left hd']; exact ih u hu hs
    · rw [ite_eq_right hd']; exact hc.hollow hhol u hu hσ
  | edit ha =>
    intro u hu hs
    simp only [Share.silent, Bool.and_eq_true] at hs ⊢
    exact ⟨ha u hu hs.1, hs.2⟩
  | reserve ha _ _ _ hs' =>
    intro u hu hs
    simp only [Share.silent, Bool.and_eq_true] at hs ⊢
    exact ⟨ha u hu hs.1, hs' hsil hhol u hu hs.2⟩
  | read ha =>
    intro u hu hs
    simp only [Share.silent, Bool.and_eq_true] at hs ⊢
    exact ⟨ha u hu hs.1, hs.2⟩

end Cg

theorem pinOf_shareR {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Sh A}
    {sym : SymbolicId → Literal.Ty → Literal.Val} (hp : ∀ a, (ty a).pinOf = Option.none) :
    ∀ τ : Ty, (shareR lft shp ck ca ty sym τ).pinOf = Option.none
  | .ifThenElse _ τ₀ τ₁ => by
    simp only [shareR]
    split
    · split
      · exact pinOf_shareR hp τ₀
      · exact pinOf_shareR hp τ₁
    · rfl
  | .var a => by simpa [shareR] using hp a
  | .symbolic _ _ => by simpa [shareR] using pinOf_symLeaf _ _
  | .resLoan _ _ τ_c _ τ_f => by
    simp only [shareR]
    split
    · rfl
    · exact Share.pinOf_absurdOf _
  | .lit _ | .tuple _ | .box _ | .mutLoan _ _ | .shrLoan _ _ | .mutBorrow _ _ _ | .shrBorrow _ _
  | .resBorrow _ _ _ _ | .bot _ | .cons _ _ _ _ | .variants _ _ _ | .adt _ _ _ | .fnPtr _ _ _ _ => by
    simp [shareR, Share.pinOf]

section Variance
variable {p v : Variance}

theorem rev_ne_cov (h : p ≠ .contravariant) : p.reverse ≠ .covariant := by cases p <;> simp_all [Variance.reverse]
theorem rev_ne_contra (h : p ≠ .covariant) : p.reverse ≠ .contravariant := by cases p <;> simp_all [Variance.reverse]
theorem comp_ne₁ (hp : p ≠ .contravariant) (hv : v ≠ .contravariant) : p.compose v ≠ .contravariant := by
  cases p <;> cases v <;> simp_all [Variance.compose]
theorem comp_ne₂ (hp : p ≠ .contravariant) (hv : v ≠ .covariant) : p.compose v ≠ .covariant := by
  cases p <;> cases v <;> simp_all [Variance.compose]
theorem comp_ne₃ (hp : p ≠ .covariant) (hv : v ≠ .contravariant) : p.compose v ≠ .covariant := by
  cases p <;> cases v <;> simp_all [Variance.compose, Variance.reverse]
theorem comp_ne₄ (hp : p ≠ .covariant) (hv : v ≠ .covariant) : p.compose v ≠ .contravariant := by
  cases p <;> cases v <;> simp_all [Variance.compose, Variance.reverse]

theorem AtomV.of_compose_fwd {w : W} {a a' : A} (hp : p ≠ .contravariant) (h : AtomV (p.compose v) w a a') :
    AtomV v w a a' := by
  cases p
  · exact h
  · exact absurd rfl hp
  · exact h.of_le Variance.le_invariant

theorem AtomV.of_compose_bwd {w : W} {a a' : A} (hp : p ≠ .covariant) (h : AtomV (p.compose v) w a a') :
    AtomV v w a' a := by
  have e : v.reverse.reverse = v := by cases v <;> rfl
  cases p
  · exact absurd rfl hp
  · have := h.swap; simpa [Variance.compose, e] using this
  · have := (h.of_le (q := v.reverse) Variance.le_invariant).swap; rwa [e] at this

end Variance

theorem codeAtoms_len {ck : String → Ty} {ca : String → List A} (hck : ∀ a, (ca a).length = (ck a).slots.length)
    (sym : SymbolicId → Literal.Ty → Literal.Val) (f : Option Lifetime → A) (τs : List Ty) :
    (τs.flatMap fun τ => (τ.resolve sym).atomsIn f ca).length =
      declCodeLen (τs.map fun τ => (τ.resolve sym).skelIn ck) := by
  simp only [declCodeLen, List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun τ _ => Ty.atomsIn_length_subst _ _ _ ⟨fun _ => none, ck⟩ hck

theorem declLfts_app {l cs : List A} {sks : List Ty} (h : cs.length = declCodeLen sks) :
    declLfts sks (l ++ cs) = l ∧ declCodeLen sks ≤ (l ++ cs).length := by
  refine ⟨?_, by simp [h]⟩
  simp only [declLfts, List.length_append, h, Nat.add_sub_cancel, List.take_left']

section Transl
variable {D : DeclCtx} {bs : Rel W A BCLeaf Shape} {w : W}

section FnComp
variable [AdtsDecls D]

/-- **Pack composition at a pointer template**: the declaration's packs of an instance read a pointer template of
    the declaration as the outer pack reads the instantiated template. -/
theorem fnDecl_comp {U_d : TypeDecl} {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty ty' : String → Sh A} {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hck : ∀ a, (ca a).length = (ck a).slots.length) {αs : List (Option Lifetime)} {τs : List Ty}
    (hlen : τs.length = U_d.typeVars.length) {q : Variance} {F : Ty} (hF : WfDeclTy D q U_d F)
    (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) :
    shareR (declLft U_d (lft none) ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).take
          ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).length -
            declCodeLen ((packI lft shp ck ca sym hck).argSks τs))))
        (declShp U_d (τs.map (packI lft shp ck ca sym hck).shapeOf))
        (declCk U_d ((packI lft shp ck ca sym hck).argSks τs))
        (declCa U_d ((packI lft shp ck ca sym hck).argSks τs) (αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs))
        ty' (fun _ _ => default) F =
      shareR lft shp ck ca ty sym (F.subst (U_d.substParams αs τs)) := by
  obtain ⟨n, C, τs', τo, rfl⟩ := hfn
  have h := declTemplate_eq (ι := packI lft shp ck ca sym hck) (αs := αs) hlen hF.wf
    hF.variance.symbolicIds_eq_empty
  rw [show shareIn (packI lft shp ck ca sym hck) ((Ty.fnPtr n C τs' τo).subst (U_d.substParams αs τs)) =
      shareR lft shp ck ca ty sym ((Ty.fnPtr n C τs' τo).subst (U_d.substParams αs τs)) from by
    simp only [Ty.subst]; rfl] at h
  refine Eq.trans ?_ h
  simp only [shareR]
  rfl

/-- **The nested pointer template**: a pointer template `F` of an inner declaration `U_d`, read by the inner packs of
    an instance `adt U αs τs` inside `T_d`, is read by the outer pack at ONE template `G` of `T_d` — independent of
    the pack — well declared at the composed variance. -/
theorem fnDecl_nested (hD : D.WellFormed) {T_d U_d : TypeDecl} {U : String} (hd : D.HasTypeDecl U U_d)
    {p q : Variance} {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = U_d.typeVars.length)
    (hR : WfDeclTy D p T_d (.adt U (αs.map LftVar.ofOpt) τs)) {F : Ty} (hF : WfDeclTy D q U_d F)
    (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) :
    ∃ G, WfDeclTy D (p.compose q) T_d G ∧ (∃ n C τs τ, G = .fnPtr n C τs τ) ∧
      ∀ {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty} {ca : String → List A}
        {ty ty' : String → Sh A} {sym : SymbolicId → Literal.Ty → Literal.Val}
        (hck : ∀ a, (ca a).length = (ck a).slots.length),
      shareR (declLft U_d (lft none) ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).take
            ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).length -
              declCodeLen ((packI lft shp ck ca sym hck).argSks τs))))
          (declShp U_d (τs.map (packI lft shp ck ca sym hck).shapeOf))
          (declCk U_d ((packI lft shp ck ca sym hck).argSks τs))
          (declCa U_d ((packI lft shp ck ca sym hck).argSks τs) (αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs))
          ty' (fun _ _ => default) F =
        shareR lft shp ck ca ty sym G := by
  obtain ⟨hne, η, hW⟩ := WfDeclTy.substTemplate hD hd hR hF
  have hfs : ∃ n C τs' τ, F.substDecl U_d (αs.map LftVar.ofOpt) τs = .fnPtr n C τs' τ := by
    obtain ⟨n, C, τs', τ, rfl⟩ := hfn
    simp only [Ty.substDecl]; exact ⟨_, _, _, _, rfl⟩
  have hfG : ∃ n C τs' τ, (F.substDecl U_d (αs.map LftVar.ofOpt) τs).fillEmpty η = .fnPtr n C τs' τ := by
    obtain ⟨n, C, τs', τ, e⟩ := hfs
    rw [e]
    obtain ⟨C', τs'', τ', e'⟩ := Ty.fillEmpty_fnPtr η (n := n) (C := C) (τs := τs') (τ := τ)
    exact ⟨n, C', τs'', τ', e'⟩
  refine ⟨_, hW, hfG, fun hck => ?_⟩
  rw [fnDecl_comp hck hlen hF hfn, shareR_fillEmpty_fnPtr hfs hne, Ty.subst_substParams]

end FnComp

section WfDeclTyExSec
variable {D : DeclCtx}

private theorem mem_foldl_union {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ (l : List α) (s : Finset β) (x : β),
      x ∈ l.foldl (fun acc a => acc ∪ f a) s ↔ x ∈ s ∨ ∃ a ∈ l, x ∈ f a
  | [], s, x => by simp
  | a :: l, s, x => by
    simp only [List.foldl_cons, mem_foldl_union f l, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((hx | hx) | ⟨b, hb, hx⟩)
      · exact .inl hx
      · exact .inr ⟨a, .inl rfl, hx⟩
      · exact .inr ⟨b, .inr hb, hx⟩
    · rintro (hx | ⟨b, rfl | hb, hx⟩)
      · exact .inl (.inl hx)
      · exact .inl (.inr hx)
      · exact .inr ⟨b, hb, hx⟩

private theorem mem_freeLifetimes_iff_toFree? (ℓ : Option LftVar) (x : Lifetime) :
    x ∈ LftVar.freeLifetimes ℓ ↔ x ∈ (LftVar.toFree? ℓ).toList := by
  cases ℓ with
  | none => simp [LftVar.freeLifetimes, LftVar.toFree?]
  | some l => cases l <;> simp [LftVar.freeLifetimes, LftVar.toFree?]

private theorem restrictedLfts_sub_lifetimes : ∀ τ : Ty, τ.restrictedLfts ⊆ τ.lifetimes
  | .lit _ | .var _ | .bot _ | .symbolic _ _ => by simp [Ty.restrictedLfts, Ty.lifetimes]
  | .box τ => by simpa [Ty.restrictedLfts, Ty.lifetimes] using restrictedLfts_sub_lifetimes τ
  | .shrBorrow _ τ | .mutLoan _ τ | .shrLoan _ τ => fun x hx => by
      simp only [Ty.restrictedLfts] at hx
      simp only [Ty.lifetimes]
      exact Finset.mem_union_right _ (restrictedLfts_sub_lifetimes τ hx)
  | .mutBorrow _ τ_p τ_c => fun x hx => by
      simp only [Ty.restrictedLfts, Finset.mem_union] at hx
      simp only [Ty.lifetimes, Finset.mem_union]
      rcases hx with h | h
      · exact .inl (.inr h)
      · exact .inr (restrictedLfts_sub_lifetimes τ_c h)
  | .resBorrow _ τ_p _ τ_f => fun x hx => by
      simp only [Ty.restrictedLfts, Finset.mem_union] at hx
      simp only [Ty.lifetimes, Finset.mem_union]
      rcases hx with h | h
      · exact .inl (.inl (.inr h))
      · exact .inr h
  | .resLoan _ τ_p τ_c _ τ_f => fun x hx => by
      simp only [Ty.restrictedLfts, Finset.mem_union] at hx
      simp only [Ty.lifetimes, Finset.mem_union]
      rcases hx with (h | h) | h
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr (restrictedLfts_sub_lifetimes τ_c h)))
      · exact .inr h
  | .ifThenElse _ τ₀ τ₁ => fun x hx => by
      simp only [Ty.restrictedLfts, Finset.mem_union] at hx
      simp only [Ty.lifetimes, Finset.mem_union]
      exact hx.imp (fun h => restrictedLfts_sub_lifetimes τ₀ h) (fun h => restrictedLfts_sub_lifetimes τ₁ h)
  | .tuple τs => fun x hx => by
      simp only [Ty.restrictedLfts, Ty.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or] at hx ⊢
      obtain ⟨τ, hτ, hx⟩ := hx
      exact ⟨τ, hτ, restrictedLfts_sub_lifetimes τ hx⟩
  | .cons _ _ _ υs => fun x hx => by
      simp only [Ty.restrictedLfts, Ty.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or] at hx ⊢
      obtain ⟨υ, hυ, hx⟩ := hx
      exact ⟨υ, hυ, restrictedLfts_sub_lifetimes υ hx⟩
  | .adt _ ℓs τs => fun x hx => by
      simp only [Ty.restrictedLfts, Ty.lifetimes, Finset.mem_union, mem_foldl_union,
        Finset.notMem_empty, false_or, List.mem_toFinset, List.mem_flatMap] at hx ⊢
      rcases hx with ⟨ℓ, hℓ, hx⟩ | h
      · exact .inl ⟨ℓ, hℓ, (mem_freeLifetimes_iff_toFree? ℓ x).1 hx⟩
      · exact .inr h
  | .fnPtr _ _ _ _ => by simp [Ty.restrictedLfts]
  | .variants _ _ V => fun x hx => by
      simp only [Ty.restrictedLfts, Ty.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or] at hx ⊢
      obtain ⟨υs?, hV, hx⟩ := hx
      refine ⟨υs?, hV, ?_⟩
      cases υs? with
      | none => exact hx
      | some υs =>
        simp only [mem_foldl_union, Finset.notMem_empty, false_or] at hx ⊢
        obtain ⟨υ, hυ, hx⟩ := hx
        exact ⟨υ, hυ, restrictedLfts_sub_lifetimes υ hx⟩

private theorem lifetimes_adt_sub_restrictedLfts (U : String) (ℓs : List (Option LftVar)) (τs : List Ty) :
    (Ty.adt U ℓs τs).lifetimes ⊆ (Ty.adt U ℓs τs).restrictedLfts := fun x hx => by
  simp only [Ty.lifetimes, Ty.restrictedLfts, Finset.mem_union, mem_foldl_union,
    Finset.notMem_empty, false_or, List.mem_toFinset, List.mem_flatMap] at hx ⊢
  rcases hx with ⟨ℓ, hℓ, hx⟩ | h
  · exact .inl ⟨ℓ, hℓ, (mem_freeLifetimes_iff_toFree? ℓ x).2 hx⟩
  · exact .inr h

/-- Existential-aware variant of `WfDeclTy`: free lifetimes live in `T_d.boundLifetimes ∪ E`,
    `E` is disjoint from `T_d.boundLifetimes`, and no lifetime of `E` appears at a restricted
    position (`Ty.restrictedLfts`). -/
structure WfDeclTyEx (D : DeclCtx) (p : Variance) (T_d : TypeDecl) (E : Finset Lifetime) (f : Ty) : Prop where
  variance : WfVariance D p T_d f
  wf : f.WellFormed D T_d.tyVarCtx
  noEmpty : f.noEmptyLifetime
  lftScoped : ∀ a ∈ f.lifetimes, a ∈ T_d.boundLifetimes ∪ E
  fnv : ∀ a, Ty.InFnVars D f a → a ∈ T_d.callVars
  noExRestr : E ∩ f.restrictedLfts = ∅
  disj : E ∩ T_d.boundLifetimes = ∅

namespace WfDeclTyEx
variable {p : Variance} {T_d : TypeDecl} {E : Finset Lifetime}

theorem of_wfDeclTy {f : Ty} (h : WfDeclTy D p T_d f) (hdisj : E ∩ T_d.boundLifetimes = ∅) :
    WfDeclTyEx D p T_d E f :=
  ⟨h.variance, h.wf, h.noEmpty, fun a ha => Finset.mem_union_left _ (h.lftScoped a ha), h.fnv, by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [Finset.mem_inter] at ha
    have hb := h.lftScoped a (restrictedLfts_sub_lifetimes f ha.2)
    have : a ∈ E ∩ T_d.boundLifetimes := Finset.mem_inter.2 ⟨ha.1, hb⟩
    rw [hdisj] at this; exact Finset.notMem_empty _ this, hdisj⟩

theorem toWfDeclTy_of_sub {f : Ty} (h : WfDeclTyEx D p T_d E f) (hsub : f.lifetimes ⊆ f.restrictedLfts) :
    WfDeclTy D p T_d f :=
  ⟨h.variance, h.wf, h.noEmpty, fun a ha => by
    rcases Finset.mem_union.1 (h.lftScoped a ha) with hb | he
    · exact hb
    · exfalso
      have : a ∈ E ∩ f.restrictedLfts := Finset.mem_inter.2 ⟨he, hsub ha⟩
      rw [h.noExRestr] at this; exact Finset.notMem_empty _ this,
    h.fnv⟩

theorem toWfDeclTy_fnPtr {n C τs τ} (h : WfDeclTyEx D p T_d E (.fnPtr n C τs τ)) :
    WfDeclTy D p T_d (.fnPtr n C τs τ) :=
  h.toWfDeclTy_of_sub (by simp [Ty.restrictedLfts])

theorem toWfDeclTy_adt {U ℓs τs} (h : WfDeclTyEx D p T_d E (.adt U ℓs τs)) :
    WfDeclTy D p T_d (.adt U ℓs τs) :=
  h.toWfDeclTy_of_sub (lifetimes_adt_sub_restrictedLfts U ℓs τs)

private theorem inter_empty_of_sub {S₁ S₂ : Finset Lifetime} (h : E ∩ S₂ = ∅) (hsub : S₁ ⊆ S₂) :
    E ∩ S₁ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  intro a ha; rw [Finset.mem_inter] at ha
  exact h a (Finset.mem_inter.2 ⟨ha.1, hsub ha.2⟩)

theorem tuple_inv {τs : List Ty} (h : WfDeclTyEx D p T_d E (.tuple τs)) (i : Nat) (hi : i < τs.length) :
    WfDeclTyEx D p T_d E τs[i] := by
  have hv : WfVariance D p T_d τs[i] := by
    cases h.variance with
    | tuple heq h' => injection heq with hg; subst hg; exact h' i hi
    | _ => simp only [reduceCtorEq] at *
  have hw := Ty.WellFormed.tuple_iff.1 h.wf _ (List.getElem_mem hi)
  have hne : τs[i].noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne _ (List.getElem_mem hi)
  have hls : ∀ a ∈ τs[i].lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp only [Ty.lifetimes, mem_foldl_union]; exact .inr ⟨_, List.getElem_mem hi, ha⟩)
  have hfv : ∀ a, Ty.InFnVars D τs[i] a → a ∈ T_d.callVars := fun a ha =>
    h.fnv a (.tuple rfl hi ha)
  have hnr : E ∩ τs[i].restrictedLfts = ∅ := inter_empty_of_sub h.noExRestr fun a ha => by
    simp only [Ty.restrictedLfts, mem_foldl_union]; exact .inr ⟨_, List.getElem_mem hi, ha⟩
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem cons_inv {U n τs υs} (h : WfDeclTyEx D p T_d E (.cons U n τs υs)) (i : Nat) (hi : i < υs.length) :
    WfDeclTyEx D p T_d E υs[i] := by
  have hv : WfVariance D p T_d υs[i] := by
    cases h.variance with
    | cons heq h' => injection heq with _ _ _ hg; subst hg; exact h' i hi
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.cons_iff.1 h.wf).2.2 _ (List.getElem_mem hi)
  have hne : υs[i].noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2 _ (List.getElem_mem hi)
  have hls : ∀ a ∈ υs[i].lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp only [Ty.lifetimes, mem_foldl_union]; exact .inr ⟨_, List.getElem_mem hi, ha⟩)
  have hfv : ∀ a, Ty.InFnVars D υs[i] a → a ∈ T_d.callVars := fun a ha =>
    h.fnv a (.cons rfl hi ha)
  have hnr : E ∩ υs[i].restrictedLfts = ∅ := inter_empty_of_sub h.noExRestr fun a ha => by
    simp only [Ty.restrictedLfts, mem_foldl_union]; exact .inr ⟨_, List.getElem_mem hi, ha⟩
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem mutBorrow_inv_promise {α : Option Lifetime} {τ_p τ_c : Ty}
    (h : WfDeclTyEx D p T_d E (.mutBorrow α τ_p τ_c)) :
    WfDeclTyEx D p.reverse T_d E τ_p := by
  have hv : WfVariance D p.reverse T_d τ_p := by
    cases h.variance with
    | mutBorrow heq _ hp _ => injection heq with _ h1 _; subst h1; exact hp
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.mutBorrow_iff.1 h.wf).2.1
  have hne : τ_p.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2.1
  have hls : ∀ a ∈ τ_p.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp [Ty.lifetimes, ha])
  have hfv : ∀ a, Ty.InFnVars D τ_p a → a ∈ T_d.callVars := fun a ha =>
    h.fnv a (.mutBorrowPromised rfl ha)
  have hnr : E ∩ τ_p.restrictedLfts = ∅ := inter_empty_of_sub h.noExRestr fun a ha => by
    simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inl (restrictedLfts_sub_lifetimes τ_p ha)
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem mutBorrow_inv_cur {α : Option Lifetime} {τ_p τ_c : Ty}
    (h : WfDeclTyEx D p T_d E (.mutBorrow α τ_p τ_c)) :
    WfDeclTyEx D p T_d E τ_c := by
  have hv : WfVariance D p T_d τ_c := by
    cases h.variance with
    | mutBorrow heq _ _ hc => injection heq with _ _ h1; subst h1; exact hc
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.mutBorrow_iff.1 h.wf).2.2.1
  have hne : τ_c.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2.2
  have hls : ∀ a ∈ τ_c.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp [Ty.lifetimes, ha])
  have hfv : ∀ a, Ty.InFnVars D τ_c a → a ∈ T_d.callVars := fun a ha =>
    h.fnv a (.mutBorrowCurrent rfl ha)
  have hnr : E ∩ τ_c.restrictedLfts = ∅ := inter_empty_of_sub h.noExRestr fun a ha => by
    simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inr ha
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem shrBorrow_inv {α : Option Lifetime} {τ : Ty} (h : WfDeclTyEx D p T_d E (.shrBorrow α τ)) :
    WfDeclTyEx D p T_d E τ := by
  have hv : WfVariance D p T_d τ := by
    cases h.variance with
    | shrBorrow heq _ h' => injection heq with _ h1; subst h1; exact h'
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.shrBorrow_iff.1 h.wf).1
  have hne : τ.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2
  have hls : ∀ a ∈ τ.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp [Ty.lifetimes, ha])
  have hfv : ∀ a, Ty.InFnVars D τ a → a ∈ T_d.callVars := fun a ha => h.fnv a (.shrBorrow rfl ha)
  have hnr : E ∩ τ.restrictedLfts = ∅ := by simpa [Ty.restrictedLfts] using h.noExRestr
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem resBorrow_inv {α β : Option Lifetime} {τ_p τ_f : Ty}
    (h : WfDeclTyEx D p T_d E (.resBorrow α τ_p β τ_f)) :
    WfDeclTyEx D p T_d E τ_p ∧ WfDeclTyEx D p.reverse T_d E τ_f := by
  have ⟨hvp, hvf⟩ : WfVariance D p T_d τ_p ∧ WfVariance D p.reverse T_d τ_f := by
    cases h.variance with
    | resBorrow heq _ _ hp hf => injection heq with _ h1 _ h2; subst h1; subst h2; exact ⟨hp, hf⟩
    | _ => simp only [reduceCtorEq] at *
  have hwf := Ty.WellFormed.resBorrow_iff.1 h.wf
  have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne
  refine ⟨⟨hvp, hwf.2.1, hne.2.2.1, fun a ha => h.lftScoped a (by simp [Ty.lifetimes, ha]),
    fun a ha => h.fnv a (.resBorrowPromised rfl ha),
    inter_empty_of_sub h.noExRestr fun a ha => by
      simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inl (restrictedLfts_sub_lifetimes τ_p ha),
    h.disj⟩,
    ⟨hvf, hwf.2.2.1, hne.2.2.2, fun a ha => h.lftScoped a (by simp [Ty.lifetimes, ha]),
    fun a ha => h.fnv a (.resBorrowFuture rfl ha),
    inter_empty_of_sub h.noExRestr fun a ha => by
      simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inr (restrictedLfts_sub_lifetimes τ_f ha),
    h.disj⟩⟩

theorem mutLoan_inv {α : Option Lifetime} {τ : Ty} (h : WfDeclTyEx D p T_d E (.mutLoan α τ)) :
    WfDeclTyEx D p T_d E τ := by
  have hv : WfVariance D p T_d τ := by
    cases h.variance with
    | mutLoan heq _ h' => injection heq with _ h1; subst h1; exact h'
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.mutLoan_iff.1 h.wf).1
  have hne : τ.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2
  have hls : ∀ a ∈ τ.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp [Ty.lifetimes, ha])
  have hfv : ∀ a, Ty.InFnVars D τ a → a ∈ T_d.callVars := fun a ha => h.fnv a (.mutLoan rfl ha)
  have hnr : E ∩ τ.restrictedLfts = ∅ := by simpa [Ty.restrictedLfts] using h.noExRestr
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem shrLoan_inv {α : Option Lifetime} {τ : Ty} (h : WfDeclTyEx D p T_d E (.shrLoan α τ)) :
    WfDeclTyEx D p T_d E τ := by
  have hv : WfVariance D p T_d τ := by
    cases h.variance with
    | shrLoan heq _ h' => injection heq with _ h1; subst h1; exact h'
    | _ => simp only [reduceCtorEq] at *
  have hw := (Ty.WellFormed.shrLoan_iff.1 h.wf).1
  have hne : τ.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne.2
  have hls : ∀ a ∈ τ.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simp [Ty.lifetimes, ha])
  have hfv : ∀ a, Ty.InFnVars D τ a → a ∈ T_d.callVars := fun a ha => h.fnv a (.shrLoan rfl ha)
  have hnr : E ∩ τ.restrictedLfts = ∅ := by simpa [Ty.restrictedLfts] using h.noExRestr
  exact ⟨hv, hw, hne, hls, hfv, hnr, h.disj⟩

theorem resLoan_inv {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
    (h : WfDeclTyEx D p T_d E (.resLoan α τ_p τ_c β τ_f)) :
    WfDeclTyEx D p.reverse T_d E τ_p ∧ WfDeclTyEx D p T_d E τ_c ∧ WfDeclTyEx D p T_d E τ_f := by
  have ⟨hvp, hvc, hvf⟩ : WfVariance D p.reverse T_d τ_p ∧ WfVariance D p T_d τ_c ∧ WfVariance D p T_d τ_f := by
    cases h.variance with
    | resLoan heq _ _ hp hc hf =>
      injection heq with _ h1 h2 _ h3; subst h1; subst h2; subst h3; exact ⟨hp, hc, hf⟩
    | _ => simp only [reduceCtorEq] at *
  have hwf := Ty.WellFormed.resLoan_iff.1 h.wf
  have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne
  refine ⟨⟨hvp, hwf.2.2.1, hne.2.2.1, fun a ha => h.lftScoped a (by simp [Ty.lifetimes, ha]),
    fun a ha => h.fnv a (.resLoanPromised rfl ha),
    inter_empty_of_sub h.noExRestr fun a ha => by
      simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inl (.inl (restrictedLfts_sub_lifetimes τ_p ha)),
    h.disj⟩,
    ⟨hvc, hwf.2.2.2.1, hne.2.2.2.1, fun a ha => h.lftScoped a (by simp [Ty.lifetimes, ha]),
    fun a ha => h.fnv a (.resLoanCurrent rfl ha),
    inter_empty_of_sub h.noExRestr fun a ha => by
      simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inl (.inr ha),
    h.disj⟩,
    ⟨hvf, hwf.2.2.2.2.1, hne.2.2.2.2, fun a ha => h.lftScoped a (by simp [Ty.lifetimes, ha]),
    fun a ha => h.fnv a (.resLoanFuture rfl ha),
    inter_empty_of_sub h.noExRestr fun a ha => by
      simp only [Ty.restrictedLfts, Finset.mem_union]; exact .inr (restrictedLfts_sub_lifetimes τ_f ha),
    h.disj⟩⟩

theorem box_inv {τ} (h : WfDeclTyEx D p T_d E (.box τ)) : WfDeclTyEx D p T_d E τ := by
  have hv : WfVariance D p T_d τ := by
    cases h.variance with
    | box heq h' => injection heq with h1; subst h1; exact h'
    | _ => simp only [reduceCtorEq] at *
  have hw := Ty.WellFormed.box_iff.1 h.wf
  have hne : τ.noEmptyLifetime := by
    have hne := h.noEmpty; simp only [Ty.noEmptyLifetime] at hne; exact hne
  have hls : ∀ a ∈ τ.lifetimes, a ∈ T_d.boundLifetimes ∪ E := fun a ha =>
    h.lftScoped a (by simpa [Ty.lifetimes] using ha)
  have hnr : E ∩ τ.restrictedLfts = ∅ := by simpa [Ty.restrictedLfts] using h.noExRestr
  exact ⟨hv, hw, hne, hls, fun a ha => h.fnv a (.box rfl ha), hnr, h.disj⟩

theorem ctor_wfDeclTyEx (hD : D.WellFormed) {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) (hn : n < U_d.constructors.length) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    WfDeclTyEx D .covariant U_d (U_d.ctorExists n).toFinset τ := by
  have hcons := hD.consistent hd
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn]
  have hCmem : U_d.ctor n ∈ U_d.constructors := hc ▸ List.getElem_mem hn
  have hsc : τ.lifetimes ⊆ U_d.boundLifetimes ∪ (U_d.ctor n).exists.toFinset := (hcons.1 _ hCmem τ hτ).1
  have hdisj : (U_d.ctorExists n).toFinset ∩ U_d.boundLifetimes = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro γ hγ; rw [Finset.mem_inter, List.mem_toFinset] at hγ
    exact (hcons.2.1 _ hCmem).2 γ hγ.1 hγ.2
  obtain ⟨_, _, _, _, _, _, _, hwfEx⟩ := hD.typeDecl hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hτ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  exact ⟨hD.ctor_wfVariance hd n (List.mem_map_of_mem (List.getElem_mem hk)),
    hD.ctor_wellFormed hd n (List.mem_map_of_mem (List.getElem_mem hk)),
    hD.ctor_noEmptyLifetime hd n (List.mem_map_of_mem (List.getElem_mem hk)),
    fun a ha => hsc ha,
    hD.ctor_fnVars hd n (List.mem_map_of_mem (List.getElem_mem hk)),
    hwfEx n hn k hk, hdisj⟩

end WfDeclTyEx

end WfDeclTyExSec

/-- The translation of a template at two argument packs related by the declared variances: the pair in the
    direction of the polarity. -/
theorem trV [AdtsDecls D] (hD : D.WellFormed) {T_d : TypeDecl} {E : Finset Lifetime}
    {lft lft' : Option Lifetime → A} {shp : String → Shape} {ty ty' : String → Sh A}
    {ck ck' : String → Ty} {ca ca' : String → List A} {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hck : ∀ a, (ca a).length = (ck a).slots.length) (hck' : ∀ a, (ca' a).length = (ck' a).slots.length) (h0 : lft none = lft' none)
    (hl : ∀ α q, LftVariance T_d α q → AtomV q w (lft α) (lft' α))
    (ht : ∀ i (hi : i < T_d.typeVars.length),
      (T_d.typeVars[i].variance ≠ .contravariant →
        Cg D bs w (ty T_d.typeVars[i].name) (ty' T_d.typeVars[i].name)) ∧
      (T_d.typeVars[i].variance ≠ .covariant → Cg D bs w (ty' T_d.typeVars[i].name) (ty T_d.typeVars[i].name)))
    (hpin : ∀ a, (ty a).pinOf = Option.none) (hpin' : ∀ a, (ty' a).pinOf = Option.none)
    (hFtr : ∀ (q : Variance) (F : Ty), WfDeclTy D q T_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      (q ≠ .contravariant → Cg D bs w (shareR lft shp ck ca ty sym F) (shareR lft' shp ck' ca' ty' sym F)) ∧
      (q ≠ .covariant → Cg D bs w (shareR lft' shp ck' ca' ty' sym F) (shareR lft shp ck ca ty sym F)))
    {p : Variance} {υ : Ty} (h : WfVariance D p T_d υ) (hR : WfDeclTyEx D p T_d E υ) :
    (p ≠ .contravariant → Cg D bs w (shareR lft shp ck ca ty sym υ) (shareR lft' shp ck' ca' ty' sym υ)) ∧
      (p ≠ .covariant → Cg D bs w (shareR lft' shp ck' ca' ty' sym υ) (shareR lft shp ck ca ty sym υ)) := by
  induction h with
  | lit hv => subst hv; simp only [shareR]; exact ⟨fun _ => .eq, fun _ => .eq⟩
  | var hi hv he hpv =>
    subst hv
    simp only [shareR]
    have h := ht _ hi
    rw [he] at h
    rcases Variance.le_elim hpv with e | e
    · rw [e] at h; exact ⟨fun _ => h.1 (by decide), fun _ => h.2 (by decide)⟩
    · rw [← e] at h; exact ⟨h.1, h.2⟩
  | tuple hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    refine ⟨fun hp => .tuple (by simp) fun i h₁ h₂ => ?_, fun hp => .tuple (by simp) fun i h₁ h₂ => ?_⟩
    · simpa using (ih i (by simpa using h₁) hl ht hFtr (hR.tuple_inv i _)).1 hp
    · simpa using (ih i (by simpa using h₁) hl ht hFtr (hR.tuple_inv i _)).2 hp
  | @mutBorrow p T_d v α τ_p τ_c hv hℓ _ _ ihp ihc =>
    subst hv
    have ihp := ihp hl ht hFtr hR.mutBorrow_inv_promise
    have ihc := ihc hl ht hFtr hR.mutBorrow_inv_cur
    have A := hl α p hℓ
    simp only [shareR, toFree?_do]
    exact ⟨fun hp => .ptr (.edit (A.1 hp) (ihc.1 hp) (ihp.2 (rev_ne_cov hp))) rfl,
      fun hp => .ptr (.edit (A.2 hp) (ihc.2 hp) (ihp.1 (rev_ne_contra hp))) rfl⟩
  | @shrBorrow p T_d v α τ hv hℓ _ ih =>
    subst hv
    have ih := ih hl ht hFtr hR.shrBorrow_inv
    have A := hl α p hℓ
    simp only [shareR, toFree?_do]
    exact ⟨fun hp => .ptr (.read (A.1 hp) (ih.1 hp)) rfl, fun hp => .ptr (.read (A.2 hp) (ih.2 hp)) rfl⟩
  | @resBorrow p T_d v α β τ_p τ_f hv hα hβ _ _ ihp ihf =>
    subst hv
    obtain ⟨hRp, hRf⟩ := hR.resBorrow_inv
    have ihp := ihp hl ht hFtr hRp; have ihf := ihf hl ht hFtr hRf
    have Aα := hl α _ hα; have Aβ := hl β p hβ
    simp only [shareR, toFree?_do]
    exact ⟨fun hp => .ptr (.loan (Aα.2 (rev_ne_cov hp)) (.edit (Aβ.1 hp) (ihp.1 hp) (ihf.2 (rev_ne_cov hp)))) rfl,
      fun hp => .ptr (.loan (Aα.1 (rev_ne_contra hp)) (.edit (Aβ.2 hp) (ihp.2 hp) (ihf.1 (rev_ne_contra hp)))) rfl⟩
  | @mutLoan p T_d v α τ hv hℓ _ ih =>
    subst hv
    have ih := ih hl ht hFtr hR.mutLoan_inv
    have A := hl α _ hℓ
    simp only [shareR, toFree?_do]
    exact ⟨fun hp => .loan (A.2 (rev_ne_cov hp)) (ih.1 hp), fun hp => .loan (A.1 (rev_ne_contra hp)) (ih.2 hp)⟩
  | @shrLoan p T_d v α τ hv hℓ _ ih =>
    subst hv
    have ih := ih hl ht hFtr hR.shrLoan_inv
    have A := hl α _ hℓ
    simp only [shareR, toFree?_do]
    exact ⟨fun hp => .show (A.2 (rev_ne_cov hp)) (ih.1 hp), fun hp => .show (A.1 (rev_ne_contra hp)) (ih.2 hp)⟩
  | @resLoan p T_d v α β τ_p τ_c τ_f hv hα hβ _ _ _ ihp ihc ihf =>
    subst hv
    obtain ⟨hRp, hRc, hRf⟩ := hR.resLoan_inv
    have ihp := ihp hl ht hFtr hRp; have ihc := ihc hl ht hFtr hRc; have ihf := ihf hl ht hFtr hRf
    have Aα := hl α p hα; have Aβ := hl β _ hβ
    simp only [shareR, toFree?_do]
    split
    · exact ⟨fun hp => .reserve (Aα.1 hp) (ihc.1 hp) (ihp.2 (rev_ne_cov hp))
          (.loan (Aβ.2 (rev_ne_cov hp)) (ihf.1 hp)) (fun hsil hhol => Cg.silent hsil hhol
          (.loan (Aβ.2 (rev_ne_cov hp)) (ihf.1 hp))) id,
        fun hp => .reserve (Aα.2 hp) (ihc.2 hp) (ihp.1 (rev_ne_contra hp))
          (.loan (Aβ.1 (rev_ne_contra hp)) (ihf.2 hp)) (fun hsil hhol => Cg.silent hsil hhol
          (.loan (Aβ.1 (rev_ne_contra hp)) (ihf.2 hp))) id⟩
    · exact ⟨fun _ => .eq, fun _ => .eq⟩
  | @box p T_d v τ hv _ ih =>
    subst hv
    have ih := ih hl ht hFtr hR.box_inv
    simp only [shareR]
    exact ⟨fun hp => .ptr (ih.1 hp) (pinOf_shareR hpin' τ), fun hp => .ptr (ih.2 hp) (pinOf_shareR hpin τ)⟩
  | @adt p T_d v Υ U_d αs τs hv hd hlenα hlenτ hlα _ ih =>
    subst hv
    have hR0 : WfDeclTy D p T_d (.adt Υ (αs.map LftVar.ofOpt) τs) := hR.toWfDeclTy_adt
    simp only [shareR, shareRs_eq, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt]
    rw [← h0]
    have pins : ∀ {f : Option Lifetime → A} {k : String → Ty} {c : String → List A} {g : String → Sh A},
        (∀ a, (g a).pinOf = Option.none) →
        ∀ σ ∈ τs.map (shareR f shp k c g sym), σ.pinOf = Option.none := fun hg σ hσ => by
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
      exact pinOf_shareR hg τ
    have N := declLfts_app (l := αs.map lft) (codeAtoms_len hck sym lft τs)
    have N' := declLfts_app (l := αs.map lft') (codeAtoms_len hck' sym lft' τs)
    have nest : ∀ q F, WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        ∃ G, WfDeclTy D (p.compose q) T_d G ∧ (∃ n C τs τ, G = .fnPtr n C τs τ) ∧
          (∀ {ty₁ : String → Sh A} (σs : List (Sh A)),
            shareR (declLft U_d (lft none) ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).take
                ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).length -
                  declCodeLen ((packI lft shp ck ca sym hck).argSks τs))))
              (declShp U_d (τs.map (packI lft shp ck ca sym hck).shapeOf))
              (declCk U_d ((packI lft shp ck ca sym hck).argSks τs))
              (declCa U_d ((packI lft shp ck ca sym hck).argSks τs) (αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs))
              (declTy U_d (τs.map (packI lft shp ck ca sym hck).shapeOf) σs) (fun _ _ => default) F =
            shareR lft shp ck ca ty₁ sym G) ∧
          (∀ {ty₁ : String → Sh A} (σs : List (Sh A)),
            shareR (declLft U_d (lft none) ((αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs).take
                ((αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs).length -
                  declCodeLen ((packI lft' shp ck' ca' sym hck').argSks τs))))
              (declShp U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf))
              (declCk U_d ((packI lft' shp ck' ca' sym hck').argSks τs))
              (declCa U_d ((packI lft' shp ck' ca' sym hck').argSks τs) (αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs))
              (declTy U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf) σs) (fun _ _ => default) F =
            shareR lft' shp ck' ca' ty₁ sym G) := fun q F hF hfn => by
      obtain ⟨G, hW, hG, he⟩ := fnDecl_nested hD hd hlenτ.symm hR0 hF hfn
      refine ⟨G, hW, hG, fun {ty₁} σs => he hck, fun {ty₁} σs => ?_⟩
      have h' := he (lft := lft') (shp := shp) (ck := ck') (ca := ca') (ty := ty₁) (sym := sym) (ty' := declTy U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf) σs) hck'
      rw [← h0] at h'
      exact h'
    refine ⟨fun hp => .nomV hd N.2 N'.2 (by simp only [BCLeaf.argSks, List.append_eq]; rw [N.1, N'.1]; simp) (by simp) (fun i h₁ h₂ hi => ?_) (fun j h₁ h₂ hv => ?_)
      (fun j h₁ h₂ hv => ?_) (pins hpin) (pins hpin')
      (fun q F hF hfn hq => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e _) (e' _)).mpr ((hFtr _ _ hW hG).1 (comp_ne₁ hp hq)))
      (fun q F hF hfn hq => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e' _) (e _)).mpr ((hFtr _ _ hW hG).2 (comp_ne₂ hp hq))),
      fun hp => .nomV hd N'.2 N.2 (by simp only [BCLeaf.argSks, List.append_eq]; rw [N.1, N'.1]; simp) (by simp) (fun i h₁ h₂ hi => ?_) (fun j h₁ h₂ hv => ?_)
      (fun j h₁ h₂ hv => ?_) (pins hpin') (pins hpin)
      (fun q F hF hfn hq => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e' _) (e _)).mpr ((hFtr _ _ hW hG).2 (comp_ne₃ hp hq)))
      (fun q F hF hfn hq => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e _) (e' _)).mpr ((hFtr _ _ hW hG).1 (comp_ne₄ hp hq)))⟩
    · have hi' : i < αs.length := by simpa [hlenα] using hi
      simp only [BCLeaf.argSks, List.append_eq] at h₁ h₂ ⊢
      simp only [N.1, N'.1, List.getElem_map]
      simpa using (hl _ _ (hlα i hi')).of_compose_fwd hp
    · have hj : j < τs.length := by simpa using h₁
      simpa using (ih j hj hl ht hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).1 (comp_ne₁ hp hv)
    · have hj : j < τs.length := by simpa using h₁
      simpa using (ih j hj hl ht hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).2 (comp_ne₂ hp hv)
    · have hi' : i < αs.length := by simpa [hlenα] using hi
      simp only [BCLeaf.argSks, List.append_eq] at h₁ h₂ ⊢
      simp only [N.1, N'.1, List.getElem_map]
      simpa using (hl _ _ (hlα i hi')).of_compose_bwd hp
    · have hj : j < τs.length := by simpa using h₁
      simpa using (ih j hj hl ht hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).2 (comp_ne₃ hp hv)
    · have hj : j < τs.length := by simpa using h₁
      simpa using (ih j hj hl ht hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).1 (comp_ne₄ hp hv)
  | cons hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    refine ⟨fun hp => .con (by simp) fun i h₁ h₂ => ?_, fun hp => .con (by simp) fun i h₁ h₂ => ?_⟩
    · simpa using (ih i (by simpa using h₁) hl ht hFtr (hR.cons_inv i _)).1 hp
    · simpa using (ih i (by simpa using h₁) hl ht hFtr (hR.cons_inv i _)).2 hp
  | fnPtr hv => subst hv; exact hFtr _ _ hR.toWfDeclTy_fnPtr ⟨_, _, _, _, rfl⟩
  | bot hv => subst hv; simp only [shareR]; exact ⟨fun _ => .eq, fun _ => .eq⟩

/-- The translation of a template at two argument packs with equivalent atoms and arguments related both ways. -/
theorem trT [AdtsDecls D] (hD : D.WellFormed) {T_d : TypeDecl} {E : Finset Lifetime}
    {lft lft' : Option Lifetime → A} {shp : String → Shape} {ty ty' : String → Sh A}
    {ck ck' : String → Ty} {ca ca' : String → List A} {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hck : ∀ a, (ca a).length = (ck a).slots.length) (hck' : ∀ a, (ca' a).length = (ck' a).slots.length) (hsil : SilB bs) (hhol : HolB bs) (h0 : lft none = lft' none)
    (hl : ∀ α u, w ≤ u → (dead u (lft α) ↔ dead u (lft' α)))
    (ht : ∀ a, Cg D bs w (ty a) (ty' a)) (ht' : ∀ a, Cg D bs w (ty' a) (ty a))
    (hpin : ∀ a, (ty a).pinOf = Option.none) (hpin' : ∀ a, (ty' a).pinOf = Option.none)
    (hFtr : ∀ (q : Variance) (F : Ty), WfDeclTy D q T_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      Cg D bs w (shareR lft shp ck ca ty sym F) (shareR lft' shp ck' ca' ty' sym F) ∧
        Cg D bs w (shareR lft' shp ck' ca' ty' sym F) (shareR lft shp ck ca ty sym F))
    {p : Variance} {υ : Ty} (h : WfVariance D p T_d υ) (hR : WfDeclTyEx D p T_d E υ) :
    Cg D bs w (shareR lft shp ck ca ty sym υ) (shareR lft' shp ck' ca' ty' sym υ) ∧
      Cg D bs w (shareR lft' shp ck' ca' ty' sym υ) (shareR lft shp ck ca ty sym υ) := by
  have hl' : ∀ α u, w ≤ u → (dead u (lft' α) ↔ dead u (lft α)) := fun α u hu => (hl α u hu).symm
  induction h with
  | lit hv | bot hv => subst hv; simp only [shareR]; exact ⟨.eq, .eq⟩
  | fnPtr hv => subst hv; exact hFtr _ _ hR.toWfDeclTy_fnPtr ⟨_, _, _, _, rfl⟩
  | var hi hv => subst hv; simp only [shareR]; exact ⟨ht _, ht' _⟩
  | tuple hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    exact ⟨.tuple (by simp) fun i h₁ h₂ => by simpa using (ih i (by simpa using h₁) hFtr (hR.tuple_inv i _)).1,
      .tuple (by simp) fun i h₁ h₂ => by simpa using (ih i (by simpa using h₁) hFtr (hR.tuple_inv i _)).2⟩
  | cons hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    exact ⟨.con (by simp) fun i h₁ h₂ => by simpa using (ih i (by simpa using h₁) hFtr (hR.cons_inv i _)).1,
      .con (by simp) fun i h₁ h₂ => by simpa using (ih i (by simpa using h₁) hFtr (hR.cons_inv i _)).2⟩
  | @mutBorrow p T_d v α τ_p τ_c hv _ _ _ ihp ihc =>
    subst hv
    have ihp := ihp hFtr hR.mutBorrow_inv_promise
    have ihc := ihc hFtr hR.mutBorrow_inv_cur
    simp only [shareR, toFree?_do]
    exact ⟨.ptr (.edit (fun u hu => (hl α u hu).1) ihc.1 ihp.2) rfl,
      .ptr (.edit (fun u hu => (hl α u hu).2) ihc.2 ihp.1) rfl⟩
  | @shrBorrow p T_d v α τ hv _ _ ih =>
    subst hv
    have ih := ih hFtr hR.shrBorrow_inv
    simp only [shareR, toFree?_do]
    exact ⟨.ptr (.read (fun u hu => (hl α u hu).1) ih.1) rfl, .ptr (.read (fun u hu => (hl α u hu).2) ih.2) rfl⟩
  | @resBorrow p T_d v α β τ_p τ_f hv _ _ _ _ ihp ihf =>
    subst hv
    obtain ⟨hRp, hRf⟩ := hR.resBorrow_inv
    have ihp := ihp hFtr hRp; have ihf := ihf hFtr hRf
    simp only [shareR, toFree?_do]
    exact ⟨.ptr (.loan (fun u hu => (hl α u hu).2) (.edit (fun u hu => (hl β u hu).1) ihp.1 ihf.2)) rfl,
      .ptr (.loan (fun u hu => (hl α u hu).1) (.edit (fun u hu => (hl β u hu).2) ihp.2 ihf.1)) rfl⟩
  | @mutLoan p T_d v α τ hv _ _ ih =>
    subst hv
    have ih := ih hFtr hR.mutLoan_inv
    simp only [shareR, toFree?_do]
    exact ⟨.loan (fun u hu => (hl α u hu).2) ih.1, .loan (fun u hu => (hl α u hu).1) ih.2⟩
  | @shrLoan p T_d v α τ hv _ _ ih =>
    subst hv
    have ih := ih hFtr hR.shrLoan_inv
    simp only [shareR, toFree?_do]
    exact ⟨.show (fun u hu => (hl α u hu).2) ih.1, .show (fun u hu => (hl α u hu).1) ih.2⟩
  | @resLoan p T_d v α β τ_p τ_c τ_f hv _ _ _ _ _ ihp ihc ihf =>
    subst hv
    obtain ⟨hRp, hRc, hRf⟩ := hR.resLoan_inv
    have ihp := ihp hFtr hRp; have ihc := ihc hFtr hRc; have ihf := ihf hFtr hRf
    simp only [shareR, toFree?_do]
    split
    · have c₁ : Cg D bs w (.life .none (lft β) (shareR lft shp ck ca ty sym τ_f))
          (.life .none (lft' β) (shareR lft' shp ck' ca' ty' sym τ_f)) := .loan (fun u hu => (hl β u hu).2) ihf.1
      have c₂ : Cg D bs w (.life .none (lft' β) (shareR lft' shp ck' ca' ty' sym τ_f))
          (.life .none (lft β) (shareR lft shp ck ca ty sym τ_f)) := .loan (fun u hu => (hl β u hu).1) ihf.2
      exact ⟨.reserve (fun u hu => (hl α u hu).1) ihc.1 ihp.2 c₁ (fun _ _ => c₁.silent hsil hhol) id,
        .reserve (fun u hu => (hl α u hu).2) ihc.2 ihp.1 c₂ (fun _ _ => c₂.silent hsil hhol) id⟩
    · exact ⟨.eq, .eq⟩
  | @box p T_d v τ hv _ ih =>
    subst hv
    have ih := ih hFtr hR.box_inv
    simp only [shareR]
    exact ⟨.ptr ih.1 (pinOf_shareR hpin' τ), .ptr ih.2 (pinOf_shareR hpin τ)⟩
  | @adt p T_d v Υ U_d αs τs hv hd hlenα hlenτ _ _ ih =>
    subst hv
    have hR0 : WfDeclTy D p T_d (.adt Υ (αs.map LftVar.ofOpt) τs) := hR.toWfDeclTy_adt
    simp only [shareR, shareRs_eq, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt]
    rw [← h0]
    have pins : ∀ {f : Option Lifetime → A} {k : String → Ty} {c : String → List A} {g : String → Sh A},
        (∀ a, (g a).pinOf = Option.none) →
        ∀ σ ∈ τs.map (shareR f shp k c g sym), σ.pinOf = Option.none := fun hg σ hσ => by
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
      exact pinOf_shareR hg τ
    have N := declLfts_app (l := αs.map lft) (codeAtoms_len hck sym lft τs)
    have N' := declLfts_app (l := αs.map lft') (codeAtoms_len hck' sym lft' τs)
    have nest : ∀ q F, WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
        ∃ G, WfDeclTy D (p.compose q) T_d G ∧ (∃ n C τs τ, G = .fnPtr n C τs τ) ∧
          (∀ {ty₁ : String → Sh A} (σs : List (Sh A)),
            shareR (declLft U_d (lft none) ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).take
                ((αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs).length -
                  declCodeLen ((packI lft shp ck ca sym hck).argSks τs))))
              (declShp U_d (τs.map (packI lft shp ck ca sym hck).shapeOf))
              (declCk U_d ((packI lft shp ck ca sym hck).argSks τs))
              (declCa U_d ((packI lft shp ck ca sym hck).argSks τs) (αs.map lft ++ (packI lft shp ck ca sym hck).argAtoms τs))
              (declTy U_d (τs.map (packI lft shp ck ca sym hck).shapeOf) σs) (fun _ _ => default) F =
            shareR lft shp ck ca ty₁ sym G) ∧
          (∀ {ty₁ : String → Sh A} (σs : List (Sh A)),
            shareR (declLft U_d (lft none) ((αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs).take
                ((αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs).length -
                  declCodeLen ((packI lft' shp ck' ca' sym hck').argSks τs))))
              (declShp U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf))
              (declCk U_d ((packI lft' shp ck' ca' sym hck').argSks τs))
              (declCa U_d ((packI lft' shp ck' ca' sym hck').argSks τs) (αs.map lft' ++ (packI lft' shp ck' ca' sym hck').argAtoms τs))
              (declTy U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf) σs) (fun _ _ => default) F =
            shareR lft' shp ck' ca' ty₁ sym G) := fun q F hF hfn => by
      obtain ⟨G, hW, hG, he⟩ := fnDecl_nested hD hd hlenτ.symm hR0 hF hfn
      refine ⟨G, hW, hG, fun {ty₁} σs => he hck, fun {ty₁} σs => ?_⟩
      have h' := he (lft := lft') (shp := shp) (ck := ck') (ca := ca') (ty := ty₁) (sym := sym) (ty' := declTy U_d (τs.map (packI lft' shp ck' ca' sym hck').shapeOf) σs) hck'
      rw [← h0] at h'
      exact h'
    refine ⟨.nomT hd hsil hhol N.2 N'.2 (by simp only [BCLeaf.argSks, List.append_eq]; rw [N.1, N'.1]; simp) (by simp) (fun i h₁ h₂ hi u hu => ?_) (fun j h₁ h₂ => ?_)
      (fun j h₁ h₂ => ?_) (pins hpin) (pins hpin')
      (fun q F hF hfn => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e _) (e' _)).mpr (hFtr _ _ hW hG).1)
      (fun q F hF hfn => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e' _) (e _)).mpr (hFtr _ _ hW hG).2),
      .nomT hd hsil hhol N'.2 N.2 (by simp only [BCLeaf.argSks, List.append_eq]; rw [N.1, N'.1]; simp) (by simp) (fun i h₁ h₂ hi u hu => ?_) (fun j h₁ h₂ => ?_)
      (fun j h₁ h₂ => ?_) (pins hpin') (pins hpin)
      (fun q F hF hfn => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e' _) (e _)).mpr (hFtr _ _ hW hG).2)
      (fun q F hF hfn => by
        obtain ⟨G, hW, hG, e, e'⟩ := nest q F hF hfn
        exact (congrArg₂ (Cg D bs w) (e _) (e' _)).mpr (hFtr _ _ hW hG).1)⟩
    · have hi' : i < αs.length := by simpa [hlenα] using hi
      simp only [BCLeaf.argSks, List.append_eq] at h₁ h₂ ⊢
      simp only [N.1, N'.1, List.getElem_map]
      simpa using hl _ u hu
    · simpa using (ih j (by simpa using h₁) hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).1
    · simpa using (ih j (by simpa using h₁) hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).2
    · have hi' : i < αs.length := by simpa [hlenα] using hi
      simp only [BCLeaf.argSks, List.append_eq] at h₁ h₂ ⊢
      simp only [N.1, N'.1, List.getElem_map]
      simpa using hl' _ u hu
    · simpa using (ih j (by simpa using h₁) hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).2
    · simpa using (ih j (by simpa using h₁) hFtr (WfDeclTyEx.of_wfDeclTy ((hR0.adt_inv hd).2.2.2 j _) hR.disj)).1

end Transl

section Fields
variable {D : DeclCtx} {bs : Rel W A BCLeaf Shape} {w : W}

theorem getD_lt {α : Type*} {l : List α} {n : Nat} (d : α) (h : n < l.length) : l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_ge {α : Type*} {l : List α} {n : Nat} (d : α) (h : l.length ≤ n) : l.getD n d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem lftIdx_spec {T_d : TypeDecl} {β : Lifetime} {k : Nat} (h : T_d.lftIdx β = some k) :
    ∃ hk : k < T_d.lifetimes.length, T_d.lifetimes[k].name = β := by
  obtain ⟨hk, he, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨by simpa using hk, by simpa using he⟩

theorem tyIdx_self {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {i : Nat}
    (hi : i < T_d.typeVars.length) : T_d.tyIdx T_d.typeVars[i].name = some i := by
  obtain ⟨j, hj⟩ := tyIdx_of_bound (T_d := T_d) (a := T_d.typeVars[i].name)
    (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
  obtain ⟨hj1, hje, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  have h2 : i < (T_d.typeVars.map TyVarBinder.name).length := by simpa using hi
  have hij : j = i := (hnd.getElem_inj_iff (hi := hj1) (hj := h2)).1 (by simpa using hje)
  rw [hj, hij]

/-- The atoms of two nominal nodes related by the declared variances, read through the declaration. -/
theorem packV_lft {U_d : TypeDecl} (hnd : (U_d.lifetimes.map LftBinder.name).Nodup) {a₀ : A} {as as' : List A}
    (hlα : as.length = as'.length)
    (hα : ∀ i (h₁ : i < as.length) (h₂ : i < as'.length), i < U_d.lifetimes.length →
      AtomV (U_d.lftVariance i) w as[i] as'[i]) :
    ∀ α q, LftVariance U_d α q → AtomV q w (declLft U_d a₀ as α) (declLft U_d a₀ as' α) := by
  rintro (_ | β) q hq
  · exact AtomV.refl _ _ _
  · simp only [declLft]
    split
    · rename_i k hk
      obtain ⟨hk1, hkn⟩ := lftIdx_spec hk
      by_cases hka : k < as.length
      · rw [getD_lt _ hka, getD_lt _ (hlα ▸ hka)]
        rcases hq with hnb | ⟨i, hi, var, he, hqv⟩
        · exfalso
          apply hnb
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hk1, hkn⟩
        · have h1 : i < (U_d.lifetimes.map LftBinder.name).length := by simpa using hi
          have h2 : k < (U_d.lifetimes.map LftBinder.name).length := by simpa using hk1
          have hik : i = k := (hnd.getElem_inj_iff (hi := h1) (hj := h2)).1 (by simp [he, hkn])
          subst hik
          have hv : U_d.lftVariance i = var := by simp [TypeDecl.lftVariance, List.getElem?_eq_getElem hi, he]
          have := hα i hka (hlα ▸ hka) (by simpa using h1)
          rw [hv] at this
          exact this.of_le hqv
      · rw [getD_ge _ (not_lt.1 hka), getD_ge _ (hlα ▸ not_lt.1 hka)]
        exact AtomV.refl _ _ _
    · exact AtomV.refl _ _ _

/-- The arguments of two nominal nodes related by the declared variances, read through the declaration. -/
theorem packV_ty {U_d : TypeDecl} (hnd : (U_d.typeVars.map TyVarBinder.name).Nodup) {ss : List Shape}
    {σs σs' : List (Sh A)} (hlσ : σs.length = σs'.length)
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .contravariant →
      Cg D bs w σs[j] σs'[j])
    (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .covariant →
      Cg D bs w σs'[j] σs[j]) :
    ∀ i (hi : i < U_d.typeVars.length),
      (U_d.typeVars[i].variance ≠ .contravariant →
        Cg D bs w (declTy U_d ss σs U_d.typeVars[i].name) (declTy U_d ss σs' U_d.typeVars[i].name)) ∧
      (U_d.typeVars[i].variance ≠ .covariant →
        Cg D bs w (declTy U_d ss σs' U_d.typeVars[i].name) (declTy U_d ss σs U_d.typeVars[i].name)) := by
  intro i hi
  have hv : U_d.tyVarVariance i = U_d.typeVars[i].variance := by
    simp [TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi]
  simp only [declTy, tyIdx_self hnd hi]
  by_cases hiσ : i < σs.length
  · rw [getD_lt _ hiσ, getD_lt _ (hlσ ▸ hiσ)]
    exact ⟨fun h => hf i hiσ _ (hv ▸ h), fun h => hb i hiσ _ (hv ▸ h)⟩
  · rw [getD_ge _ (not_lt.1 hiσ), getD_ge _ (hlσ ▸ not_lt.1 hiσ)]
    exact ⟨fun _ => .eq, fun _ => .eq⟩

theorem pinOf_declTy {T_d : TypeDecl} {ss : List Shape} {σs : List (Sh A)}
    (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (a : String) : (declTy T_d ss σs a).pinOf = Option.none := by
  simp only [declTy]
  split
  · rename_i j _
    rw [List.getD_eq_getElem?_getD]
    cases h : σs[j]? with
    | none => rfl
    | some σ => exact hp σ (List.mem_of_getElem? h)
  · rfl

theorem packT_lft {T_d : TypeDecl} {a₀ : A} {as as' : List A} (hlα : as.length = as'.length)
    (hα : ∀ i (h₁ : i < as.length) (h₂ : i < as'.length), i < T_d.lifetimes.length → ∀ u, w ≤ u →
      (dead u as[i] ↔ dead u as'[i])) :
    ∀ α u, w ≤ u → (dead u (declLft T_d a₀ as α) ↔ dead u (declLft T_d a₀ as' α)) := by
  rintro (_ | β) u hu
  · exact Iff.rfl
  · simp only [declLft]
    split
    · rename_i k hk
      by_cases hka : k < as.length
      · rw [getD_lt _ hka, getD_lt _ (hlα ▸ hka)]
        exact hα k hka _ (lftIdx_spec hk).1 u hu
      · rw [getD_ge _ (not_lt.1 hka), getD_ge _ (hlα ▸ not_lt.1 hka)]
    · exact Iff.rfl

theorem packT_ty {T_d : TypeDecl} {ss : List Shape} {σs σs' : List (Sh A)} (hlσ : σs.length = σs'.length)
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), Cg D bs w σs[j] σs'[j]) (a : String) :
    Cg D bs w (declTy T_d ss σs a) (declTy T_d ss σs' a) := by
  simp only [declTy]
  split
  · rename_i j _
    by_cases hj : j < σs.length
    · rw [getD_lt _ hj, getD_lt _ (hlσ ▸ hj)]
      exact hf j hj _
    · rw [getD_ge _ (not_lt.1 hj), getD_ge _ (hlσ ▸ not_lt.1 hj)]
      exact .eq
  · exact .eq

theorem blocks_exact : ∀ (ns : List Nat) {l : List A}, l.length = ns.sum →
    (List.blocks ns l).map List.length = ns
  | [], _, _ => rfl
  | n :: ns, l, h => by
    simp only [List.sum_cons] at h
    simp only [List.blocks, List.map_cons, List.length_take, List.cons.injEq]
    exact ⟨by omega, blocks_exact ns (by simp [h])⟩

theorem declCa_slots {U_d : TypeDecl} {sks : List Ty} {as : List A} (h : declCodeLen sks ≤ as.length) (a : String) :
    (declCa U_d sks as a).length = (declCk U_d sks a).slots.length := by
  simp only [declCa, declCk]
  split
  · rename_i j _
    have e := blocks_exact (sks.map fun sk => sk.slots.length) (l := as.drop (as.length - declCodeLen sks))
      (by simp only [List.length_drop, declCodeLen] at h ⊢; omega)
    have := congrArg (fun l => l.getD j 0) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
    revert this
    cases (List.blocks _ (List.drop (as.length - declCodeLen sks) as))[j]? <;> cases sks[j]? <;>
      simp [Ty.slots]
  · simp [Ty.slots]

theorem declAlts_forall₂ {R : Sh A → Sh A → Prop} {U_d : TypeDecl} {ss : List Shape} {sks sks' : List Ty} {a₀ a₀' : A}
    {as as' : List A} {σs σs' : List (Sh A)}
    (h : ∀ n (_ : n < U_d.constructors.length), ∀ υ ∈ (U_d.ctor n).types,
      R (shareR (declLft U_d a₀ (as.take (as.length - declCodeLen sks))) (declShp U_d ss) (declCk U_d sks)
          (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) υ)
        (shareR (declLft U_d a₀' (as'.take (as'.length - declCodeLen sks'))) (declShp U_d ss) (declCk U_d sks')
          (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) υ)) :
    List.Forall₂ (fun a a' => a.1 = a'.1 ∧ List.Forall₂ R a.2 a'.2) (declAlts U_d ss sks a₀ as σs)
      (declAlts U_d ss sks' a₀' as' σs') := by
  unfold declAlts
  refine forall₂_of_getElem (by simp) fun n h₁ h₂ => ?_
  have hn : n < U_d.constructors.length := by simpa using h₁
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn]
  simp only [List.getElem_mapIdx]
  refine ⟨by simp, ?_⟩
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun υ hυ => h n hn υ (hc ▸ hυ)

theorem packV_lftExists {U_d : TypeDecl} (C : Constructor) (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    {a₀ : A} {as as' : List A} (γs : Fin C.exists.length → A) (hlα : as.length = as'.length)
    (hα : ∀ i (h₁ : i < as.length) (h₂ : i < as'.length), i < U_d.lifetimes.length →
      AtomV (U_d.lftVariance i) w as[i] as'[i]) :
    ∀ α q, LftVariance U_d α q → AtomV q w (declLftExists U_d C a₀ as γs α) (declLftExists U_d C a₀ as' γs α) := by
  rintro (_ | β) q hq
  · exact AtomV.refl _ _ _
  · simp only [declLftExists]
    cases hk : U_d.lftIdx β with
    | some k =>
      have h := packV_lft (a₀ := a₀) hnd hlα hα (some β) q hq
      simpa [declLft, hk] using h
    | none => exact AtomV.refl _ _ _

theorem packT_lftExists {T_d : TypeDecl} (C : Constructor) {a₀ : A} {as as' : List A}
    (γs : Fin C.exists.length → A) (hlα : as.length = as'.length)
    (hα : ∀ i (h₁ : i < as.length) (h₂ : i < as'.length), i < T_d.lifetimes.length → ∀ u, w ≤ u →
      (dead u as[i] ↔ dead u as'[i])) :
    ∀ α u, w ≤ u → (dead u (declLftExists T_d C a₀ as γs α) ↔ dead u (declLftExists T_d C a₀ as' γs α)) := by
  rintro (_ | β) u hu
  · exact Iff.rfl
  · simp only [declLftExists]
    cases hk : T_d.lftIdx β with
    | some k =>
      have h := packT_lft (a₀ := a₀) hlα hα (some β) u hu
      simpa [declLft, hk] using h
    | none => exact Iff.rfl

theorem shareR_declLftExists_fnPtr {U_d : TypeDecl} {C : Constructor} {a₀ : A} {as : List A}
    {γs : Fin C.exists.length → A} {shp : String → Shape} {ck : String → Ty} {ca : String → List A}
    {ty : String → Sh A} {sym : SymbolicId → Literal.Ty → Literal.Val} {q : Variance} {F : Ty}
    (hF : WfDeclTy D q U_d F) (hfn : ∃ n C' τs τ, F = .fnPtr n C' τs τ) :
    shareR (declLftExists U_d C a₀ as γs) shp ck ca ty sym F =
      shareR (declLft U_d a₀ as) shp ck ca ty sym F := by
  obtain ⟨n, C', τs, τ, rfl⟩ := hfn
  simp only [shareR, Share.fn.injEq, true_and, and_true]
  refine Ty.atomsIn_congr_lft _ _ fun x hx => ?_
  rcases x with _ | β
  · rfl
  · have hβ := Ty.mem_lifetimes_of_slot_resolve sym _ hx
    have hb : β ∈ U_d.lifetimes.map LftBinder.name := by
      simpa [TypeDecl.boundLifetimes] using hF.lftScoped β hβ
    have hsome : ∃ k, U_d.lftIdx β = some k := by
      cases e : U_d.lftIdx β with
      | some k => exact ⟨k, rfl⟩
      | none => exact absurd (List.findIdx?_eq_none_iff.1 e β hb) (by simp)
    obtain ⟨k, hk⟩ := hsome
    simp [declLftExists, declLft, hk]

theorem declAltsEx_forall₂ {R : Sh A → Sh A → Prop} {U_d : TypeDecl} {ss : List Shape} {sks sks' : List Ty}
    {a₀ a₀' : A} {as as' : List A} {σs σs' : List (Sh A)}
    (h : ∀ n (_ : n < U_d.constructors.length) (γs : Fin (U_d.ctor n).exists.length → A),
      ∀ υ ∈ (U_d.ctor n).types,
        R (shareR (declLftExists U_d (U_d.ctor n) a₀ (as.take (as.length - declCodeLen sks)) γs)
            (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) υ)
          (shareR (declLftExists U_d (U_d.ctor n) a₀' (as'.take (as'.length - declCodeLen sks')) γs)
            (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) υ)) :
    List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
        ∀ γs : Fin alt.exCount → A, List.Forall₂ R (alt.inst γs) (alt'.inst (hm ▸ γs)))
      (declAltsEx U_d ss sks a₀ as σs) (declAltsEx U_d ss sks' a₀' as' σs') := by
  refine forall₂_of_getElem (by simp [declAltsEx]) fun n h₁ h₂ => ?_
  have hn : n < U_d.constructors.length := by simpa [declAltsEx] using h₁
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn]
  rw [declAltsEx_getElem U_d ss sks a₀ as σs hn, declAltsEx_getElem U_d ss sks' a₀' as' σs' hn]
  refine ⟨rfl, rfl, fun γs => ?_⟩
  rw [declAltsEx_inst U_d ss sks a₀ as σs hn γs, declAltsEx_inst U_d ss sks' a₀' as' σs' hn γs]
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun υ hυ => ?_
  have hC : ∀ (C : Constructor) (e : C = U_d.ctor n) (γs : Fin C.exists.length → A), υ ∈ C.types →
      R (shareR (declLftExists U_d C a₀ (as.take (as.length - declCodeLen sks)) γs)
          (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) υ)
        (shareR (declLftExists U_d C a₀' (as'.take (as'.length - declCodeLen sks')) γs)
          (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) υ) := by
    rintro C rfl γs hυ'; exact h n hn γs υ hυ'
  exact hC U_d.constructors[n] hc γs hυ

theorem unfoldEx_adt [AdtsDecls D] {U : String} {U_d : TypeDecl} (hU : D.HasTypeDecl U U_d) (ss : List Shape)
    (a₀ : A) (as : List A) (σs : List (Sh A)) :
    Leaf.unfoldEx (Shape.adt U ss) kc (a₀ :: as) σs = declAltsEx U_d ss kc.argSks a₀ as σs := by
  show nomUnfoldEx _ _ _ _ = _
  simp only [nomUnfoldEx, AdtsDecls.decl_of hU]

/-- The existential fields of two nominal nodes related by the declared variances. -/
theorem fieldsVEx [AdtsDecls D] (hD : D.WellFormed) {U : String} {U_d : TypeDecl} {ss : List Shape} {sks sks' : List Ty} {a₀ : A}
    {as as' : List A} {σs σs' : List (Sh A)} (hU : D.HasTypeDecl U U_d)
    (hc : declCodeLen sks ≤ as.length) (hc' : declCodeLen sks' ≤ as'.length)
    (hlα : (declLfts sks as).length = (declLfts sks' as').length) (hlσ : σs.length = σs'.length)
    (hα : ∀ i (h₁ : i < (declLfts sks as).length) (h₂ : i < (declLfts sks' as').length), i < U_d.lifetimes.length →
      AtomV (U_d.lftVariance i) w (declLfts sks as)[i] (declLfts sks' as')[i])
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .contravariant →
      Cg D bs w σs[j] σs'[j])
    (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .covariant →
      Cg D bs w σs'[j] σs[j])
    (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
    (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .contravariant → Cg D bs w (shareR (declLft U_d a₀ (declLfts sks as)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts sks' as')) (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) F))
    (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .covariant → Cg D bs w (shareR (declLft U_d a₀ (declLfts sks' as')) (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts sks as)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
    List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
        ∀ γs : Fin alt.exCount → A, List.Forall₂ (Cg D bs w) (alt.inst γs) (alt'.inst (hm ▸ γs)))
      (declAltsEx U_d ss sks a₀ as σs) (declAltsEx U_d ss sks' a₀ as' σs') :=
  declAltsEx_forall₂ fun n hn γs υ hυ =>
    (trV hD (lft := declLftExists U_d (U_d.ctor n) a₀ (declLfts sks as) γs)
      (lft' := declLftExists U_d (U_d.ctor n) a₀ (declLfts sks' as') γs)
      (shp := declShp U_d ss) (ck := declCk U_d sks) (ck' := declCk U_d sks')
      (ca := declCa U_d sks as) (ca' := declCa U_d sks' as')
      (ty := declTy U_d ss σs) (ty' := declTy U_d ss σs') (sym := fun _ _ => default)
      (declCa_slots hc) (declCa_slots hc') rfl
      (packV_lftExists (U_d.ctor n) (hD.lookup_nodup hU).1 γs hlα hα)
      (packV_ty (hD.lookup_nodup hU).2 hlσ hf hb)
      (pinOf_declTy hp) (pinOf_declTy hp')
      (fun q F hF hfn => by
        rw [shareR_declLftExists_fnPtr (as := declLfts sks as) hF hfn,
          shareR_declLftExists_fnPtr (as := declLfts sks' as') hF hfn]
        exact ⟨hFf q F hF hfn, hFb q F hF hfn⟩)
      (hD.ctor_wfVariance hU n hυ) (WfDeclTyEx.ctor_wfDeclTyEx hD hU n hn hυ)).1 (by decide)

/-- The existential fields of two nominal nodes with equivalent atoms and arguments related both ways. -/
theorem fieldsTEx [AdtsDecls D] (hD : D.WellFormed) (hsil : SilB bs) (hhol : HolB bs) {U : String} {U_d : TypeDecl} {ss : List Shape}
    {sks sks' : List Ty} {a₀ : A} {as as' : List A} {σs σs' : List (Sh A)} (hU : D.HasTypeDecl U U_d)
    (hc : declCodeLen sks ≤ as.length) (hc' : declCodeLen sks' ≤ as'.length)
    (hlα : (declLfts sks as).length = (declLfts sks' as').length) (hlσ : σs.length = σs'.length)
    (hα : ∀ i (h₁ : i < (declLfts sks as).length) (h₂ : i < (declLfts sks' as').length), i < U_d.lifetimes.length →
      ∀ u, w ≤ u → (dead u (declLfts sks as)[i] ↔ dead u (declLfts sks' as')[i]))
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), Cg D bs w σs[j] σs'[j])
    (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), Cg D bs w σs'[j] σs[j])
    (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
    (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      Cg D bs w (shareR (declLft U_d a₀ (declLfts sks as)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts sks' as')) (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) F))
    (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      Cg D bs w (shareR (declLft U_d a₀ (declLfts sks' as')) (declShp U_d ss) (declCk U_d sks') (declCa U_d sks' as') (declTy U_d ss σs') (fun _ _ => default) F) (shareR (declLft U_d a₀ (declLfts sks as)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
    List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
        ∀ γs : Fin alt.exCount → A, List.Forall₂ (Cg D bs w) (alt.inst γs) (alt'.inst (hm ▸ γs)))
      (declAltsEx U_d ss sks a₀ as σs) (declAltsEx U_d ss sks' a₀ as' σs') :=
  declAltsEx_forall₂ fun n hn γs _ hυ =>
    (trT hD (lft := declLftExists U_d (U_d.ctor n) a₀ (declLfts sks as) γs)
      (lft' := declLftExists U_d (U_d.ctor n) a₀ (declLfts sks' as') γs)
      (shp := declShp U_d ss) (ck := declCk U_d sks) (ck' := declCk U_d sks')
      (ca := declCa U_d sks as) (ca' := declCa U_d sks' as')
      (ty := declTy U_d ss σs) (ty' := declTy U_d ss σs') (sym := fun _ _ => default)
      (declCa_slots hc) (declCa_slots hc') hsil hhol rfl
      (packT_lftExists (U_d.ctor n) γs hlα hα)
      (packT_ty hlσ hf) (packT_ty hlσ.symm fun j h₁ h₂ => hb j h₂ h₁)
      (pinOf_declTy hp) (pinOf_declTy hp')
      (fun q F hF hfn => by
        rw [shareR_declLftExists_fnPtr (as := declLfts sks as) hF hfn,
          shareR_declLftExists_fnPtr (as := declLfts sks' as') hF hfn]
        exact ⟨hFf q F hF hfn, hFb q F hF hfn⟩)
      (hD.ctor_wfVariance hU n hυ) (WfDeclTyEx.ctor_wfDeclTyEx hD hU n hn hυ)).1

end Fields

section Heads
variable {le : Rel W A BCLeaf Shape} {v : W}

theorem matchR_hollow {x y : Sh A} (hl : x.layout = y.layout) (hy : y.hollow (dead v)) :
    (x.hdR (dead v)).MatchR le v (y.hdR (dead v)) :=
  .inl ⟨by rw [Share.hollow_hdR]; exact hy, by rw [Share.layout_hdR, Share.layout_hdR]; exact hl⟩

theorem matchR_absurd {h : Head A BCLeaf Shape} {L : Layout Shape} (hl : h.layout = L) :
    (Head.absurd L).MatchR le v h := .inr hl

theorem alts_matchR {b : Shape} {alts alts' : List (Nat × List (Sh A))}
    (h : List.Forall₂ (fun a a' => a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2) alts alts') :
    ((Share.variant b alts).hdR (dead v)).MatchR le v ((Share.variant b alts').hdR (dead v)) := by
  rcases alts with _ | ⟨x, xs⟩ <;> rcases alts' with _ | ⟨y, ys⟩
  · exact matchR_absurd rfl
  · cases h
  · cases h
  · exact .inr ⟨rfl, fun a ha => forall₂_exists_of_mem h ha⟩

theorem alts_match {b : Shape} {alts alts' : List (Nat × List (Sh A))}
    (h : List.Forall₂ (fun a a' => a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2) alts alts') :
    ((Share.variant b alts).hd (dead v)).Match le v ((Share.variant b alts').hd (dead v)) := by
  rcases alts with _ | ⟨x, xs⟩ <;> rcases alts' with _ | ⟨y, ys⟩
  · exact Head.absurd_match.2 rfl
  · cases h
  · cases h
  · exact (Head.match_variant' rfl).2 ⟨_, rfl, fun a ha => forall₂_exists_of_mem h ha⟩

private theorem allZero_eq_of_forall₂ {nalts nalts' : List (NomAlt A BCLeaf Shape)}
    (h : List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
      ∀ γs : Fin alt.exCount → A, List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))) nalts nalts') :
    NomAlt.allZero nalts = NomAlt.allZero nalts' := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    obtain ⟨_, hm, _⟩ := hr
    simp only [NomAlt.allZero, List.all_cons, hm]
    exact congrArg _ ih

theorem nomAlts_matchR {b : Shape} {nalts nalts' : List (NomAlt A BCLeaf Shape)}
    (h : List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
      ∀ γs : Fin alt.exCount → A, List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))) nalts nalts') :
    (Head.ofNomAlts b nalts).MatchR le v (Head.ofNomAlts b nalts') := by
  have hz := allZero_eq_of_forall₂ h
  rcases nalts with _ | ⟨x, xs⟩ <;> rcases nalts' with _ | ⟨y, ys⟩
  · exact matchR_absurd rfl
  · cases h
  · cases h
  · simp only [Head.ofNomAlts, hz]
    split_ifs with h0
    · refine .inr ⟨rfl, fun a ha => ?_⟩
      obtain ⟨alt, halt, ha0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha
      obtain ⟨alt', halt', etag, hm, hf⟩ := forall₂_exists_of_mem h halt
      have ha0' : alt'.exCount = 0 := hm.symm.trans ha0
      have hinst := hf (fun i => (ha0 ▸ i).elim0)
      rw [NomAlt.inst_zero ha0'] at hinst
      exact ⟨(alt'.tag, alt'.inst0 ha0'), NomAlt.mem_toPlain_iff.2 ⟨alt', halt', ha0', rfl⟩, etag, hinst⟩
    · exact .inr ⟨rfl, fun alt halt => forall₂_exists_of_mem h halt⟩

theorem nomAlts_match {b : Shape} {nalts nalts' : List (NomAlt A BCLeaf Shape)}
    (h : List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
      ∀ γs : Fin alt.exCount → A, List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))) nalts nalts') :
    (Head.ofNomAlts b nalts).Match le v (Head.ofNomAlts b nalts') := by
  have hz := allZero_eq_of_forall₂ h
  rcases nalts with _ | ⟨x, xs⟩ <;> rcases nalts' with _ | ⟨y, ys⟩
  · exact Head.absurd_match.2 rfl
  · cases h
  · cases h
  · simp only [Head.ofNomAlts, hz]
    split_ifs with h0
    · refine (Head.match_variant' rfl).2 ⟨_, rfl, fun a ha => ?_⟩
      obtain ⟨alt, halt, ha0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha
      obtain ⟨alt', halt', etag, hm, hf⟩ := forall₂_exists_of_mem h halt
      have ha0' : alt'.exCount = 0 := hm.symm.trans ha0
      have hinst := hf (fun i => (ha0 ▸ i).elim0)
      rw [NomAlt.inst_zero ha0'] at hinst
      exact ⟨(alt'.tag, alt'.inst0 ha0'), NomAlt.mem_toPlain_iff.2 ⟨alt', halt', ha0', rfl⟩, etag, hinst⟩
    · exact (Head.match_nom' rfl).2 (.inr (.inr ⟨_, rfl, fun alt halt => forall₂_exists_of_mem h halt⟩))

end Heads

section Steps
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
include hD

/-- The reader's step of `Cg`: at every later world, the reader's heads match, components in `Cg` or in `≤ʳ`. -/
theorem Cg.stepR {bs : Rel W A BCLeaf Shape} (hbs : ∀ w x y, bs w x y → w ⊩ x ≤ʳ y)
    (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y) {w : W} {x y : Sh A} (h : Cg D bs w x y) :
    ∀ v, w ≤ v → (x.hdR (dead v)).MatchR (fun u x y => Cg D bs u x y ∨ u ⊩ x ≤ʳ y) v (y.hdR (dead v)) := by
  have F : ∀ {v : W} {x y : Sh A}, w ≤ v → Cg D bs w x y → Cg D bs v x y :=
    fun hv h => h.future (fun x y => hmono _ _ x y hv) hv
  have L : ∀ {x y : Sh A}, Cg D bs w x y → x.layout = y.layout :=
    fun h => h.layout_eq fun x y g => layout_eq_of_leR (hbs _ x y g)
  induction h with
  | base h => exact fun v hv => Head.matchR_mono (fun _ _ _ g => .inr g) (leR_iff.1 (hbs _ _ _ h) v hv)
  | eq => exact fun v hv => Head.matchR_mono (fun _ _ _ g => .inr g) (leR_iff.1 (leR_refl _ _) v hv)
  | tuple hlen hc _ => exact fun v hv => .inr (forall₂_of_getElem hlen fun i h₁ h₂ => .inl (F hv (hc i h₁ h₂)))
  | con hlen hc _ =>
    exact fun v hv => alts_matchR (.cons ⟨rfl, forall₂_of_getElem hlen fun i h₁ h₂ => .inl (F hv (hc i h₁ h₂))⟩ .nil)
  | ptr hc hpin _ => exact fun v hv => .inr ⟨rfl, .inl hpin, .inl (.inl (F hv hc))⟩
  | @loan a a' σ σ' ha hc ih =>
    intro v hv
    by_cases hd' : dead v a' = true
    · have hd := ha v hv hd'
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left hd']
      exact ih v hv
    · exact matchR_hollow (by simpa using L hc) (by simp [Share.hollow, hd'])
  | «show» ha hc ih => intro v hv; rw [Share.hdR_show, Share.hdR_show]; exact ih v hv
  | @edit a a' C C' P P' L₀ ha hC hP =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchR_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchR_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, Share.hollow, ↓reduceIte]
        exact .inr ⟨rfl, .inl (F hv hC), (L hP).symm, .inl .eq, fun u hu h => ha u (hv.trans hu) h⟩
  | @reserve a a' C C' P P' σ σ' ha hC hP hσ hsil _ _ _ ihσ =>
    intro v hv
    by_cases hd : dead v a = true
    · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left (ha v hv hd)]
      exact ihσ v hv
    · by_cases hs : σ.hollow (dead v) = true
      · have hs' := hσ.hollow (fun _ _ _ g u hu hx => hollow_of_leR (leR_mono (hbs _ _ _ g) hu) hx) v hv hs
        by_cases hd' : dead v a' = true
        · exact matchR_hollow (by simpa using L hσ) (by simp [Share.hollow, hd', hs'])
        rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, ite_eq_left hs, ite_eq_left hs']
        exact .inr ⟨L hσ, .inl (F hv hC), (L hP).symm, .inl (F hv hσ), fun u hu h => ha u (hv.trans hu) h⟩
      · have e : (Share.life (.edit C P) a σ).hdR (dead v) = .absurd σ.layout := by
          rw [Share.hdR_life (by simp), ite_eq_right hd]; simp [hs]
        rw [e]
        exact matchR_absurd (by rw [Share.layout_hdR]; simpa using (L hσ).symm)
  | @read a a' T T' L₀ ha hT =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchR_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchR_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        exact .inr ⟨rfl, .inl (F hv hT)⟩
  | nil h₁ h₂ =>
    intro v hv
    simp only [Share.hdR, h₁, h₂, Head.ofNomAlts]
    exact matchR_absurd rfl
  | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchR ((fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => .inl (F hv g)⟩)
  | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchR ((fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => .inl (F hv g)⟩)

/-- **The reader's order of `Cg`**: pairs related position by position, `bs` below `≤ʳ` at the leaves, are in
    the reader's order. -/
theorem Cg.leR {bs : Rel W A BCLeaf Shape} (hbs : ∀ w x y, bs w x y → w ⊩ x ≤ʳ y)
    (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y) {w : W} {x y : Sh A} (h : Cg D bs w x y) : w ⊩ x ≤ʳ y :=
  LeR.coind (fun w x y => Cg D bs w x y ∨ w ⊩ x ≤ʳ y)
    (fun _ _ _ hr v hv => hr.elim (fun h => Cg.stepR hD hbs hmono h v hv)
      (fun h => Head.matchR_mono (fun _ _ _ g => .inr g) (leR_iff.1 h v hv))) (.inl h)

end Steps

section Nominal
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
include hD

variable {U : String} {U_d : TypeDecl} {ss : List Shape} {a₀ : A} {as as' : List A} {σs σs' : List (Sh A)} {w : W}

/-- **(A) The reader's variance of a declared type.** Two nominal nodes of a declaration, the atoms related by the declared lifetime variances and the arguments by the
    declared type variances in the reader's order, are in the reader's order. -/
theorem nom_leR_nom {kc kc' : BCLeaf} (hU : D.HasTypeDecl U U_d) (hc : declCodeLen kc.argSks ≤ as.length)
    (hc' : declCodeLen kc'.argSks ≤ as'.length) (hlα : (declLfts kc.argSks as).length = (declLfts kc'.argSks as').length)
    (hlσ : σs.length = σs'.length)
    (hα : ∀ i (h₁ : i < (declLfts kc.argSks as).length) (h₂ : i < (declLfts kc'.argSks as').length),
      AtomV (U_d.lftVariance i) w (declLfts kc.argSks as)[i] (declLfts kc'.argSks as')[i])
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .contravariant →
      w ⊩ σs[j] ≤ʳ σs'[j])
    (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), U_d.tyVarVariance j ≠ .covariant →
      w ⊩ σs'[j] ≤ʳ σs[j])
    (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
    (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .contravariant → w ⊩ (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F) ≤ʳ (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F))
    (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .covariant → w ⊩ (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F) ≤ʳ (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
    w ⊩ .nom (.adt U ss) kc (a₀ :: as) σs ≤ʳ .nom (.adt U ss) kc' (a₀ :: as') σs' :=
  Cg.leR hD (bs := LeR) (fun _ _ _ g => g) (fun _ _ _ _ hv g => leR_mono g hv)
    (.nomV hU hc hc' hlα hlσ (fun i h₁ h₂ _ => hα i h₁ h₂) (fun j h₁ h₂ h => .base (hf j h₁ h₂ h))
      (fun j h₁ h₂ h => .base (hb j h₁ h₂ h)) hp hp'
      (fun q F hF hfn hq => .base (hFf q F hF hfn hq)) (fun q F hF hfn hq => .base (hFb q F hF hfn hq)))

end Nominal

section Fields
variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx} {ι : Interp A} {w : W}

theorem atomV_of_lftComp {Γ : LftCtx} {q : Variance} {α β : Option Lifetime} (hm : Models ι.lft Γ w)
    (h : LftComp Γ q α β) : AtomV q w (ι.lft α) (ι.lft β) := by
  cases q
  · exact ⟨fun _ => hm.le h, fun h => (h rfl).elim⟩
  · exact ⟨fun h => (h rfl).elim, fun _ => hm.le h⟩
  · exact ⟨fun _ => hm.le h.2, fun _ => hm.le h.1⟩

theorem adtMode_ne_shared {T_d : TypeDecl} {j : Nat} {m : SubtypeMode} (h : m ≠ .shared) :
    T_d.adtMode j m ≠ .shared := by
  unfold TypeDecl.adtMode; split <;> simp_all

end Fields

section NomI
variable {W A : Type} [Worlds W A] {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {ι : Interp A} {w : W}
  {U : String} {U_d : TypeDecl} {ss : List Shape} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}

include hD in
/-- The reader's variance of the nominal nodes of `shareIn ι`, by the lifetime arguments and the arguments. -/
theorem nomI_leR (hU : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hα : ∀ i (h₁ : i < (αs.map ι.lft).length) (h₂ : i < (αs'.map ι.lft).length),
      AtomV (U_d.lftVariance i) w (αs.map ι.lft)[i] (αs'.map ι.lft)[i])
    (hf : ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      U_d.tyVarVariance j ≠ .contravariant → w ⊩ (τs.map (shareIn ι))[j] ≤ʳ (τs'.map (shareIn ι))[j])
    (hb : ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      U_d.tyVarVariance j ≠ .covariant → w ⊩ (τs'.map (shareIn ι))[j] ≤ʳ (τs.map (shareIn ι))[j])
    (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .contravariant → w ⊩ (shareR (declLft U_d (ι.lft none) (declLfts (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))) (declShp U_d ss) (declCk U_d (ι.argSks τs)) (declCa U_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs)) (declTy U_d ss (τs.map (shareIn ι))) (fun _ _ => default) F) ≤ʳ (shareR (declLft U_d (ι.lft none) (declLfts (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs'))) (declShp U_d ss) (declCk U_d (ι.argSks τs')) (declCa U_d (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs')) (declTy U_d ss (τs'.map (shareIn ι))) (fun _ _ => default) F))
    (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      q ≠ .covariant → w ⊩ (shareR (declLft U_d (ι.lft none) (declLfts (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs'))) (declShp U_d ss) (declCk U_d (ι.argSks τs')) (declCa U_d (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs')) (declTy U_d ss (τs'.map (shareIn ι))) (fun _ _ => default) F) ≤ʳ (shareR (declLft U_d (ι.lft none) (declLfts (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))) (declShp U_d ss) (declCk U_d (ι.argSks τs)) (declCa U_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs)) (declTy U_d ss (τs.map (shareIn ι))) (fun _ _ => default) F)) :
    w ⊩ .nom (.adt U ss) (.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) ≤ʳ
      .nom (.adt U ss) (.args (ι.argSks τs')) (ι.lft none :: αs'.map ι.lft ++ ι.argAtoms τs') (τs'.map (shareIn ι)) := by
  have N := declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)
  have N' := declLfts_app (l := αs'.map ι.lft) (argAtoms_length ι τs')
  have hp : ∀ {τs : List Ty}, ∀ σ ∈ τs.map (shareIn ι), σ.pinOf = Option.none := fun σ hσ => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
    exact pinOf_shareIn ι τ
  simp only [List.cons_append]
  refine nom_leR_nom hD (kc := .args (ι.argSks τs)) (kc' := .args (ι.argSks τs')) hU N.2 N'.2
    (by simp only [BCLeaf.argSks]; rw [N.1, N'.1]; simp [hlenα]) (by simp [hlenτ])
    (by simp only [BCLeaf.argSks, N.1, N'.1]; exact hα) hf hb hp hp hFf hFb

end NomI

end BorrowCheck.BL.Sound
