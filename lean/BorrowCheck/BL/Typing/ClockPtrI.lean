module

public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Spec.FnServeCall

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L5: the bracket of a call through a pointer: the atoms below which it opens and the atoms of the callee are
    chosen on the world the clock reads. -/

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC RawI

universe uG

variable {GF : BundledGFunctors.{uG, uG, uG}} {ι : Interp CAtom} {F : Iface} {Γ Γf : LftCtx}
  {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] {interpR : LCode Loc K B → tProp GF (LCode Loc K B)}
  [IslandsG GF (LCode Loc K B) interpR] {P J : tProp GF (LCode Loc K B)}

/-- The served fact at a node of code `sk` and shape `sh`, with the slot atoms of a reading `τr`, by the item `g`. -/
abbrev servedRd (ι : Interp CAtom) (sk : Ty) (sh : BC.Shape) (τr : Ty) (g : String) (shs : List BC.Shape) :
    World → Prop :=
  fun w => servesBC w (.item g shs) [] (.ty sk sh) (τr.slots.map ι.lft)

/-- The served fact at the node of a pointer type `τc` read through `ι` (any type variables), by the item `g`. -/
abbrev servedNode (ι : Interp CAtom) (τc : Ty) (g : String) (shs : List BC.Shape) : World → Prop :=
  fun w => servesBC w (.item g shs) [] (.ty ((τc.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf τc))
    ((τc.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)

/-- A fact of the clock's worlds, stable along the future, enters the registry's content. -/
theorem clG_fact {φ : World → Prop} (hφ : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → φ w)
    (hst : ∀ w v, w ≤ v → φ w → φ v) :
    ClG (interpR := interpR) ι F Γ P ⊢ ClG (interpR := interpR) ι F Γ iprop(fact φ ∗ P) := by
  unfold ClG ClGo
  iintro ⟨%w, %hi, %hv, Hc⟩
  iexists w, hi
  isplitr
  · ipureintro; exact hv
  ihave Hc := (cl_now (interp := interpR) (P := iprop(RdI ∗ P)) (hφ w hi hv)) $$ Hc
  iapply (IslandsG.cl_mono (show iprop(now φ ∗ (RdI ∗ P)) ⊢@{tProp GF (LCode Loc K B)} iprop(RdI ∗ (fact φ ∗ P)) from
    (sep_mono_left (fact_of_stable hst)).trans sep_left_comm.1))
  iexact Hc

/-- A fact the registry's content tells of the world comes out. -/
theorem cl_pure_out {w : World} {p : Prop} {X : tProp GF (LCode Loc K B)} :
    Cl (interp := interpR) w iprop(⌜p⌝ ∧ X) ⊢ ⌜p⌝ ∗ Cl (interp := interpR) w X := by
  have h1 : iprop(⌜p⌝ ∧ X) ⊢@{tProp GF (LCode Loc K B)} ∃ Q, ⌜p ∧ Q = X⌝ ∧ Q :=
    pure_elim_left fun hp => (and_intro (pure_intro ⟨hp, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜p ∧ Q = X⌝ ∧ Q)) X)
  refine (IslandsG.cl_mono h1).trans (IslandsG.cl_existsP.trans (exists_elim fun Q => pure_elim_left fun ⟨hp, e⟩ => ?_))
  subst e
  exact emp_sep.2.trans (sep_mono_left (pure_intro hp))

theorem cl_fact {w : World} {φ : World → Prop} {X : tProp GF (LCode Loc K B)} (hX : X ⊢ fact φ ∗ X) :
    Cl (interp := interpR) w X ⊢ ⌜φ w⌝ ∗ Cl (interp := interpR) w X := by
  refine IslandsG.get.trans ((IslandsG.cl_mono ?_).trans cl_pure_out)
  refine (sep_mono_right hX).trans (sep_assoc.2.trans ((sep_mono_left
    ((sep_mono_right fact_elim).trans RawI.now_sep_now)).trans (now_sep.1.trans (and_mono_left ?_))))
  exact fun _ _ => pure_mono fun ⟨e, h⟩ => e ▸ h

theorem clG_openBracketW (hB : ClBound GF (LCode Loc K B) interpR) {P₀ : tProp GF (LCode Loc K B)} {ψ : World → Prop}
    (hψ : ∀ w, Cl (interp := interpR) w iprop(RdI ∗ P ∗ P₀ ∗ J) ⊢ ⌜ψ w⌝ ∗ Cl (interp := interpR) w iprop(RdI ∗ P ∗ P₀ ∗ J))
    (L : World → List Atom) (hP : Stable P) (hP₀ : Stable P₀) (hJ : Adm F J)
    (hL : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ψ w → ∀ b ∈ L w, b ∉ w.dead) :
    ClG (interpR := interpR) ι F Γ iprop(P ∗ P₀ ∗ J) ⊢
      |==> ∃ w d, ⌜BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w ∧ ψ w ∧ (∀ b ∈ L w, b < d ∧ b ∉ w.dead)⌝ ∗
        Cl (interp := interpR) (w.below d (L w))
          (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) iprop(RdI ∗ P ∗ P₀ ∗ J)) :=
  clGo_openBracketWψ hB hψ L (fun _ => .inr (stable_sep rdI_stable (stable_sep hP (stable_sep hP₀ hJ.1)))) hL

/-- Facts of the world, kept as persistent orders between codes. -/
theorem now_leAll {X : Type} {R : X → Prop} {r q : X → LCode Loc K B} :
    now (fun u => ∀ x, R x → Islands2.Codes.le u (r x) (q x)) ⊢@{tProp GF (LCode Loc K B)}
      □ (∀ x, ⌜R x⌝ → leF (r x) (q x)) :=
  intuitionistically_intro <| forall_intro fun x => imp_intro_swap <| pure_elim_left fun hx =>
    (now_mono fun _ k => k x hx).trans (fact_of_stable fun _ _ hv k => Islands2.Laws.le_mono hv k)

/-- **The call at chosen atoms, with orders read at the bracket.** The bracket opens below atoms chosen on the
    world; a choice `k` gives the callee's atoms `bsOf k`, alive and ordered as the callee's constraints ask, and
    orders between codes that hold on the world of the bracket (and on), handed to the callee. -/
theorem clG_callAtW (hB : ClBound GF (LCode Loc K B) interpR) {P₀ : tProp GF (LCode Loc K B)} {Qt : Type}
    {bsOf : Qt → Lifetime → CAtom} {mk : Qt → Interp CAtom} {Sel : Qt → Iface → Prop}
    {X : Type} {R : Qt → X → Prop} {r q : Qt → X → LCode Loc K B} {ψ : World → Prop}
    (hψ : ∀ w, Cl (interp := interpR) w iprop(RdI ∗ P ∗ P₀ ∗ J) ⊢ ⌜ψ w⌝ ∗ Cl (interp := interpR) w iprop(RdI ∗ P ∗ P₀ ∗ J))
    (L : World → List Atom) (hP : Stable P) (hP₀ : Stable P₀) (hP₀n : NoBusyT P₀) (hJ : Adm F J)
    (hfr : Γf.frozen = Γf.live)
    (hmk : ∀ k, (mk k).lft = atNaming (bsOf k) (ι.lft none) Γf.live)
    (hL : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → ψ w → ∀ b ∈ L w, b ∉ w.dead)
    (hsel : ∀ w d, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level d w → ψ w → (∀ b ∈ L w, b < d ∧ b ∉ w.dead) →
      ∃ k, (∀ α ∈ Γf.live, (bsOf k α).atom < d + 1 ∧ (bsOf k α).atom ∉ (w.below d (L w)).dead) ∧
        (∀ c ∈ Γf.constraints, (w.below d (L w)).le (bsOf k c.shorter).atom (bsOf k c.longer).atom) ∧
        Sel k ⟨Γf.live, w.below d (L w), d + 1⟩ ∧
        ∀ x, R k x → Islands2.Codes.le (w.below d (L w)) (r k x) (q k x)) :
    ClG (interpR := interpR) ι F Γ iprop(P ∗ P₀ ∗ J) ⊢ |==> ∃ k F' F'',
      ⌜Sel k F' ∧ ReturnsAt ι Γ F Γf (mk k) F' F'' ∧ Adm F' (frameI F'' iprop(P₀ ∗ J))⌝ ∗
        ClG (mk k) F' Γf iprop(((□ ∀ x, ⌜R k x⌝ → leF (r k x) (q k x)) ∗ P) ∗ frameI F'' iprop(P₀ ∗ J)) := by
  refine (clG_openBracketW hB hψ L hP hP₀ hJ hL).trans (BIUpdate.mono ?_)
  iintro ⟨%w, %d, %⟨hv, hψw, hLd⟩, Hc⟩
  obtain ⟨k, hb, hc, hs, hle⟩ := hsel w d hv hψw hLd
  have hconv : Cl (interp := interpR) (w.below d (L w))
      (only (fun _ e => ∀ a, e.supp (W := World) a → a < d) iprop(RdI ∗ P ∗ P₀ ∗ J)) ⊢
      Cl (interp := interpR) (w.below d (L w)) (only (fun _ e => ∀ a, e.supp (W := World) a → a < d)
        iprop(RdI ∗ ((□ ∀ x, ⌜R k x⌝ → leF (r k x) (q k x)) ∗ P) ∗ P₀ ∗ J)) :=
    (cl_now (ν := fun u => ∀ x, R k x → Islands2.Codes.le u (r k x) (q k x)) hle).trans <| IslandsG.cl_mono <|
      (sep_mono_left only_now).trans <| only_sep.2.trans <| only_mono <| by
        iintro ⟨Hn, Hr, HP, HR⟩
        ihave Hn := (now_leAll (R := R k) (r := r k) (q := q k)) $$ Hn
        iframe
  iexists k, ⟨Γf.live, w.below d (L w), d + 1⟩, ⟨Γf.live, w.below d (L w), d⟩
  isplitr
  · ipureintro
    exact ⟨hs, ⟨w, d, L w, bsOf k, hv, hLd, rfl, rfl, hmk k, fun α hα => (hb α hα).1, hc⟩,
      adm_frame_bracket (stable_sep hP₀ hJ.1) _⟩
  · iapply (clG_enterAt (P₀ := P₀) hv hLd hfr (hmk k) hb hc (noBusyT_sep hP₀n (adm_noBusy hJ)))
    iapply hconv
    iexact Hc

theorem lftSubst_callAct {f_d : FunDecl} {lγ : List Lifetime} (hlen : lγ.length = f_d.lifetimes.length)
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) : f_d.lftSubst lγ α = some (callAct f_d lγ α) := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, hα, by simp⟩)
  have hjl : j < lγ.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  simp [FunDecl.lftSubst, callAct, hj, List.getElem?_eq_getElem hjl]

/-- **The selection of a call through a pointer**, on the world: the callee's lifetimes read through the merged
    naming, the fresh lifetime at the bracket atom, are alive below the bracket and ordered as its constraints ask. -/
theorem ptr_select {ρ : Option Lifetime → Atom} {ρm : Option Lifetime → CAtom} {Γm : LftCtx} {I : Finset Lifetime} {w₀ w : World} {m d : Nat}
    {γ : Lifetime} {L : List Atom} {f_d : FunDecl} {lγ : List Lifetime}
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (h : BL.View ρ Γ I w₀ m d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead) (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L)
    (hlen : lγ.length = f_d.lifetimes.length) (hl : ∀ α ∈ lγ, LftLive (Γm.freshBelow γ) α)
    (hcons : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe (Γm.freshBelow γ) (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) :
    (∀ α ∈ (f_d.lftCtx hc).live, (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ α))).atom < d + 1 ∧
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ α))).atom ∉ (w.below d L).dead) ∧
      ∀ c ∈ (f_d.lftCtx hc).constraints, (w.below d L).le
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ c.shorter))).atom
        (Function.update ρm (some γ) ⟨d, 0⟩ (some (callAct f_d lγ c.longer))).atom := by
  obtain ⟨h₁, h₂⟩ := callPtr_atoms h hM hγ hL hLm hl (fun α hα => lftSubst_mem hlen hα) hcons
    (fun c hc' => (hc c hc').1)
  refine ⟨fun α hα => ?_, fun c hc' => ?_⟩
  · have hα' : α ∈ f_d.lifetimes := List.mem_toFinset.1 hα
    rw [← lftSubst_callAct hlen hα']; exact h₁ α hα'
  · have hc'' : c ∈ f_d.lifetimeConstraints := List.mem_toFinset.1 hc'
    rw [← lftSubst_callAct hlen (hc c hc'').1, ← lftSubst_callAct hlen (hc c hc'').2]
    exact h₂ c hc''

/-- What a call through a pointer chooses on a world: the merged naming and context, the collapse of the caller's
    names, the fresh lifetime and the callee's instance. -/
structure PtrQ where
  ρm : Option Lifetime → CAtom
  Γm : LftCtx
  c : Lifetime → Lifetime
  γ : Lifetime
  lγ : List Lifetime
  τv : List Ty

/-- The choice `q` is good at `w`. -/
def PtrData (ι : Interp CAtom) (Γ : LftCtx) (f_d : FunDecl) (shs : List BC.Shape) (τs : List Ty) (τ_out : Ty)
    (αs : List Lifetime) (w : World) (q : PtrQ) : Prop :=
  FromBC.Models q.ρm q.Γm w ∧ (∀ a ∈ q.Γm.live, (q.ρm (some a)).atom ∉ w.dead) ∧ q.ρm none = ι.lft none ∧
    LftMorph (Option.map q.c) Γ q.Γm ∧ (∀ a ∈ Γ.live, q.c a ∈ q.Γm.live) ∧
    (∀ a, ∀ u, w ≤ u → Worlds.dead u (q.ρm (some (q.c a))) = Worlds.dead u (ι.lft (some a))) ∧
    q.τv.map Ty.shape = shs ∧ PtrInst Adts.decls f_d q.τv τs τ_out αs q.Γm q.c q.γ q.lγ

open Classical in
/-- The atoms below which the bracket opens: those of the chosen merged context's live lifetimes. -/
def ptrAtoms (ι : Interp CAtom) (Γ : LftCtx) (f_d : FunDecl) (shs : List BC.Shape) (τs : List Ty) (τ_out : Ty)
    (αs : List Lifetime) (w : World) : List Atom :=
  if h : ∃ q, PtrData ι Γ f_d shs τs τ_out αs w q then h.choose.Γm.live.toList.map fun a => (h.choose.ρm (some a)).atom
  else []

theorem ptrAtoms_of {f_d : FunDecl} {shs : List BC.Shape} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    {w : World} (h : ∃ q, PtrData ι Γ f_d shs τs τ_out αs w q) :
    ptrAtoms ι Γ f_d shs τs τ_out αs w = h.choose.Γm.live.toList.map fun a => (h.choose.ρm (some a)).atom := by
  unfold ptrAtoms
  split_ifs
  rfl

theorem ptrData_exists {g : String} {shs : List BC.Shape} {f_d : FunDecl} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty}
    {τ_out : Ty} {αs : List Lifetime} {w : World}
    (hDw : Adts.decls.WellFormed) (hf : Adts.decls.HasFunDecl g f_d) (hm : FromBC.Models ι.lft Γ w)
    (hlive : ∀ a ∈ Γ.live, Worlds.dead w (ι.lft (some a)) = false)
    {sk : Ty} {sh : BC.Shape} (hS : servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ι.lft))
    (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ q, PtrData ι Γ f_d shs τs τ_out αs w q := by
  obtain ⟨ρm, Γm, c, γ, lγ, τv, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    serves_callAt hDw hf hS hrc hm hlive hτ hαlen hαlive hsat hlivek hliveout
  exact ⟨⟨ρm, Γm, c, γ, lγ, τv⟩, h₁, fun a ha hd => Bool.eq_false_iff.1 (h₂ a ha) (World.dead_iff.2 hd), h₃, h₄, h₅,
    h₆, h₇, h₈⟩

/-- A fact the registry's content tells, read at the clock's worlds, comes out as BC's. -/
theorem clG_fact_pure {φ : World → Prop} {p : Prop} {P : tProp GF (LCode Loc K B)} (hX : P ⊢ fact φ ∗ P)
    (hp : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w → φ w → p) :
    ClG (interpR := interpR) ι F Γ P ⊢ ⌜p⌝ ∗ ClG (interpR := interpR) ι F Γ P := by
  have hX' : iprop(RdI ∗ P) ⊢@{tProp GF (LCode Loc K B)} fact φ ∗ iprop(RdI ∗ P) :=
    (sep_mono_right hX).trans (sep_left_comm.1)
  unfold ClG ClGo
  iintro ⟨%w, %hi, %hv, Hc⟩
  ihave ⟨%hw, Hc⟩ := (cl_fact (interpR := interpR) (w := w) hX') $$ Hc
  isplitr
  · ipureintro; exact hp w hi hv hw
  · iexists w, hi
    isplitr
    · ipureintro; exact hv
    · iexact Hc

end BorrowCheck.BL.Clock

namespace BorrowCheck.BL.Clock

variable [Adts]

open Iris Iris.BI BorrowCheck.BC BorrowCheck.BL.Timed BorrowCheck.BL.IslandsI FromBC RawI

/-- The world of a view is a frame of its base. -/
theorem view_frame {ρ : Option Lifetime → Atom} {Γ : LftCtx} {I : Finset Lifetime} {w₀ w : World} {m hi : Nat}
    (h : BL.View ρ Γ I w₀ m hi w) : FrameOf w₀ m w := by
  refine ⟨h.old, fun x y hx hy hxd hle => ?_⟩
  have hxd' : x ∉ w.dead := fun k => hxd ((h.old x hx).1 k)
  exact (h.le (.inl hx) (.inl hy) hxd').2 (.single (.inl ⟨hx, hy, hle⟩))

/-- **The reading of a served pointer type** (§70 as revised): a served node has a closed shape, so the realisation
    of the variables gives the reading package of `CodesOk.ptrPack`. -/
theorem ptr_pack {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {T : Ty} (hT : T.WellFormed Adts.decls Δ)
    (X : Finset Lifetime) (hXT : ∀ x ∈ T.fullLifetimes, x ∈ X) {w : World} {g : String} {shs : List BC.Shape}
    (hS : servedNode ι T g shs w) :
    ∃ (σ : Subst) (ρ : Option Lifetime → CAtom) (N : List Lifetime),
      ρ none = ι.lft none ∧
      (∀ x ∈ X, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, x ∉ X) ∧
      (∀ x, x ∉ N → ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) ∧
      ((T.subst σ).resolveIte ι.sym).WellFormed Adts.decls TyVarCtx.empty ∧
      ((T.subst σ).resolveIte ι.sym).ReadsCode ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T) ∧
      ((T.subst σ).resolveIte ι.sym).slots.map ρ = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms ∧
      (∀ {U : Ty}, U.WellFormed Adts.decls Δ → U.allTypeVars ⊆ T.allTypeVars → (∀ x ∈ U.fullLifetimes, x ∈ X) →
        shareIn ι U = shareIn { ι with lft := ρ } ((U.subst σ).resolveIte ι.sym)) ∧
      (∀ {U : Ty} {Γ : LftCtx}, U.allTypeVars ⊆ T.allTypeVars → U.LiveLifetimes Γ → (∀ x ∈ Γ.live, x ∈ X) →
        ((U.subst σ).resolveIte ι.sym).LiveLifetimes (Γ.addLives N)) ∧
      ∃ (Td : TypeDecl) (θs : List Ty), (∀ t ∈ θs, t.Closed) ∧
        ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs := by
  obtain ⟨vs, hvs⟩ := hA.fin
  refine (hA.codes w).ptrPack hDw hvs hT (by_contra fun hn => servesBC_not_closed hn hS) X hXT

/-- A view models its context, its live names alive. -/
theorem view_live {ρ : Option Lifetime → CAtom} {Γ : LftCtx} {I : Finset Lifetime} {w₀ w : World} {m hi : Nat}
    (hv : BL.View (catom ∘ ρ) Γ I w₀ m hi w) :
    FromBC.Models ρ Γ w ∧ ∀ a ∈ Γ.live, Worlds.dead w (ρ (some a)) = false :=
  ⟨hv.models, fun a ha => Bool.eq_false_iff.2 fun hd => hv.alive_name ha (World.dead_iff.1 hd)⟩

/-- **The context of a reading, on the clock.** A naming that is `ι`'s outside fresh names `N` read at code atoms
    models `Γ` widened by `N` at every world of the clock, its live names alive. -/
theorem ptr_ctx {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
    (hA : AgreeI D Δ ι σ F) {ρ : Option Lifetime → CAtom} {N : List Lifetime} (h0 : ρ none = ι.lft none)
    (hNΓ : ∀ x ∈ N, x ∉ Γ.live) (hout : ∀ x, x ∉ N → ρ (some x) = ι.lft (some x))
    (hNa : ∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) {w : World} {hi : Nat}
    (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w) :
    FromBC.Models ρ (Γ.addLives N) w ∧ ∀ a ∈ (Γ.addLives N).live, Worlds.dead w (ρ (some a)) = false := by
  have hvl := view_live hv
  refine ⟨FromBC.models_addLives hvl.1 hNΓ h0 hout, fun a ha => ?_⟩
  by_cases haN : a ∈ N
  · obtain ⟨b, hb⟩ := hNa a haN
    exact hA.codeLive b _ hb w (view_frame hv)
  · rw [hout a haN]
    rw [LftCtx.addLives_live, Finset.mem_union, List.mem_toFinset] at ha
    exact hvl.2 a (ha.resolve_right haN)

/-- **BC's facts of a call through a served pointer**, world-free: the declaration of the callee and BC's facts of the
    call at some instance in some merged context. -/
theorem ptrInst_of_served {ρ : Option Lifetime → CAtom} {Γ : LftCtx} {w : World}
    {g : String} {shs : List BC.Shape} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    {αs : List Lifetime} (hDw : Adts.decls.WellFormed) (hm : FromBC.Models ρ Γ w)
    (hlive : ∀ a ∈ Γ.live, Worlds.dead w (ρ (some a)) = false)
    {sk : Ty} {sh : BC.Shape} (hS : servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ρ))
    (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ f_d Γm c γ lγ τv, Adts.decls.HasFunDecl g f_d ∧ τv.map Ty.shape = shs ∧
      PtrInst Adts.decls f_d τv τs τ_out αs Γm c γ lγ := by
  obtain ⟨g', shs', sk, sh, e₁, -, -, -, τv₀, τ₁, ρ₁, -, -, -, -, σ, Γ₁, ⟨f_d, βs, κs, hf, -⟩, -⟩ :=
    servesBC_iff.1 hS
  cases e₁
  obtain ⟨ρm, Γm, c, γ, lγ, τv, -, -, -, -, -, -, hsh, hI⟩ :=
    serves_callAt hDw hf hS hrc hm hlive hτ hαlen hαlive hsat hlivek hliveout
  exact ⟨f_d, Γm, c, γ, lγ, τv, hf, hsh, hI⟩

/-- **BC's facts of a call through a served open pointer type**: the callee's declaration and BC's facts of the call
    at the reading of the pointer type, whose opened inputs have the layouts of the caller's. -/
theorem ptrInst_open {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    {Γ : LftCtx} (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {g : String} {shs : List BC.Shape}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hT : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    {w : World} {hi : Nat} (hv : BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w)
    (hS : servedNode ι (Ty.fnPtr n C τs τ_out) g shs w) :
    ∃ (f_d : FunDecl) (τr : List Ty) (τor : Ty) (Γm : LftCtx) (c : Lifetime → Lifetime) (γ : Lifetime)
      (lγ : List Lifetime) (τv : List Ty), Adts.decls.HasFunDecl g f_d ∧ τv.map Ty.shape = shs ∧
      PtrInst Adts.decls f_d τv τr τor αs Γm c γ lγ ∧ τr.length = τs.length ∧
      ∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
        ι.shapeOf (τs[k].open (αs.map some)) = ι.shapeOf (τr[k].open (αs.map some)) := by
  classical
  set T := Ty.fnPtr n C τs τ_out with hTdef
  set X : Finset Lifetime := T.fullLifetimes ∪ Γ.live ∪ αs.toFinset with hXdef
  have hTX : ∀ x ∈ T.fullLifetimes, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hΓX : ∀ x ∈ Γ.live, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hαX : ∀ x ∈ αs, x ∈ X := fun x hx => by simp [hXdef, hx]
  obtain ⟨σ, ρ, N, h0, hX, hNX, hout, hNa, hw, hrc, hsl, hsh, hlv, Td, θs, hθ, hs⟩ :=
    ptr_pack hDw hA hT X hTX hS
  have hNΓ : ∀ x ∈ N, x ∉ Γ.live := fun x hx h => hNX x hx (hΓX x h)
  obtain ⟨hm, hl⟩ := ptr_ctx hA h0 hNΓ hout hNa hv
  have hTr := fnPtr_inst hs hTX ι.sym
  have hopen : ∀ t ∈ τs, ((t.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((t.open (αs.map some)).subst σ).resolveIte ι.sym := fun t ht =>
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_arg ht hx)) hαX ι.sym
  have hopeno : ((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((τ_out.open (αs.map some)).subst σ).resolveIte ι.sym :=
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_out hx)) hαX ι.sym
  have hvars : ∀ t ∈ τs, (t.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun t ht a ha =>
    fnPtr_allTypeVars_arg ht ((Ty.mem_allTypeVars_open _ t 0).1 ha)
  have hS' : servesBC w (.item g shs) [] (.ty ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T))
      ((Ty.fnPtr n C (τs.map fun t => (t.substTy Td θs).resolveIte ι.sym)
        ((τ_out.substTy Td θs).resolveIte ι.sym)).slots.map ρ) := by
    rw [← hTr, hsl]; exact hS
  have hlk : ∀ τ ∈ τs.map (fun t => (t.substTy Td θs).resolveIte ι.sym),
      (τ.open (αs.map some)).LiveLifetimes (Γ.addLives N) := fun τ hτ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    rw [hopen t ht]; exact hlv (hvars t ht) (hlivek t ht) hΓX
  have hvo : (τ_out.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun a ha =>
    fnPtr_allTypeVars_out ((Ty.mem_allTypeVars_open _ τ_out 0).1 ha)
  have hlo : (((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some)).LiveLifetimes (Γ.addLives N) := by
    rw [hopeno]; exact hlv hvo hliveout hΓX
  obtain ⟨f_d, Γm, c, γ, lγ, τv, hf, htv, hI⟩ := ptrInst_of_served hDw hm hl hS' (hTr ▸ hrc) (hTr ▸ hw) hαlen
    (fun α hα => by
      show α ∈ (Γ.addLives N).live
      rw [LftCtx.addLives_live]; exact Finset.mem_union_left _ (hαlive α hα))
    (satisfies_addLives_fresh hNΓ (fun x hx hN => hNX x hN (hαX x hx))
      (fun x hx hN => hNX x hN (hTX x (fnPtr_fullLifetimes_constraints hx))) hsat)
    hlk hlo
  refine ⟨f_d, _, _, Γm, c, γ, lγ, τv, hf, htv, hI, by simp, fun k h₁ h₂ => ?_⟩
  rw [List.getElem_map, hopen _ (List.getElem_mem h₁)]
  have hwk : (τs[k].open (αs.map some)).WellFormed Adts.decls Δ :=
    (Ty.WellFormed.fnPtr_at hDw hT hαlen).2.1 _ (List.getElem_mem h₁)
  exact shapeOf_of_shareIn_eq (hsh hwk (hvars _ (List.getElem_mem h₁))
    (fun x hx => (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_arg
      (List.getElem_mem h₁) h)) (hαX x)))

/-- The reading of an open pointer type ready for the call (see `ptr_read`). -/
abbrev PtrRead (ι : Interp CAtom) (Γ : LftCtx) (n : Nat) (C : List LftVarConstraint) (τs : List Ty) (τ_out : Ty)
    (αs : List Lifetime) : Prop :=
    ∃ (ρ : Option Lifetime → CAtom) (N : List Lifetime) (τr : List Ty) (τor : Ty),
      ρ none = ι.lft none ∧ (∀ x ∈ N, x ∉ Γ.live) ∧ (∀ x, x ∉ N → ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) ∧
      (Ty.fnPtr n C τr τor).WellFormed Adts.decls TyVarCtx.empty ∧
      (Ty.fnPtr n C τr τor).ReadsCode (((Ty.fnPtr n C τs τ_out).resolve ι.sym).skelIn ι.args.codeSk)
        (ι.shapeOf (Ty.fnPtr n C τs τ_out)) ∧
      (Ty.fnPtr n C τr τor).slots.map ρ =
        ((Ty.fnPtr n C τs τ_out).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms ∧
      τr.length = τs.length ∧
      (∀ α ∈ αs, LftLive (Γ.addLives N) α) ∧
      (Γ.addLives N).SatisfiesList (LftVarConstraint.openFree (αs.map some) C) ∧
      (∀ τ ∈ τr, (τ.open (αs.map some)).LiveLifetimes (Γ.addLives N)) ∧
      (τor.open (αs.map some)).LiveLifetimes (Γ.addLives N) ∧
      (∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
        shareIn ι (τs[k].open (αs.map some)) = shareIn { ι with lft := ρ } (τr[k].open (αs.map some))) ∧
      shareIn ι (τ_out.open (αs.map some)) = shareIn { ι with lft := ρ } (τor.open (αs.map some))

/-- **The reading of a served open pointer type, ready for the call**: a naming `ρ` and fresh live names `N`, the
    reading `fn(τr) → τor` of the pointer type with BC's call premises carried to `Γ` widened by `N`, and the
    caller's opened inputs and output translated alike by `ι` and by the reading under `ρ`. -/
theorem ptr_read {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ₀ : Subst} {ι : Interp CAtom} {F : Iface}
    {Γ : LftCtx} (hDw : Adts.decls.WellFormed) (hA : AgreeI D Δ ι σ₀ F) {g : String} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime} {shs : List BC.Shape}
    (hT : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    {w : World} (hS : servedNode ι (Ty.fnPtr n C τs τ_out) g shs w) :
    PtrRead ι Γ n C τs τ_out αs := by
  classical
  set T := Ty.fnPtr n C τs τ_out with hTdef
  set X : Finset Lifetime := T.fullLifetimes ∪ Γ.live ∪ αs.toFinset with hXdef
  have hTX : ∀ x ∈ T.fullLifetimes, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hΓX : ∀ x ∈ Γ.live, x ∈ X := fun x hx => by simp [hXdef, hx]
  have hαX : ∀ x ∈ αs, x ∈ X := fun x hx => by simp [hXdef, hx]
  obtain ⟨σ, ρ, N, h0, hX, hNX, hout, hNa, hw, hrc, hsl, hsh, hlv, Td, θs, hθ, hs⟩ :=
    ptr_pack hDw hA hT X hTX hS
  have hNΓ : ∀ x ∈ N, x ∉ Γ.live := fun x hx h => hNX x hx (hΓX x h)
  have hTr := fnPtr_inst hs hTX ι.sym
  have hopen : ∀ t ∈ τs, ((t.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((t.open (αs.map some)).subst σ).resolveIte ι.sym := fun t ht =>
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_arg ht hx)) hαX ι.sym
  have hopeno : ((τ_out.substTy Td θs).resolveIte ι.sym).open (αs.map some) =
      ((τ_out.open (αs.map some)).subst σ).resolveIte ι.sym :=
    inst_open hθ hs (fun x hx => hTX x (fnPtr_fullLifetimes_out hx)) hαX ι.sym
  have hvars : ∀ t ∈ τs, (t.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun t ht a ha =>
    fnPtr_allTypeVars_arg ht ((Ty.mem_allTypeVars_open _ t 0).1 ha)
  have hvo : (τ_out.open (αs.map some)).allTypeVars ⊆ T.allTypeVars := fun a ha =>
    fnPtr_allTypeVars_out ((Ty.mem_allTypeVars_open _ τ_out 0).1 ha)
  have hlX : ∀ t ∈ τs, ∀ x ∈ (t.open (αs.map some)).fullLifetimes, x ∈ X := fun t ht x hx =>
    (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_arg ht h)) (hαX x)
  have hlXo : ∀ x ∈ (τ_out.open (αs.map some)).fullLifetimes, x ∈ X := fun x hx =>
    (Ty.mem_fullLifetimes_openBody hx).elim (fun h => hTX x (fnPtr_fullLifetimes_out h)) (hαX x)
  have hwo := Ty.WellFormed.fnPtr_at hDw hT hαlen
  refine ⟨ρ, N, τs.map fun t => (t.substTy Td θs).resolveIte ι.sym, (τ_out.substTy Td θs).resolveIte ι.sym,
    h0, hNΓ, hout, hNa, hTr ▸ hw, hTr ▸ hrc, hTr ▸ hsl, by simp, fun α hα => ?_,
    satisfies_addLives_fresh hNΓ (fun x hx hN => hNX x hN (hαX x hx))
      (fun x hx hN => hNX x hN (hTX x (fnPtr_fullLifetimes_constraints hx))) hsat,
    fun τ hτ => ?_, ?_, fun k h₁ h₂ => ?_, ?_⟩
  · show α ∈ (Γ.addLives N).live
    rw [LftCtx.addLives_live]; exact Finset.mem_union_left _ (hαlive α hα)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτ
    rw [hopen t ht]; exact hlv (hvars t ht) (hlivek t ht) hΓX
  · rw [hopeno]; exact hlv hvo hliveout hΓX
  · rw [List.getElem_map, hopen _ (List.getElem_mem h₁)]
    exact hsh (hwo.2.1 _ (List.getElem_mem h₁)) (hvars _ (List.getElem_mem h₁)) (hlX _ (List.getElem_mem h₁))
  · rw [hopeno]; exact hsh hwo.2.2 hvo hlXo

theorem ptr_models {ρ : Option Lifetime → Atom} {ρm : Option Lifetime → CAtom} {Γ Γm : LftCtx} {I : Finset Lifetime}
    {w₀ w : World} {m d : Nat} {γ : Lifetime} {L : List Atom}
    (h : BL.View ρ Γ I w₀ m d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead) (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L) :
    w ≤ w.below d L ∧ FromBC.Models (Function.update ρm (some γ) ⟨d, 0⟩) (Γm.freshBelow γ) (w.below d L) := by
  obtain ⟨-, hdl, -⟩ := h.allocAt hL
  have hw : w ≤ w.below d L := (World.ext_below (h.above d le_rfl) fun b hb => (hL b hb).2).1
  exact ⟨hw, FromBC.models_freshBelow (hM.future hw) hγ fun y hy v hv hdy =>
    World.dead_iff.mpr (v.dead_down (hv.1 _ _ (hdl _ (hLm y hy))) (World.dead_iff.mp hdy))⟩

/-- **The frames of a bracket through a pointer** keep the merged context's live atoms alive and model it. -/
theorem ptr_frame {ρ : Option Lifetime → Atom} {ρm : Option Lifetime → CAtom} {Γ Γm : LftCtx} {I : Finset Lifetime}
    {w₀ w : World} {m d : Nat} {γ : Lifetime} {L : List Atom}
    (h : BL.View ρ Γ I w₀ m d w) (hM : FromBC.Models ρm Γm w) (hγ : γ ∉ Γm.live)
    (hL : ∀ b ∈ L, b < d ∧ b ∉ w.dead) (hLm : ∀ y ∈ Γm.live, (ρm (some y)).atom ∈ L) :
    (∀ α ∈ (Γm.freshBelow γ).live, ∀ v, FrameOf (w.below d L) (d + 1) v →
        Worlds.dead v (Function.update ρm (some γ) ⟨d, 0⟩ (some α)) = false) ∧
      ∀ v, FrameOf (w.below d L) (d + 1) v → FromBC.Models (Function.update ρm (some γ) ⟨d, 0⟩) (Γm.freshBelow γ) v := by
  obtain ⟨hdd, -, hfr⟩ := h.allocAt hL
  obtain ⟨-, hmd⟩ := ptr_models h hM hγ hL hLm
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead fun b hb => (hL b hb).2
  set ρ' := Function.update ρm (some γ) ⟨d, 0⟩
  have hat : ∀ α ∈ (Γm.freshBelow γ).live, (ρ' (some α)).atom < d + 1 ∧ (ρ' (some α)).atom ∉ (w.below d L).dead :=
      fun α hα => by
    by_cases e : α = γ
    · subst e; simp only [ρ', Function.update_self]; exact ⟨Nat.lt_succ_self _, hdd⟩
    · have hαm : α ∈ Γm.live := (Finset.mem_insert.1 hα).resolve_left e
      simp only [ρ', Function.update_of_ne (fun k => e (Option.some.inj k))]
      exact ⟨Nat.lt_succ_of_lt (hL _ (hLm α hαm)).1, by rw [hd₁]; exact (hL _ (hLm α hαm)).2⟩
  have hlt : ∀ x, x ∈ (w.below d L).dead → x < d + 1 := fun x hx => by
    by_contra hn; exact (hfr x (Nat.not_lt.1 hn)).1 hx
  have hal : ∀ α ∈ (Γm.freshBelow γ).live, ∀ v, FrameOf (w.below d L) (d + 1) v → Worlds.dead v (ρ' (some α)) = false :=
    fun α hα v hfv => Bool.eq_false_iff.2 fun hdv =>
      (hat α hα).2 ((hfv.1 _ (hat α hα).1).1 (World.dead_iff.1 hdv))
  refine ⟨hal, fun v hfv => ⟨fun {a b} hl u hu hb => ?_, fun hd => ?_⟩⟩
  · by_cases hd : LftDead (Γm.freshBelow γ) a
    · have hx := World.dead_iff.1 (hmd.dead hd)
      exact Worlds.dead_mono hu (World.dead_iff.2 ((hfv.1 _ (hlt _ hx)).2 hx))
    obtain ⟨α, rfl, hα⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hd)
    obtain ⟨δ, rfl, hδ⟩ := hl.live_right α rfl hα
    have hw := World.le_of_models hmd hl (hat α hα).2
    have hvl := hfv.2 _ _ (hat α hα).1 (hat δ hδ).1 (hat α hα).2 hw
    exact World.dead_iff.2 (u.dead_down (hu.1 _ _ hvl) (World.dead_iff.1 hb))
  · have hx := World.dead_iff.1 (hmd.dead hd)
    exact World.dead_iff.2 ((hfv.1 _ (hlt _ hx)).2 hx)

/-- What a callee entered through a pointer at the choice `k` needs of the frames of its interface `F'`: the merged
    context below the fresh lifetime, read through the merged naming with the bracket atom, alive and modelled. -/
def PtrFrame (k : PtrQ × Atom) (F' : Iface) : Prop :=
  (∀ α ∈ (k.1.Γm.freshBelow k.1.γ).live, ∀ v, FrameOf F'.base F'.level v →
      Worlds.dead v (Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ (some α)) = false) ∧
    ∀ v, FrameOf F'.base F'.level v →
      FromBC.Models (Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩) (k.1.Γm.freshBelow k.1.γ) v

/-- **The callee's agreement through a pointer**: at the chosen merged naming, with the bracket atom at the fresh
    lifetime, on BC's premises for the callee's type arguments in the merged context. -/
theorem AgreeI.ptrCall {D : DeclCtx} [AdtsDecls D] [PLDecls D] (ts : TypeSound D) (ms : MoveSound D) {Δ : TyVarCtx}
    {s : Subst} {F : Iface} {Γ Γf : LftCtx} (hA : AgreeI D Δ ι s F) {f_d : FunDecl}
    {αc αp : List (Option Lifetime)} {k : PtrQ × Atom} (hnd : f_d.typeVars.Nodup)
    (hτl : k.1.τv.length = f_d.typeVars.length)
    (hlive : ∀ j (hj : j < k.1.τv.length), Ty.LiveLifetimes (k.1.Γm.freshBelow k.1.γ) k.1.τv[j])
    (hwf : ∀ j (hj : j < k.1.τv.length), Ty.WellFormed D Δ k.1.τv[j])
    (hmove : ∀ j (hj : j < k.1.τv.length), f_d.varIsMove j = true → k.1.τv[j].Moveable D Δ)
    (hforget : ∀ j (hj : j < k.1.τv.length), f_d.varIsForget j = true →
      Forgettable D Δ (k.1.Γm.freshBelow k.1.γ) ∅ false k.1.τv[j])
    (hcopy : ∀ j (hj : j < k.1.τv.length), f_d.varIsCopy j = true → Copyable D Δ k.1.τv[j])
    (hsy : ∀ j (hj : j < k.1.τv.length), k.1.τv[j].symbolicIds = ∅) (h0 : k.1.ρm none = ι.lft none)
    {ι'' : Interp CAtom} {F' F'' : Iface} (hr : ReturnsAt ι Γ F Γf ι'' F' F'') (hpf : PtrFrame k F') :
    AgreeI D f_d.tyVarCtx ({ ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst
      (f_d.substParams αc k.1.τv)) (f_d.substParams αp (k.1.τv.map (Ty.subst s))) F' := by
  obtain ⟨w, d, L, bs, hv, hL, rfl, -⟩ := hr
  exact hA.callAtOf ts ms hnd hτl hlive hwf hmove hforget hcopy hsy hv (fun b hb => (hL b hb).2)
    (by rw [Function.update_of_ne (by simp)]; exact h0) hpf.1 hpf.2

universe uG'

variable {GF : BundledGFunctors.{uG', uG', uG'}} {ι : Interp CAtom} {F : Iface} {Γ : LftCtx}
  {Loc : Type} [LocGeom Loc] [DecidableEq Loc] {D : DeclCtx} [AdtsDecls D]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] {interpL : LCode Loc BCK BC.Shape → tProp GF (LCode Loc BCK BC.Shape)}
  [IslandsG GF (LCode Loc BCK BC.Shape) interpL] {P J : tProp GF (LCode Loc BCK BC.Shape)}

/-- The callee's naming of a call through a pointer: the chosen merged naming, the fresh lifetime at the bracket
    atom, read on the callee's declared lifetimes. -/
def ptrBs (f_d : FunDecl) (k : PtrQ × Atom) : Lifetime → CAtom :=
  fun α => Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ (some (callAct f_d k.1.lγ α))

/-- The orders handed to a callee entered through a pointer: an argument of a type live in the caller's context, to
    the types above its renaming (`inl`); the callee's output, back to the caller's type (`inr`). -/
def PtrOrd (Γ : LftCtx) (k : PtrQ × Atom) : (Ty × Ty × Loc) ⊕ Loc → Prop
  | .inl x => x.1.LiveLifetimes Γ ∧ (x.1.substLifetimes k.1.c).WellFormed Adts.decls .empty ∧
      Subtype Adts.decls .empty (k.1.Γm.freshBelow k.1.γ) ∅ (x.1.substLifetimes k.1.c) x.2.1
  | .inr _ => True

def ptrOrdL (ι : Interp CAtom) (f_d : FunDecl) (k : PtrQ × Atom) : (Ty × Ty × Loc) ⊕ Loc → LCode Loc BCK BC.Shape
  | .inl x => (shareIn ι x.1, x.2.2)
  | .inr ℓ => (shareIn { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }
      (Ty.substFunDecl f_d k.1.lγ k.1.τv f_d.output), ℓ)

def ptrOrdR (ι : Interp CAtom) (τ_out : Ty) (αs : List Lifetime) (k : PtrQ × Atom) :
    (Ty × Ty × Loc) ⊕ Loc → LCode Loc BCK BC.Shape
  | .inl x => (shareIn { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ } x.2.1, x.2.2)
  | .inr ℓ => (shareIn ι (τ_out.open (αs.map some)), ℓ)

/-- **The call through a served pointer, on the clock.** The registry tells that the caller's pointer type is
    served by the declared function `g` (from now on). The bracket opens below the atoms of the merged context; the callee
    is entered at the atoms of its instance, the fresh lifetime at the bracket atom, and receives the orders that
    carry an argument of the caller, of a type `τ` live in `Γ`, to any type that BC's merged context, widened by the
    fresh lifetime, puts above the renaming of `τ`, read in the merged naming. -/
theorem clG_callServed (hB : ClBound GF (LCode Loc BCK BC.Shape) interpL) (ts : TypeSound D)
    (hco : ∀ w : World, CodesOk ι w) (hrd : ReadsOn ι.args)
    {ιc : Interp CAtom} {Γc : LftCtx} (hιa : ιc.args = ι.args) (hι0 : ιc.lft none = ι.lft none)
    (hcx : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w →
      FromBC.Models ιc.lft Γc w ∧ ∀ a ∈ Γc.live, Worlds.dead w (ιc.lft (some a)) = false)
    {P₀ : tProp GF (LCode Loc BCK BC.Shape)} {mk : PtrQ × Atom → Interp CAtom} {g : String} {shs : List BC.Shape}
    {f_d : FunDecl}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty} {αs : List Lifetime}
    (hDw : Adts.decls.WellFormed) (hf : Adts.decls.HasFunDecl g f_d)
    (hc : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes)
    (hP : Stable P) (hP₀ : Stable P₀) (hP₀n : NoBusyT P₀) (hJ : Adm F J)
    (hmk : ∀ k, (mk k).lft = atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live)
    {sk : Ty} {sh : BC.Shape} (hrc : (Ty.fnPtr n C τs τ_out).ReadsCode sk sh)
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls .empty)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γc α)
    (hsat : Γc.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γc)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γc) :
    ClG (interpR := interpL) ι F Γ iprop((fact (fun w => servesBC w (.item g shs) []
        (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P) ∗ P₀ ∗ J) ⊢
      |==> ∃ k F' F'',
      ⌜((k.1.ρm none = ι.lft none ∧ LftMorph (Option.map k.1.c) Γc k.1.Γm ∧ (∀ a ∈ Γc.live, k.1.c a ∈ k.1.Γm.live) ∧
          k.1.τv.map Ty.shape = shs ∧ PtrInst Adts.decls f_d k.1.τv τs τ_out αs k.1.Γm k.1.c k.1.γ k.1.lγ) ∧
          PtrFrame k F') ∧
        ReturnsAt ι Γ F (f_d.lftCtx hc) (mk k) F' F'' ∧ Adm F' (frameI F'' iprop(P₀ ∗ J))⌝ ∗
        ClG (mk k) F' (f_d.lftCtx hc) iprop(((□ ∀ x : (Ty × Ty × Loc) ⊕ Loc,
            ⌜PtrOrd Γc k x⌝ → leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τ_out αs k x)) ∗
            (fact (fun w => servesBC w (.item g shs) [] (.ty sk sh)
              ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P)) ∗
          frameI F'' iprop(P₀ ∗ J)) := by
  have hex : ∀ w hi, BL.View (catom ∘ ι.lft) Γ F.names F.base F.level hi w →
      servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft) →
      ∃ q, PtrData ιc Γc f_d shs τs τ_out αs w q :=
    fun w hi hv hS => ptrData_exists hDw hf (hcx w hi hv).1 (hcx w hi hv).2 hS hrc hτ hαlen hαlive hsat hlivek
      hliveout
  have hψ : ∀ w, Cl (interp := interpL) w iprop(RdI ∗ (fact (fun w => servesBC w (.item g shs) []
        (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P) ∗ P₀ ∗ J) ⊢
      ⌜servesBC w (.item g shs) [] (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)⌝ ∗
      Cl (interp := interpL) w iprop(RdI ∗ (fact (fun w => servesBC w (.item g shs) []
        (.ty sk sh) ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ∗ P) ∗ P₀ ∗ J) :=
    fun _ => by
      refine cl_fact (GF := GF) (Loc := Loc) (K := BCK) (B := BC.Shape) (interpR := interpL)
        (φ := fun w => servesBC w (.item g shs) [] (.ty sk sh)
          ((Ty.fnPtr n C τs τ_out).slots.map ιc.lft)) ?_
      iintro ⟨HR, ⟨#Hf, HP⟩, HPJ⟩
      isplitl []
      · iexact Hf
      · iframe
        iexact Hf
  refine clG_callAtW hB (bsOf := ptrBs f_d) (R := fun k => PtrOrd Γc k) (r := ptrOrdL ιc f_d)
    (q := ptrOrdR ιc τ_out αs) hψ (ptrAtoms ιc Γc f_d shs τs τ_out αs) (stable_sep stable_fact hP) hP₀ hP₀n hJ rfl
    hmk (fun w hi hv hS b hb => ?_) (fun w d hv hS hLd => ?_)
  · have h := hex w hi hv hS
    rw [ptrAtoms_of h] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact h.choose_spec.2.1 a (Finset.mem_toList.1 ha)
  · have h := hex w d hv hS
    rw [ptrAtoms_of h] at hLd ⊢
    obtain ⟨hM, -, h0, hmor, hcl, hde, hsh, hI⟩ := h.choose_spec
    obtain ⟨hγ, hlen, hl, -, hcons, -, -, -⟩ := id hI
    have hLm : ∀ y ∈ h.choose.Γm.live, (h.choose.ρm (some y)).atom ∈
        h.choose.Γm.live.toList.map fun a => (h.choose.ρm (some a)).atom :=
      fun y hy => List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩
    obtain ⟨hb, hcc⟩ := ptr_select hc hv hM hγ hLd hLm hlen hl hcons
    obtain ⟨hw, hmd⟩ := ptr_models hv hM hγ hLd hLm
    have hco' : ∀ u, CodesOk { ιc with lft := Function.update h.choose.ρm (some h.choose.γ) ⟨d, 0⟩ } u :=
      fun u => (hco w).congr hιa (by
        show Function.update h.choose.ρm (some h.choose.γ) ⟨d, 0⟩ none = _
        rw [Function.update_of_ne (by simp)]; exact h0.trans hι0)
    have hfg : Sound.ForgetsHf .empty ({ ιc with lft := Function.update h.choose.ρm (some h.choose.γ) ⟨d, 0⟩ } : Interp CAtom).args
        (w.below d (h.choose.Γm.live.toList.map fun a => (h.choose.ρm (some a)).atom)) :=
      ⟨fun a ha => by simp [TyVarForget, TyVarCtx.empty] at ha, by simp [TyVarCtx.empty], by
        show ReadsOn ιc.args; rw [hιa]; exact hrd⟩
    refine ⟨(h.choose, d), hb, hcc, ⟨⟨h0.trans hι0, hmor, hcl, hsh, hI⟩, ptr_frame hv hM hγ hLd hLm⟩,
      fun x hx => ?_⟩
    rcases x with x | ℓ
    · exact ⟨rfl, leHf_trans (ptr_arg_le h0 hcl hγ (fun y u hu => hde y u (hw.trans hu)) hx.1)
        (ts.subtype (AdtsDecls.decls_eq (D := D) ▸ hx.2.2) (AdtsDecls.decls_eq (D := D) ▸ hx.2.1) _ _ hfg (hco' _) hmd)⟩
    · obtain ⟨-, -, -, -, -, -, hout, -⟩ := hI
      have hwo : ((τ_out.open (αs.map some)).substLifetimes h.choose.c).WellFormed Adts.decls .empty :=
        Ty.WellFormed.substLifetimes _ (Ty.WellFormed.fnPtr_at hDw hτ hαlen).2.2
      exact ⟨rfl, leHf_trans (ts.subtype (AdtsDecls.decls_eq (D := D) ▸ hout)
        (AdtsDecls.decls_eq (D := D) ▸ hout.wf_bwd hDw hwo) _ _ hfg (hco' _) hmd)
        (ptr_arg_ge h0 hcl hγ (fun y u hu => hde y u (hw.trans hu)) hliveout)⟩

end BorrowCheck.BL.Clock
