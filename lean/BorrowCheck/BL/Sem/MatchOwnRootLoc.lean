module

public import BorrowCheck.BL.Sem.MatchOwnPureLoc
public import BorrowCheck.BL.Sem.SeenIROwnLoc
public import BorrowCheck.BL.Sem.LookHeadLoc
public import BorrowCheck.BL.Sem.NarrowWalkDSPureLoc

@[expose] public noncomputable section

/-! L4, located: THE ROOT SPLIT (C23) of case 3 at the resource level, unwired. `SatFR` / `ownOR` are `SatF` /
    `ownO` read through `Res` (the form `Codes.unf := Res` gives them); NORM-SAT; case (A) (a live lender at the
    normalised head: C21 (i), the look, UP, C10, `narrowHgS_show`); case (B) (the walk in hand). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- Every `key` step of the bound's path follows a `ref` step. -/
def KeyAfterRef (ss : List SStepG) : Prop := ∀ l r, ss = l ++ .key :: r → l.getLast? = some .ref

theorem KeyAfterRef.nil : KeyAfterRef [] := fun l r h => by cases l <;> simp at h

theorem KeyAfterRef.cons {s : SStepG} {ss : List SStepG} (hs : s ≠ .key) (h : KeyAfterRef ss) :
    KeyAfterRef (s :: ss) := by
  intro l r e
  cases l with
  | nil => simp only [List.nil_append, List.cons.injEq] at e; exact absurd e.1 hs
  | cons x l =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have h' := h l r e
    cases l with
    | nil => simp at h'
    | cons y l => simpa [List.getLast?_cons_cons] using h'

theorem KeyAfterRef.refKey {ss : List SStepG} (h : KeyAfterRef ss) : KeyAfterRef (.ref :: .key :: ss) := by
  intro l r e
  match l, e with
  | [], e => simp at e
  | [x], e => simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; simp [e.1]
  | x :: y :: l, e =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have h' := h l r e
    cases l with
    | nil => simp at h'
    | cons z l => simpa [List.getLast?_cons_cons] using h'

theorem KeyAfterRef.keyRP {ss : List SStepG} (h : KeyAfterRef ss) (c : Share CAtom K B × Loc) : KeyRP c ss :=
  fun l r e => .inl (h l r e)

/-- The tag read at the cell is an alternative of the bound's cell. -/
def TagAt (w : World) (old : Share CAtom K B) (b' : B) (m : Nat) : Prop :=
  ∀ b alts, old.hdR (dead w) = .variant b alts → b' = b ∧ ∃ a ∈ alts, a.1 = m

theorem LookInv.tagAt {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {w : World} {b' : B} {m : Nat}
    {σs : List (Share CAtom K B)} {ℓz : Loc} {old : Share CAtom K B}
    (hz : LookInv L D w (.variant b' [(m, σs)], ℓz) old) : TagAt w old b' m := by
  intro b alts ho
  obtain ⟨R, hR, hle⟩ := hz
  have mm := leR_iff.1 hle w le_rfl
  rw [ho] at mm
  cases hR <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at mm <;>
    (obtain ⟨h1, c, hc, -⟩ := mm; exact ⟨h1, _, hc, rfl⟩)

/-- The bound's side of the look, with the world's deaths, is the look's live path. -/
theorem PathAts.liveP {w : World} {dl lv : CAtom → Prop} (hdl : ∀ m, dl m → dead w m = true)
    (hlv : ∀ a, lv a → dead w a = false) {U : Share CAtom K B} {ss : List SStepG} (h : PathAts dl lv U ss) :
    LiveP w U ss := by
  induction h with
  | nil => exact .nil
  | tup hu _ ih => exact .tup hu ih
  | con hu _ ih => exact .con hu ih
  | box _ ih => exact .box ih
  | ref _ ih => exact .ref ih
  | loan hm _ ih => exact .loan (World.dead_iff.1 (hdl _ hm)) ih
  | shr _ ih => exact .shr ih
  | key ha _ ih =>
    exact .key (fun h => by have := World.dead_iff.2 h; rw [hlv _ ha] at this; cases this) ih
  | own ha _ ih =>
    exact .own (fun h => by have := World.dead_iff.2 h; rw [hlv _ ha] at this; cases this) ih

/-- Every `key`/`own` step along the bound's path sits on an unhidden atom. -/
inductive OpenP (w : World) : Share CAtom K B → List SStepG → Prop
  | nil {U : Share CAtom K B} : OpenP w U []
  | tup {Us : List (Share CAtom K B)} {i : Nat} {u : Share CAtom K B} {P : List SStepG} :
      Us[i]? = some u → OpenP w u P → OpenP w (.tuple Us) (.tup i :: P)
  | con {b : B} {n : Nat} {us : List (Share CAtom K B)} {j : Nat} {u : Share CAtom K B} {P : List SStepG} :
      us[j]? = some u → OpenP w u P → OpenP w (.variant b [(n, us)]) (.con n j :: P)
  | box {b : B} {u : Share CAtom K B} {P : List SStepG} : OpenP w u P → OpenP w (.ptr b u) (.box :: P)
  | ref {b : B} {u : Share CAtom K B} {P : List SStepG} : OpenP w u P → OpenP w (.ptr b u) (.ref :: P)
  | loan {m : CAtom} {u : Share CAtom K B} {P : List SStepG} : OpenP w u P → OpenP w (.life .none m u) (.loan :: P)
  | shr {m : CAtom} {u : Share CAtom K B} {P : List SStepG} : OpenP w u P → OpenP w (.life .show m u) (.shr :: P)
  | key {a : CAtom} {C P' : Share CAtom K B} {L : Layout B} {P : List SStepG} :
      a.atom ∉ w.hid → OpenP w C P → OpenP w (.life (.edit C P') a (.none L)) (.key :: P)
  | own {a m : CAtom} {C P' F : Share CAtom K B} {P : List SStepG} :
      a.atom ∉ w.hid → OpenP w C P → OpenP w (.life (.edit C P') a (.life .none m F)) (.own :: P)

theorem PathAts.openP {w : World} {dl lv : CAtom → Prop}
    (hop : ∀ a, lv a → a.atom ∉ w.hid) {U : Share CAtom K B} {ss : List SStepG} (h : PathAts dl lv U ss) :
    OpenP w U ss := by
  induction h with
  | nil => exact .nil
  | tup hu _ ih => exact .tup hu ih
  | con hu _ ih => exact .con hu ih
  | box _ ih => exact .box ih
  | ref _ ih => exact .ref ih
  | loan _ _ ih => exact .loan ih
  | shr _ ih => exact .shr ih
  | key ha _ ih => exact .key (hop _ ha) ih
  | own ha _ ih => exact .own (hop _ ha) ih

end Pure

section Sat

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- `SatF` read through `Res`: some unfolding of the stored code through a held log is below `τ` from now on. -/
def SatFR (c : Share CAtom K B × Loc) (τ : Share CAtom K B) : T :=
  iprop(∃ (R : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom),
    ⌜Res (finOf Zs) (· ∈ Ds) c R⌝ ∧ (evLog (GF := GF) Zs Ds ∗ leF ((R, c.2) : LCode Loc K B) (τ, c.2)))

/-- The owner's place of type `τ`, read through `Res`. -/
def ownOR (g : Option ℚ) (τ : Share CAtom K B) (ℓ : Loc) : T := iprop(∃ σ, SatFR (σ, ℓ) τ ∗ rawO g σ ℓ)

theorem leF_of_at {w : World} {R τ : Share CAtom K B} {ℓ : Loc} (h : w ⊩ R ≤ₕ τ) :
    now (· = w) ⊢@{T} leF ((R, ℓ) : LCode Loc K B) (τ, ℓ) :=
  (now_mono fun w' (e : w' = w) v hv =>
    (⟨rfl, leHf_mono h (e ▸ hv)⟩ : Codes.le (W := World) v ((R, ℓ) : LCode Loc K B) (τ, ℓ))).trans fact_of_now

theorem satFR_of_res {w : World} {σ R τ : Share CAtom K B} {ℓ : Loc} {Zs : SLog Loc K B} {Ds : List Atom}
    (hR : Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R) (h : w ⊩ R ≤ₕ τ) :
    now (· = w) ∗ evLog (GF := GF) Zs Ds ⊢@{T} SatFR (σ, ℓ) τ := by
  unfold SatFR
  iintro ⟨#Hw, Hl⟩
  iexists R, Zs, Ds
  isplit
  · ipureintro; exact hR
  · isplitl [Hl]; iexact Hl
    iapply (leF_of_at (GF := GF) (Loc := Loc) (ℓ := ℓ) h); iexact Hw

/-- `SatF` gives `SatFR` (the real codes' `Codes.unf` is `Res` by definition). -/
theorem satF_satFR {σ τ : Share CAtom K B} {ℓ : Loc} :
    SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ⊢@{T} SatFR (σ, ℓ) τ := by
  unfold SatF SatFR
  iintro ⟨%R, %Zs, %Ds, %h, Hl, #Hle⟩
  obtain ⟨R₁, R₂⟩ := R
  obtain ⟨e, hR⟩ : R₂ = ℓ ∧ Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R₁ := h
  subst e
  iexists R₁, Zs, Ds
  isplit
  · ipureintro; exact hR
  · isplitl [Hl]; iexact Hl; iexact Hle

theorem ownOR_ownO [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
    [RdrSwitch GF Loc Val K B interpI] {g : Option ℚ} {τ : Share CAtom K B} {ℓ : Loc} :
    ownOR g τ ℓ ⊢@{T} ownO g τ ℓ := by
  unfold ownO ownOR SatF SatFR
  iintro ⟨%σ, ⟨%R, %Zs, %Ds, %h, Hl, #Hle⟩, HR⟩
  iexists σ
  isplitr [HR]
  · iexists (R, ℓ), Zs, Ds
    isplit
    · ipureintro; exact (RdrSwitch.hU (GF := GF) (Val := Val) _ _ _ _).2 ⟨rfl, h⟩
    · isplitl [Hl]; iexact Hl; iexact Hle
  · iexact HR

theorem rdI_index [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
    [IslandsIdxTok GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI] :
    RdI ⊢@{T} ∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n -∗ RdI) := by
  have h := rdI_switch (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI)
  iintro HR
  ihave ⟨%n, Hn⟩ := h.1 $$ HR
  iexists n
  isplitl [Hn]
  · iexact Hn
  · iintro Hn; iapply h.2; iexists n; iexact Hn

end Sat

section Root

open BorrowCheck.BC FromBC

variable [Adts] {Δ : DeclCtx} [AdtsDecls Δ] {T₀ : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {τs : List Ty} {ι : Interp CAtom}
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsEx GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- EndOk's cell at the scrutinee's declared type, after the void ADT. -/
theorem shareIn_adt_hdR (hd : Δ.HasTypeDecl T₀ T_d) (hne : T_d.constructors ≠ [])
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) (d : CAtom → Bool) :
    ∃ b alts, (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)).hdR d = .variant b alts := by
  rw [shareIn_adt']
  have hallz : NomAlt.allZero (Leaf.unfoldEx (Shape.adt T₀ (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι))) = true := by
    rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz
  rw [Share.hdR_nom hallz, unfold_shareIn_adt hd αs τs hz]
  generalize hA : declAlts _ _ _ _ _ _ = alts
  have h : alts ≠ [] := by rw [← hA]; unfold declAlts; simpa using hne
  match alts, h with
  | x :: xs, _ => exact ⟨_, _, rfl⟩

theorem tagAt_adt (hd : Δ.HasTypeDecl T₀ T_d) (hne : T_d.constructors ≠ [])
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) {w : World} {b' : Shape} {k : Nat}
    (h : TagAt w (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)) b' k) :
    b' = .adt T₀ (τs.map ι.shapeOf) ∧ k < T_d.constructors.length := by
  have e : ∃ alts, (shareIn ι (.adt T₀ (αs.map LftVar.ofOpt) τs)).hdR (dead w) =
      .variant (.adt T₀ (τs.map ι.shapeOf)) alts ∧ ∀ a ∈ alts, a.1 < T_d.constructors.length := by
    rw [shareIn_adt']
    have hallz : NomAlt.allZero (Leaf.unfoldEx (Shape.adt T₀ (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
        (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι))) = true := by
      rw [unfoldEx_shareIn_adt hd, declAltsEx_allZero_iff]; exact hz
    rw [Share.hdR_nom hallz, unfold_shareIn_adt hd αs τs hz]
    generalize hA : declAlts _ _ _ _ _ _ = alts
    have hn : alts ≠ [] := by rw [← hA]; unfold declAlts; simpa using hne
    have hl : ∀ a ∈ alts, a.1 < T_d.constructors.length := by
      rw [← hA]; unfold declAlts; intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 ha
      exact hi
    match alts, hn, hl with
    | x :: xs, _, hl => exact ⟨_, rfl, hl⟩
  obtain ⟨alts, e, hl⟩ := e
  obtain ⟨h1, a, ha, rfl⟩ := h _ _ e
  exact ⟨h1, hl a ha⟩

/-- EndOk's cell at a non-empty set of variants. -/
theorem shareIn_variants_hdR {V : List (Option (List Ty))}
    (hne : ∃ n υs, Variants.lookup V n = some υs) (d : CAtom → Bool) :
    ∃ b alts, (shareIn ι (.variants T₀ τs V)).hdR d = .variant b alts := by
  rw [shareIn_variants]
  generalize hA : shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V = alts
  have h : alts ≠ [] := by
    obtain ⟨n, υs, hlu⟩ := hne
    intro he
    have hmem : (n, υs.map (shareIn ι)) ∈ alts := hA ▸ mem_shareVariants_iff.mpr ⟨υs, hlu, rfl⟩
    rw [he] at hmem
    cases hmem
  exact ⟨_, alts, Share.hdR_variant h⟩

theorem tagAt_variants {V : List (Option (List Ty))}
    (hne : ∃ n υs, Variants.lookup V n = some υs) {w : World} {b' : Shape} {k : Nat}
    (h : TagAt w (shareIn ι (.variants T₀ τs V)) b' k) :
    b' = .adt T₀ (τs.map ι.shapeOf) ∧ ∃ υs, Variants.lookup V k = some υs := by
  have e : ∃ alts, (shareIn ι (.variants T₀ τs V)).hdR (dead w) =
      .variant (.adt T₀ (τs.map ι.shapeOf)) alts ∧ ∀ a ∈ alts, ∃ υs, Variants.lookup V a.1 = some υs := by
    rw [shareIn_variants]
    generalize hA : shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V = alts
    have hn : alts ≠ [] := by
      obtain ⟨n, υs, hlu⟩ := hne
      intro he
      have hmem : (n, υs.map (shareIn ι)) ∈ alts := hA ▸ mem_shareVariants_iff.mpr ⟨υs, hlu, rfl⟩
      rw [he] at hmem
      cases hmem
    have hl : ∀ a ∈ alts, ∃ υs, Variants.lookup V a.1 = some υs := by
      intro a ha
      rw [← hA] at ha
      obtain ⟨υs, hlu, -⟩ := mem_shareVariants_iff.mp ha
      exact ⟨υs, hlu⟩
    exact ⟨alts, Share.hdR_variant hn, hl⟩
  obtain ⟨alts, e, hl⟩ := e
  obtain ⟨h1, a, ha, rfl⟩ := h _ _ e
  exact ⟨h1, hl a ha⟩

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- The owner's witness, deeply normal with no pin on top and not void, below its type after unfolding
    (`own_dnfP`, `own_dnfS`). -/
theorem ownO_dnfR {g : Option ℚ} {τ : Share CAtom BCK Shape} {ℓ : Loc} :
    ownO g τ ℓ ⊢@{TP} upd (interp := interpI) iprop(∃ σ₀ : Share CAtom BCK Shape,
      ⌜(∀ x υ, σ₀ ≠ .pin x υ) ∧ ¬ σ₀.Void⌝ ∧
      (SatF ((σ₀, ℓ) : LCode Loc BCK Shape) (τ, ℓ) ∗ dnfN σ₀ ∗ rawO g σ₀ ℓ)) := by
  cases g with
  | none =>
    rw [ownO_none]
    iintro HO
    imod (own_dnfP (GF := GF) (τ := τ) (ℓ := ℓ)) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
    by_cases hv : σ.Void
    · ihave %f := ((rawI_void (GF := GF) (ℓ := ℓ) hv).trans false_elim : _ ⊢@{TP} ⌜False⌝) $$ HR
      exact f.elim
    imodintro
    iexists σ
    isplit; ipureintro; exact ⟨hp, hv⟩
    isplitl [Hs]; iexact Hs
    isplitl []; iexact HD
    rw [rawO_none]; iexact HR
  | some l =>
    unfold ownO
    iintro ⟨%σ, Hs, HG⟩
    have hG : rawO (GF := GF) (some l) σ ℓ ⊢@{TP} SeatR l σ ℓ := by rw [rawO_some]; exact and_elim_r
    ihave HS := hG $$ HG
    imod (own_dnfS (GF := GF) (σ := σ) (τ := τ) (ℓ := ℓ) (l := l)) $$ [Hs HS] with ⟨%σ₀, Hs, #HD, HS⟩
    · isplitl [Hs]; iexact Hs; iexact HS
    by_cases hv : σ₀.unpin.Void
    · ihave %f := ((seatR_unpin (GF := GF) (l := l) (σ := σ₀) (ℓ := ℓ)).trans
        ((seatR_false (GF := GF) (rawI_void (GF := GF) (ℓ := ℓ) hv)).trans false_elim) : _ ⊢@{TP} ⌜False⌝) $$ HS
      exact f.elim
    ihave Hs := (satF_unpin (GF := GF) (σ := σ₀) (τ := τ) (ℓ := ℓ)) $$ [Hs]
    · isplitl [Hs]; iexact Hs; iexact HD
    ihave HS := (seatR_unpin (GF := GF) (l := l) (σ := σ₀) (ℓ := ℓ)) $$ HS
    ihave HG := ((rawI_seated_celled (GF := GF) (σ := σ₀.unpin) (ℓ := ℓ) (l := l) (ℓ' := ℓ)).trans
      (and_mono_left (pure_mono fun h => ⟨h, rfl⟩)) : SeatR l σ₀.unpin ℓ ⊢@{TP} GuardR l σ₀.unpin ℓ) $$ HS
    imodintro
    iexists σ₀.unpin
    isplit; ipureintro; exact ⟨unpin_not_pin σ₀, hv⟩
    isplitl [Hs]; iexact Hs
    isplitl []
    · iapply (dnfN_unpinU (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ₀)); iexact HD
    rw [rawO_some]; iexact HG

/-- `whnf_cases` on the code alone: its last branch is a silent code off the surface. -/
theorem whnf_casesD {w : World} {σ₀ : Share CAtom BCK Shape} (hW : σ₀.Whnf (dead w)) :
    (∃ a X, σ₀ = .life .show a X ∧ a.atom ∉ w.dead) ∨ StopZ w σ₀ ∨
      (∀ ℓ : Loc, rawI (GF := GF) σ₀ ℓ ⊢@{TP} False) ∨ (¬ σ₀.Surface (dead w) ∧ σ₀.silent (dead w) = true) := by
  obtain ⟨hs', hg⟩ := hW
  by_cases hs : σ₀.Surface (dead w)
  · cases σ₀ with
    | pin => exact hs.elim
    | nom => exact .inr (.inr (.inl fun _ => by rw [rawI]))
    | fn n ats b =>
      cases n with
      | decl => exact .inr (.inl trivial)
      | ty => exact .inr (.inr (.inl fun _ => by rw [rawI]))
    | variant b alts =>
      rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
      · exact .inr (.inr (.inl fun _ => by rw [rawI, rawAltsI]))
      · exact .inr (.inl ⟨n, σs, rfl⟩)
      · exact .inr (.inr (.inl fun _ => by rw [rawI, rawAltsI]))
    | ex ats τ =>
      cases τ with
      | variant b alts =>
        rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
        · exact .inr (.inr (.inl fun _ => by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right))
        · exact .inr (.inl ⟨b, n, σs, rfl⟩)
        · exact .inr (.inr (.inl fun _ => by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right))
      | _ => exact .inr (.inr (.inl fun _ => by rw [rawI_ex_other (by intro _ _ e; cases e)]))
    | life π a X =>
      have ha : a.atom ∉ w.dead := fun h => by
        simp only [Share.Surface] at hs; rw [IslandsReal.dead_iff.mpr h] at hs; cases hs
      cases π with
      | none => exact .inr (.inl ha)
      | «show» => exact .inl ⟨a, X, rfl, ha⟩
      | read V =>
        cases X with
        | none L => exact .inr (.inl ⟨L, rfl⟩)
        | _ => exact .inr (.inr (.inl fun _ => by rw [rawI]; intro _ h; cases h))
      | edit C P =>
        refine .inr (.inl ⟨fun h => (ha h).elim, fun _ => ?_⟩)
        have hsil : X.silent (dead w) = true := by
          by_contra h
          exact hg ⟨by simpa [Share.Surface] using hs, by simpa using h⟩
        exact Share.hollow_of_silent hsil
    | _ => exact .inr (.inl trivial)
  · exact .inr (.inr (.inr ⟨hs, hs'.resolve_left hs⟩))

/-- A deeply normal silent code off the surface unfolds to a silent code. -/
theorem silent_res {L : Slot → (Share CAtom BCK Shape × Loc) → Prop} {D : Atom → Prop} {d : CAtom → Bool}
    {σ₀ R : Share CAtom BCK Shape} {ℓ : Loc} (hp : ∀ x υ, σ₀ ≠ .pin x υ) (hn : σ₀.dnf d = true)
    (hS : ¬ σ₀.Surface d) (hs : σ₀.silent d = true) (h : Res L D (σ₀, ℓ) R) : R.silent d = true := by
  cases σ₀ with
  | pin x υ => exact absurd rfl (hp x υ)
  | life π a κ =>
    have ha : d a = true := by simpa [Share.Surface] using hS
    cases π with
    | none => simp [Share.dnf, ha] at hn
    | «show» => simp [Share.dnf, ha] at hn
    | edit C P =>
      cases κ with
      | none L₀ =>
        rcases ResF.inv_edit h with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
        · exact hs
        · simp [Share.silent, ha]
        · rw [ResF.inv_noneLeaf hσ]; simp [Share.silent, ha]
      | _ => simp [Share.dnf, ha] at hn
    | read ρ =>
      rcases ResF.inv_read h with rfl | ⟨ρ', L₀, -, rfl, rfl, -⟩
      · exact hs
      · simp [Share.silent, ha]
  | _ => simp [Share.Surface] at hS

/-- C23's split on the deeply normal head, at the real unfolding: (A) a live lender, (B) a stop node in hand; each
    with the unfolding through a held log below the owner's type. -/
theorem matchOwn_split {g : Option ℚ} {A : CAtom} {U : Share CAtom BCK Shape} {ℓ : Loc} {w : World}
    (hU : U.hollow (dead w) = false) :
    now (· = w) ∗ ownO g (.life .show A U) ℓ ⊢@{TP} upd (interp := interpI) iprop(
      (∃ (s : CAtom) (X R : Share CAtom BCK Shape) (Zs : SLog Loc BCK Shape) (Ds : List Atom),
        ⌜s.atom ∉ w.dead ∧ Res (finOf Zs) (· ∈ Ds) (.life .show s X, ℓ) R ∧ w ⊩ R ≤ₕ .life .show A U⌝ ∧
        (evLog (GF := GF) Zs Ds ∗ alive s.atom ∗ rawO g (.life .show s X) ℓ)) ∨
      (∃ (σ₀ R : Share CAtom BCK Shape) (Zs : SLog Loc BCK Shape) (Ds : List Atom),
        ⌜StopZ w σ₀ ∧ σ₀.dnf (dead w) = true ∧ Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) R ∧ w ⊩ R ≤ₕ .life .show A U⌝ ∧
        (evLog (GF := GF) Zs Ds ∗ rawO g σ₀ ℓ))) := by
  iintro ⟨#Hw, HO⟩
  imod (ownO_dnfR (GF := GF) (g := g) (τ := .life .show A U) (ℓ := ℓ)) $$ HO with ⟨%σ₀, %⟨hp, hv⟩, Hs, #HD, HX⟩
  have hSF : SatF ((σ₀, ℓ) : LCode Loc BCK Shape) (.life .show A U, ℓ) ⊢@{TP}
      ∃ (R : Share CAtom BCK Shape) (Zs : SLog Loc BCK Shape) (Ds : List Atom),
        ⌜Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) R⌝ ∧
          (evLog (GF := GF) Zs Ds ∗ leF ((R, ℓ) : LCode Loc BCK Shape) (.life .show A U, ℓ)) := by
    have h := satF_satFR (GF := GF) (σ := σ₀) (τ := .life .show A U) (ℓ := ℓ); unfold SatFR at h; exact h
  ihave ⟨%R, %Zs, %Ds, %hR, #Hl, #Hle⟩ := hSF $$ Hs
  ihave %hDs := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  ihave %hle := (leF_atw (GF := GF) (w := w) (c := ((R, ℓ) : LCode Loc BCK Shape)) (c' := (.life .show A U, ℓ)))
    $$ [Hw Hle]
  · iframe Hw Hle
  have hat : now (· = w) ∗ dnfN σ₀ ⊢@{TP} ⌜σ₀.dnf (dead w) = true⌝ := by unfold dnfN; exact now_at
  ihave %hd := hat $$ [Hw HD]
  · isplitl []; iexact Hw; iexact HD
  have hu : σ₀.unpin = σ₀ := unpin_of_not_pin hp
  have hW : σ₀.Whnf (dead w) := by
    have := Share.dnf_whnf_unpin σ₀ hd (by rwa [hu]); rwa [hu] at this
  rcases whnf_casesD (GF := GF) (Loc := Loc) hW with ⟨s, X, rfl, hs⟩ | hst | hF | ⟨hS, hsil⟩
  · ihave #Ha := (alive_at (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) hs) $$ Hw
    imodintro
    ileft
    iexists s, X, R, Zs, Ds
    isplit
    · ipureintro; exact ⟨hs, hR, hle.2⟩
    · isplitl []; iexact Hl; isplitl []; iexact Ha; iexact HX
  · imodintro
    iright
    iexists σ₀, R, Zs, Ds
    isplit
    · ipureintro; exact ⟨hst, hd, hR, hle.2⟩
    · isplitl []; iexact Hl; iexact HX
  · ihave %f := ((rawO_rawI.trans (hF ℓ)).trans false_elim : _ ⊢@{TP} ⌜False⌝) $$ HX
    exact f.elim
  · have hh := hollow_of_leR (leR_show_iff.1 (leHf_leR hle.2))
      (Share.hollow_of_silent (silent_res hp hd hS hsil hR))
    rw [hU] at hh; cases hh

end Root

end BorrowCheck.BL.ResCore
