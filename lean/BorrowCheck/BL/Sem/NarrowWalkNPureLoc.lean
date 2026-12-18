module

public import BorrowCheck.BL.Sem.NarrowDSRepPureLoc
public import BorrowCheck.BL.Sem.ResCoreLoc

@[expose] public noncomputable section

/-! The narrowing's walk crosses a continuation only at a dead wrapper (`CrossedN`), and (DEAD-SELF) there
    (`WalkDSN`) is all the narrowing asks. The witness is re-unfolded along the walk (`walk_reunfold`): at each crossed
    dead wrapper its content is replaced by an unfolding that pays its own promise and is funded. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Order

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

/-- The nodes crossed by the walk along `P`: a continuation only below a dead wrapper. -/
inductive CrossedN (N : A → Prop) : Share A K B → List SStepG → Share A K B → Prop
  | here {x : Share A K B} {P : List SStepG} : CrossedN N x P x
  | pin {y : Nat} {σ z : Share A K B} {P : List SStepG} : CrossedN N σ P z → CrossedN N (.pin y σ) P z
  | lend {a : A} {σ z : Share A K B} {P : List SStepG} : CrossedN N σ P z → CrossedN N (.life .show a σ) P z
  | cont {C P₁ σ z : Share A K B} {e : A} {P : List SStepG} :
      N e → CrossedN N σ P z → CrossedN N (.life (.edit C P₁) e σ) P z
  | tup {ys : List (Share A K B)} {i : Nat} {z : Share A K B} {P : List SStepG} (hi : i < ys.length) :
      CrossedN N ys[i] P z → CrossedN N (.tuple ys) (.tup i :: P) z
  | con {b : B} {n j : Nat} {ys : List (Share A K B)} {z : Share A K B} {P : List SStepG} (hj : j < ys.length) :
      CrossedN N ys[j] P z → CrossedN N (.variant b [(n, ys)]) (.con n j :: P) z
  | box {b : B} {y z : Share A K B} {P : List SStepG} : CrossedN N y P z → CrossedN N (.ptr b y) (.box :: P) z
  | ref {b : B} {y z : Share A K B} {P : List SStepG} : CrossedN N y P z → CrossedN N (.ptr b y) (.ref :: P) z
  | loan {x z : Share A K B} {P : List SStepG} : CrossedN N x P z → CrossedN N x (.loan :: P) z
  | shr {x z : Share A K B} {P : List SStepG} : CrossedN N x P z → CrossedN N x (.shr :: P) z
  | key {C P₁ κ z : Share A K B} {a : A} {P : List SStepG} :
      CrossedN N C P z → CrossedN N (.life (.edit C P₁) a κ) (.key :: P) z
  | own {C P₁ κ z : Share A K B} {a : A} {P : List SStepG} :
      CrossedN N C P z → CrossedN N (.life (.edit C P₁) a κ) (.own :: P) z

theorem CrossedN.crossed {N : A → Prop} {x z : Share A K B} {P : List SStepG} (h : CrossedN N x P z) :
    Crossed x P z := by
  induction h with
  | here => exact .here
  | pin _ ih => exact .pin ih
  | lend _ ih => exact .lend ih
  | cont _ _ ih => exact .cont ih
  | tup hi _ ih => exact .tup hi ih
  | con hj _ ih => exact .con hj ih
  | box _ ih => exact .box ih
  | ref _ ih => exact .ref ih
  | loan _ ih => exact .loan ih
  | shr _ ih => exact .shr ih
  | key _ ih => exact .key ih
  | own _ ih => exact .own ih

theorem CrossedN.of_loan {N : A → Prop} {x z : Share A K B} {P : List SStepG} (h : CrossedN N x (.loan :: P) z) :
    CrossedN N x P z := by
  generalize e : (SStepG.loan :: P) = Q at h
  induction h with
  | here => exact .here
  | pin _ ih => exact .pin (ih e)
  | lend _ ih => exact .lend (ih e)
  | cont hn _ ih => exact .cont hn (ih e)
  | loan h => cases e; exact h
  | tup | con | box | ref | shr | key | own => cases e

theorem CrossedN.of_shr {N : A → Prop} {x z : Share A K B} {P : List SStepG} (h : CrossedN N x (.shr :: P) z) :
    CrossedN N x P z := by
  generalize e : (SStepG.shr :: P) = Q at h
  induction h with
  | here => exact .here
  | pin _ ih => exact .pin (ih e)
  | lend _ ih => exact .lend (ih e)
  | cont hn _ ih => exact .cont hn (ih e)
  | shr h => cases e; exact h
  | tup | con | box | ref | loan | key | own => cases e

/-- (DEAD-SELF) at the dead wrappers the walk crosses. -/
def WalkDSN (w : W) (N : A → Prop) (x : Share A K B) (P : List SStepG) : Prop :=
  ∀ C P₁ e σ, CrossedN N x P (.life (.edit C P₁) e σ) → N e → ∀ v, w ≤ v → v ⊩ C ≤ₕ P₁ ∧ C.FundedH v

variable {w : W} {N : A → Prop}

theorem WalkDS.walkDSN {x : Share A K B} {P : List SStepG} (h : WalkDS w N x P) : WalkDSN w N x P :=
  fun C P₁ e σ hc => h C P₁ e σ hc.crossed

theorem WalkDSN.sub {x x' : Share A K B} {P P' : List SStepG} (h : WalkDSN w N x P)
    (f : ∀ z, CrossedN N x' P' z → CrossedN N x P z) : WalkDSN w N x' P' :=
  fun C P₁ e σ hc => h C P₁ e σ (f _ hc)

theorem walkDSN_iff {x : Share A K B} {P : List SStepG} : WalkDSN w N x P ↔ ∀ z, CrossedN N x P z → DSAt w N z :=
  ⟨fun h z hz C P₁ e σ ez => by subst ez; exact h C P₁ e σ hz, fun h C P₁ e σ hz => h _ hz C P₁ e σ rfl⟩

theorem WalkDSN.of_loan {x : Share A K B} {P : List SStepG} (h : WalkDSN w N x (.loan :: P)) : WalkDSN w N x P :=
  h.sub fun _ => .loan

theorem WalkDSN.of_shr {x : Share A K B} {P : List SStepG} (h : WalkDSN w N x (.shr :: P)) : WalkDSN w N x P :=
  h.sub fun _ => .shr

theorem WalkDSN.loan {x : Share A K B} {P : List SStepG} (h : WalkDSN w N x P) : WalkDSN w N x (.loan :: P) :=
  h.sub fun _ hc => hc.of_loan

theorem WalkDSN.shr {x : Share A K B} {P : List SStepG} (h : WalkDSN w N x P) : WalkDSN w N x (.shr :: P) :=
  h.sub fun _ hc => hc.of_shr

theorem walkDSN_variant_nil {b : B} {alts : List (Nat × List (Share A K B))} : WalkDSN w N (.variant b alts) [] :=
  fun _ _ _ _ hc => by cases hc

theorem walkDSN_pin {y : Nat} {σ : Share A K B} {P : List SStepG} (h : WalkDSN w N σ P) :
    WalkDSN w N (.pin y σ) P := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.pin y σ = x at hc
  induction hc generalizing σ with
  | here => intro C P₁ e κ ez; subst ez; cases ex
  | pin hc' _ => cases ex; exact walkDSN_iff.1 h _ hc'
  | loan _ ih => exact ih h.of_loan ex
  | shr _ ih => exact ih h.of_shr ex
  | _ => cases ex

theorem walkDSN_lend {a : A} {σ : Share A K B} {P : List SStepG} (h : WalkDSN w N σ P) :
    WalkDSN w N (.life .show a σ) P := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.life .show a σ = x at hc
  induction hc generalizing σ with
  | here => intro C P₁ e κ ez; subst ez; cases ex
  | lend hc' _ => cases ex; exact walkDSN_iff.1 h _ hc'
  | loan _ ih => exact ih h.of_loan ex
  | shr _ ih => exact ih h.of_shr ex
  | _ => cases ex

theorem walkDSN_repl {R P₁ σ : Share A K B} {e : A} {P : List SStepG} (hhere : DSAt w N (.life (.edit R P₁) e σ))
    (hR : ∀ P', WalkDSN w N R P') (h : WalkDSN w N σ P) : WalkDSN w N (.life (.edit R P₁) e σ) P := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.life (.edit R P₁) e σ = x at hc
  induction hc generalizing σ with
  | here => subst ex; exact hhere
  | cont _ hc' _ => cases ex; exact walkDSN_iff.1 h _ hc'
  | key hc' _ => cases ex; exact walkDSN_iff.1 (hR _) _ hc'
  | own hc' _ => cases ex; exact walkDSN_iff.1 (hR _) _ hc'
  | loan _ ih => exact ih hhere h.of_loan ex
  | shr _ ih => exact ih hhere h.of_shr ex
  | _ => cases ex

theorem walkDSN_live {C P₁ κ : Share A K B} {e : A} {s : SStepG} {P : List SStepG} (hn : ¬ N e)
    (hs : s = .key ∨ s = .own) (hC : WalkDSN w N C P) : WalkDSN w N (.life (.edit C P₁) e κ) (s :: P) := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.life (.edit C P₁) e κ = x at hc
  generalize eP : (s :: P) = Q at hc
  cases hc with
  | here => intro C' P' e' σ' ez he; subst ez; cases ex; exact absurd he hn
  | cont he _ => cases ex; exact absurd he hn
  | key hc' => cases ex; cases eP; exact walkDSN_iff.1 hC _ hc'
  | own hc' => cases ex; cases eP; exact walkDSN_iff.1 hC _ hc'
  | loan => cases eP; rcases hs with h | h <;> cases h
  | shr => cases eP; rcases hs with h | h <;> cases h
  | _ => first | (cases eP; done) | (cases ex; done) | (cases ex; cases eP; done)

theorem walkDSN_tup {ys : List (Share A K B)} {i : Nat} {y' : Share A K B} {P : List SStepG}
    (h : WalkDSN w N y' P) : WalkDSN w N (.tuple (ys.set i y')) (.tup i :: P) := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.tuple (ys.set i y') = x at hc
  generalize eP : (SStepG.tup i :: P) = Q at hc
  cases hc with
  | here => intro C P₁ e κ ez; subst ez; cases ex
  | tup hj hc' =>
    cases ex; cases eP
    simp only [List.getElem_set_self] at hc'
    exact walkDSN_iff.1 h _ hc'
  | _ => first | (cases eP; done) | (cases ex; done) | (cases ex; cases eP; done)

theorem walkDSN_con {b : B} {n j : Nat} {ys : List (Share A K B)} {y' : Share A K B} {P : List SStepG}
    (h : WalkDSN w N y' P) : WalkDSN w N (.variant b [(n, ys.set j y')]) (.con n j :: P) := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.variant b [(n, ys.set j y')] = x at hc
  generalize eP : (SStepG.con n j :: P) = Q at hc
  cases hc with
  | here => intro C P₁ e κ ez; subst ez; cases ex
  | con hj hc' =>
    cases ex; cases eP
    simp only [List.getElem_set_self] at hc'
    exact walkDSN_iff.1 h _ hc'
  | _ => first | (cases eP; done) | (cases ex; done) | (cases ex; cases eP; done)

theorem walkDSN_ptr {b : B} {y' : Share A K B} {s : SStepG} {P : List SStepG} (hs : s = .box ∨ s = .ref)
    (h : WalkDSN w N y' P) : WalkDSN w N (.ptr b y') (s :: P) := by
  refine walkDSN_iff.2 fun z hc => ?_
  generalize ex : Share.ptr b y' = x at hc
  generalize eP : (s :: P) = Q at hc
  cases hc with
  | here => intro C P₁ e κ ez; subst ez; cases ex
  | box hc' => cases ex; cases eP; exact walkDSN_iff.1 h _ hc'
  | ref hc' => cases ex; cases eP; exact walkDSN_iff.1 h _ hc'
  | loan => cases eP; rcases hs with h | h <;> cases h
  | shr => cases eP; rcases hs with h | h <;> cases h
  | _ => first | (cases eP; done) | (cases ex; done) | (cases ex; cases eP; done)

section Gen

variable {old new : Share A K B} {Q : Share A K B → Prop}

/-- `narrowHgS_gen` under (DEAD-SELF) at the dead wrappers the walk crosses. -/
theorem narrowHgS_genN (hN : ∀ e, N e → dead w e) (hl : new.layout = old.layout) (hp : new.pinOf = old.pinOf)
    (hsil : ∀ d, new.silent d = old.silent d) (hhol : ∀ d, new.hollow d = old.hollow d)
    (ho : ∀ d, (∀ L, old.hd d ≠ .none L) ∧ ∀ T L, old.hd d ≠ .show T L)
    (hon : old.hollow (dead w) = false)
    {x U z : Share A K B} {P : List SStepG} (hK : STKgQ w N Q x U P z) :
    (NFz w z old new ∧ NPayH w z old new ∧ NHdH w z old new) →
      ∀ {U'}, SetAtG old new U P U' → LeF LeHf w x U → WalkDSN w N x P →
        NFz w x U U' ∧ NPayH w x U U' ∧ NHdH w x U U' := by
  induction hK with
  | pin _ ih =>
    intro hB U' hS hF hD
    obtain ⟨h1, h2, h3⟩ := ih hB hS (leF_transfer (fun _ _ => ⟨Share.hdR_pin.symm, rfl⟩) hF)
      (hD.sub fun _ => .pin)
    exact ⟨h1.pin, h2.pin, h3.pin⟩
  | lend _ ih =>
    intro hB U' hS hF hD
    obtain ⟨h1, h2, h3⟩ := ih hB hS (leF_show_left.1 hF) (hD.sub fun _ => .lend)
    exact ⟨h1.lend, h2.lend, NHdH.lendG (fun d => hS.hd_open hl hp hhol ho d) h3⟩
  | nil =>
    intro hB U' hS hF hD
    cases hS
    exact hB
  | tup hi hu _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | tup hu' hS' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨r, p, hd⟩ := ih hB hS' (leF_tuple_get hi hu hF) (hD.sub fun _ => .tup hi)
      exact ⟨r.tuple hi hu, p.tuple hi hu, NHdH.tuple hi hu (NFullH.of p hd r)⟩
  | con hj hu _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | con hu' hS' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨r, p, hd⟩ := ih hB hS' (leF_con_get hj hu hF) (hD.sub fun _ => .con hj)
      exact ⟨r.con hj hu, p.con hj hu, NHdH.con hj hu (NFullH.of p hd r)⟩
  | box hk hK' ih =>
    intro hB U' hS hF hD
    cases hS with
    | box _ _ hS' =>
      obtain ⟨r, p, hd⟩ := ih hB hS' (leF_ptr_get (hK'.bound_hollow hon hS') hF) (hD.sub fun _ => .box)
      exact ⟨r.ptr (hS'.pinOf hp) (hS'.hollow hp hhol) (hS'.layout hl), p.ptr,
        NHdH.ptr (hS'.pinOf hp) (hS'.silent hp hhol hsil) (hS'.layout hl) (NFullH.of p hd r)⟩
  | ref hk hK' ih =>
    intro hB U' hS hF hD
    cases hS with
    | ref _ _ hS' =>
      obtain ⟨r, p, hd⟩ := ih hB hS' (leF_ptr_get (hK'.bound_hollow hon hS') hF) (hD.sub fun _ => .ref)
      exact ⟨r.ptr (hS'.pinOf hp) (hS'.hollow hp hhol) (hS'.layout hl), p.ptr,
        NHdH.ptr (hS'.pinOf hp) (hS'.silent hp hhol hsil) (hS'.layout hl) (NFullH.of p hd r)⟩
  | cont he hK' ih =>
    intro hB U' hS hF hD
    obtain ⟨h1, h2, h3⟩ := ih hB hS
      (leF_transfer (fun _ hv => ⟨(Share.hdR_dead (dead_mono hv (hN _ he))).symm, rfl⟩) hF)
      (hD.sub fun _ => .cont he)
    exact ⟨h1.cont (hN _ he), h2.cont (hD _ _ _ _ .here he), h3.cont (hN _ he)⟩
  | loan hm _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | loan hS' =>
      obtain ⟨r, p, hd⟩ := ih hB hS'
        (leF_transfer (fun _ hv => ⟨rfl, (Share.hdR_dead (dead_mono hv hm)).symm⟩) hF) (hD.sub fun _ => .loan)
      exact ⟨r.loan (hS'.layout hl), p.loan, hd.loan (hS'.layout hl)⟩
  | shr _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | shr hS' =>
      obtain ⟨r, p, hd⟩ := ih hB hS' (leF_transfer (fun _ _ => ⟨rfl, Share.hdR_show.symm⟩) hF)
        (hD.sub fun _ => .shr)
      exact ⟨r.shr, p.shr, hd.shr (hS'.layout hl) (hS'.hollow hp hhol)⟩
  | key ha' ha _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | key hS' =>
      obtain ⟨-, hFC, -, -, hlink, -, hPi⟩ := leF_owner_link ha (by simp [Share.hollow]) ha' hF
      obtain ⟨r, p, hd⟩ := ih hB hS' hFC (hD.sub fun _ => .key)
      have f := NFullH.of p hd r
      exact ⟨r.editG hlink f, p.editG hPi (hS'.layout hl) f, NHdH.editG hlink f⟩
  | own ha' ha hκ _ _ ih =>
    intro hB U' hS hF hD
    cases hS with
    | own hS' =>
      obtain ⟨-, hFC, -, -, hlink, -, hPi⟩ := leF_owner_link ha hκ ha' hF
      obtain ⟨r, p, hd⟩ := ih hB hS' hFC (hD.sub fun _ => .own)
      have f := NFullH.of p hd r
      exact ⟨r.editG hlink f, p.editG hPi (hS'.layout hl) f, NHdH.editG hlink f⟩

end Gen

end Order

section Decl

variable [Adts] {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

/-- `narrowHgS_show` under `WalkDSN`. -/
theorem narrowHgS_showN (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hlen : τs.length = T_d.typeVars.length)
    {w : W} {T₀ T₀' x : Share CAtom BCK Shape} {a : CAtom} {ss : List SStepG} {b : Shape}
    {k : Nat} {xs : List (Share CAtom BCK Shape)} {N : CAtom → Prop}
    (hS : SetAtG (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (shareIn ι (ctorTy T_d T αs τs k)) T₀ ss T₀')
    (hK : STKg w N x T₀ ss (.con b k xs)) (hN : ∀ e, N e → dead w e) (hDS : WalkDSN w N x ss)
    (h : w ⊩ x ≤ₕ .life .show a T₀) : w ⊩ x ≤ₕ .life .show a T₀' := by
  obtain ⟨hF, hP, hdd⟩ := leHf_show_iff.1 h
  obtain ⟨r, p, hh⟩ := narrowHgS_genN hN layout_ctor_adt adt_pinOf adt_silent adt_hollow adt_hd_closed
    (by rw [shareIn_adt']; rfl) hK ⟨nfz_adt hD hd hlen, npayH_adt hD hd hlen, nhdH_adt hD hd hlen⟩ hS hF hDS
  exact leHf_show_iff.2 ⟨r w le_rfl hF, p.pays le_rfl hP, fun v hv ha => NFullH.of p hh r v hv (hdd v hv ha)⟩

end Decl

section Variants

variable [Adts] {T : String} {τs : List Ty} {V : List (Option (List Ty))}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

/-- `narrowHgS_show` under `WalkDSN`, for a set of variants. -/
theorem narrowHgS_showN_variants {w : W} {T₀ T₀' x : Share CAtom BCK Shape} {a : CAtom} {ss : List SStepG}
    {b : Shape} {k : Nat} {xs : List (Share CAtom BCK Shape)} {N : CAtom → Prop}
    (hS : SetAtG (shareIn ι (.variants T τs V)) (shareIn ι (variantsCtorTy T τs V k)) T₀ ss T₀')
    (hK : STKg w N x T₀ ss (.con b k xs)) (hN : ∀ e, N e → dead w e) (hDS : WalkDSN w N x ss)
    (h : w ⊩ x ≤ₕ .life .show a T₀) : w ⊩ x ≤ₕ .life .show a T₀' := by
  obtain ⟨hF, hP, hdd⟩ := leHf_show_iff.1 h
  obtain ⟨r, p, hh⟩ := narrowHgS_genN hN variants_layout variants_pinOf variants_silent variants_hollow
    variants_hd_closed (by rw [shareIn_variants]; rfl) hK
    ⟨nfz_variants, npayH_variants, nhdH_variants⟩ hS hF hDS
  exact leHf_show_iff.2 ⟨r w le_rfl hF, p.pays le_rfl hP, fun v hv ha => NFullH.of p hh r v hv (hdd v hv ha)⟩

end Variants

end BorrowCheck.BL
