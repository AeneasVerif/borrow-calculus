module

public import BorrowCheck.BL.Typing.RuleMatchI
public import BorrowCheck.BL.Typing.RuleMatchShrI
public import BorrowCheck.BL.Typing.RuleMatchOwnRefI
public import BorrowCheck.BL.Typing.RuleMatchOwnMidI
public import BorrowCheck.BL.Typing.RuleMatchRefI
public import BorrowCheck.BL.Typing.RuleMatchRefCoreI
public import BorrowCheck.BL.Typing.RuleMatchSplitI
public import BorrowCheck.BL.Sem.MatchOwnMidRLoc
public import BorrowCheck.BL.Sem.MatchRefWalkVLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `Eval-Match-Variants` across all cases: empty variant set (void), no shared prefix (`Env.NoShrAt`),
    through a shared reference (`MatchShrOk`), through the owner's own shared loan (`MatchOwnOk⁺`), and
    through a shared reference inside a shared loan (`MatchRefOk⁺`). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.ResCore
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

section InnerVariants

theorem variants_notRead {ι : Interp CAtom} {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
    ∀ π a L, π ≠ .none → π ≠ .show → shareIn ι (.variants T τs V) ≠ .life π a (.none L) := by
  intro _ _ _ _ _ h
  rw [shareIn_variants] at h
  cases h

theorem readAtom_variants {ι : Interp CAtom} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {a : CAtom} :
    ¬ (shareIn ι (.variants T τs V)).ReadAtom [] a := by
  intro h
  rw [shareIn_variants] at h
  exact readAtom_variant_nil h

theorem loanAtom_variants {ι : Interp CAtom} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {a : CAtom} :
    ¬ (shareIn ι (.variants T τs V)).LoanAtom [] a := by
  intro h
  rw [shareIn_variants] at h
  exact loanAtom_variant_nil h

/-- The inner projection to a non-empty set of variants is a narrowing path of the share. -/
theorem innerPath_narrowPathL_variants {D : DeclCtx} {ι : Interp CAtom} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (hne : ∃ n υs, Variants.lookup V n = some υs)
    {τ : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep} {Γ₀ : LftCtx}
    (h : InnerPath Γ₀ τ P Pi (.variants T τs V) ns) (hF : τ.Formed D) :
    (shareIn ι τ).NarrowPathL ns := by
  generalize e : Ty.variants T τs V = τa at h
  induction h with
  | base =>
    subst e
    rw [shareIn_variants]
    refine .here ?_ (shareVariants_tags_nodup 0 V)
    obtain ⟨n, υs, hlu⟩ := hne
    intro hemp
    have hm : (n, υs.map (shareIn ι)) ∈ shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V :=
      mem_shareVariants_iff.mpr ⟨υs, hlu, rfl⟩
    rw [hemp] at hm
    cases hm
  | @field τs' i _ _ _ _ hi _ ih =>
    rw [shareIn_tuple]
    have hi' : i < (τs'.map (shareIn ι)).length := by simpa using hi
    refine .field hi' ?_
    rw [List.getElem_map]
    exact ih ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) e
  | @cons Tn n τs' υs f _ _ _ _ hf _ ih =>
    rw [shareIn_cons]
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    refine .cfield hf' ?_
    rw [List.getElem_map]
    exact ih (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) e
  | @box τ' _ _ _ _ _ ih =>
    rw [shareIn_box]
    exact .box rfl (pinOf_shareIn ι τ') (ih ((Ty.Formed.box_iff _).1 hF) e)
  | shr _ ih =>
    rw [shareIn_shrBorrow]
    exact .shr rfl (ih ((Ty.Formed.shrBorrow_iff ..).1 hF) e)
  | «mut» _ ih =>
    rw [shareIn_mutBorrow]
    exact .edit rfl (ih ((Ty.Formed.mutBorrow_iff ..).1 hF).2 e)
  | mutLoan _ _ ih =>
    rw [shareIn_mutLoan]
    exact .ended (ih ((Ty.Formed.mutLoan_iff ..).1 hF) e)
  | shrLoan _ ih =>
    rw [shareIn_shrLoan]
    exact .shown (ih ((Ty.Formed.shrLoan_iff ..).1 hF) e)
  | resLoan _ _ ih =>
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)]
    exact .owner (ih ((Ty.Formed.resLoan_iff ..).1 hF).2.1 e)

/-- The references and reserved owners an inner path to a variant set crosses are at live lifetimes. -/
theorem innerPath_readAtom_variants {D : DeclCtx} {Γ₀ : LftCtx} {ι : Interp CAtom} {τ : Ty} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    (hin : InnerPath Γ₀ τ P Pi (.variants T τs V) ns)
    (hv : τ.allLifetimes (LftValidV Γ₀)) (hF : τ.Formed D) {a : CAtom} :
    (shareIn ι τ).ReadAtom ns a → ∃ β, LftLive Γ₀ β ∧ ι.lft (some β) = a := by
  revert hv hF
  generalize e : Ty.variants T τs V = τa at hin
  induction hin with
  | base => intro _ _; subst e; exact fun h => (readAtom_variants h).elim
  | @field τs' i _ _ _ _ hi _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_tuple] at h
    cases h with
    | field _ h =>
      rw [List.getElem_map] at h
      exact ih e (hv _ (List.getElem_mem hi)) ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) h
  | @cons Tn n τs' υs f _ _ _ _ hf _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_cons] at h
    cases h with
    | cfield _ h =>
      rw [List.getElem_map] at h
      exact ih e (hv _ (List.getElem_mem hf)) (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) h
  | box hin ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_box] at h
    have ha := innerPath_notRead (ι := ι) hin (e ▸ variants_notRead)
    generalize hs : shareIn ι _ = σ at h
    cases h with
    | here => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | shr _ => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | box h => subst hs; exact ih e hv ((Ty.Formed.box_iff _).1 hF) h
    | editHere => exact absurd hs (ha _ _ _ (by simp) (by simp))
    | edit _ => exact absurd hs (ha _ _ _ (by simp) (by simp))
  | @shr β _ _ _ _ _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_shrBorrow] at h
    cases h with
    | here => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
    | shr h => exact ih e hv.2 ((Ty.Formed.shrBorrow_iff ..).1 hF) h
    | box h => cases h
  | @«mut» β _ _ _ _ _ _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_mutBorrow] at h
    cases h with
    | editHere => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
    | edit h => exact ih e hv.2.2 ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
    | box h =>
      cases h with
      | ownerHere => exact ⟨β, LftValidV_free.1 hv.1, rfl⟩
      | owner h => exact ih e hv.2.2 ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
  | mutLoan _ _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_mutLoan] at h
    cases h with
    | ended h => exact ih e hv.2 ((Ty.Formed.mutLoan_iff ..).1 hF) h
  | shrLoan _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_shrLoan] at h
    cases h with
    | shown h => exact ih e hv.2 ((Ty.Formed.shrLoan_iff ..).1 hF) h
  | @resLoan α _ _ _ _ _ _ _ _ hα _ ih =>
    intro hv hF h
    simp only [Ty.allLifetimes] at hv
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at h
    cases h with
    | ownerHere =>
      cases α with
      | none => exact hα.elim
      | some α => exact ⟨α, hα, rfl⟩
    | owner h => exact ih e hv.2.2.1 ((Ty.Formed.resLoan_iff ..).1 hF).2.1 h

/-- The lenders an inner path to a variant set crosses are at ended lifetimes. -/
theorem innerPath_loanAtom_variants {D : DeclCtx} {Γ₀ : LftCtx} {ι : Interp CAtom} {τ : Ty} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    (hin : InnerPath Γ₀ τ P Pi (.variants T τs V) ns) (hF : τ.Formed D) {a : CAtom} :
    (shareIn ι τ).LoanAtom ns a → ∃ α, LftDead Γ₀ α ∧ ι.lft α = a := by
  revert hF
  generalize e : Ty.variants T τs V = τa at hin
  induction hin with
  | base => intro _; subst e; exact fun h => (loanAtom_variants h).elim
  | @field τs' i _ _ _ _ hi _ ih =>
    intro hF h
    rw [shareIn_tuple] at h
    cases h with
    | field _ h =>
      rw [List.getElem_map] at h
      exact ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) h
  | @cons Tn n τs' υs f _ _ _ _ hf _ ih =>
    intro hF h
    rw [shareIn_cons] at h
    cases h with
    | cfield _ h =>
      rw [List.getElem_map] at h
      exact ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) h
  | box hin ih =>
    intro hF h
    rw [shareIn_box] at h
    generalize hs : shareIn ι _ = σ at h
    cases h with
    | shr _ => exact absurd hs (innerPath_notRead hin (e ▸ variants_notRead) _ _ _ (by simp) (by simp))
    | box h => subst hs; exact ih e ((Ty.Formed.box_iff _).1 hF) h
    | edit _ => exact absurd hs (innerPath_notRead hin (e ▸ variants_notRead) _ _ _ (by simp) (by simp))
  | shr _ ih =>
    intro hF h
    rw [shareIn_shrBorrow] at h
    cases h with
    | shr h => exact ih e ((Ty.Formed.shrBorrow_iff ..).1 hF) h
    | box h => cases h
  | «mut» _ ih =>
    intro hF h
    rw [shareIn_mutBorrow] at h
    cases h with
    | edit h => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
    | box h => cases h with | owner h => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 h
  | @mutLoan α _ _ _ _ _ hd _ ih =>
    intro hF h
    rw [shareIn_mutLoan] at h
    cases h with
    | here => exact ⟨α, hd, by simp⟩
    | ended h => exact ih e ((Ty.Formed.mutLoan_iff ..).1 hF) h
  | shrLoan _ ih =>
    intro hF h
    rw [shareIn_shrLoan] at h
    cases h with
    | shown h => exact ih e ((Ty.Formed.shrLoan_iff ..).1 hF) h
  | resLoan _ _ ih =>
    intro hF h
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at h
    cases h with
    | owner h => exact ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 h

/-- The tag selected by `NarrowAt` along an inner path to a variant set is present in `V`. -/
theorem narrowAt_variants_lookup {D : DeclCtx} {ι : Interp CAtom} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {k : Nat} {τ : Ty} {P : List Proj} {Pi : PathElems}
    {ns : List NStep} {Γ₀ : LftCtx} (h : InnerPath Γ₀ τ P Pi (.variants T τs V) ns) (hF : τ.Formed D) :
    ∀ {U' : Share CAtom BCK BC.Shape}, (shareIn ι τ).NarrowAt ns k U' → ∃ υs, Variants.lookup V k = some υs := by
  revert hF
  generalize e : Ty.variants T τs V = τa at h
  induction h with
  | base =>
    subst e
    intro _ _ hN
    rw [shareIn_variants] at hN
    generalize eA : shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V = alts at hN
    cases hN with
    | here hm =>
      rw [← eA] at hm
      obtain ⟨υs, hlu, -⟩ := mem_shareVariants_iff.mp hm
      exact ⟨υs, hlu⟩
  | field hi _ ih =>
    intro hF _ hN
    rw [shareIn_tuple] at hN
    cases hN with
    | field _ hN' => rw [List.getElem_map] at hN'; exact ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) hN'
  | cons hf _ ih =>
    intro hF _ hN
    rw [shareIn_cons] at hN
    cases hN with
    | cfield _ hN' => rw [List.getElem_map] at hN'; exact ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hN'
  | box hin ih =>
    intro hF _ hN
    rw [shareIn_box] at hN
    obtain ⟨_, hN', rfl⟩ := narrowAt_ptr_inv (innerPath_notRead hin (e ▸ variants_notRead)) hN
    exact ih e ((Ty.Formed.box_iff _).1 hF) hN'
  | shr _ ih =>
    intro hF _ hN
    rw [shareIn_shrBorrow] at hN
    cases hN with
    | box hN' => cases hN'
    | shr hN' => exact ih e ((Ty.Formed.shrBorrow_iff ..).1 hF) hN'
  | «mut» _ ih =>
    intro hF _ hN
    rw [shareIn_mutBorrow] at hN
    cases hN with
    | box hN' => cases hN' with | owner hN' => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN'
    | edit hN' => exact ih e ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN'
  | mutLoan _ _ ih =>
    intro hF _ hN
    rw [shareIn_mutLoan] at hN
    cases hN with
    | ended hN' => exact ih e ((Ty.Formed.mutLoan_iff ..).1 hF) hN'
  | shrLoan _ ih =>
    intro hF _ hN
    rw [shareIn_shrLoan] at hN
    cases hN with
    | shown hN' => exact ih e ((Ty.Formed.shrLoan_iff ..).1 hF) hN'
  | resLoan _ _ ih =>
    intro hF _ hN
    rw [shareIn_resLoan (Inv.enterResLoan_shape_of_formed hF)] at hN
    cases hN with
    | owner hN' => exact ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hN'

/-- The reference narrowed along an inner path to a variant set equals the share of BC's written type. -/
theorem narrowAt_write_variants {D : DeclCtx} {ι : Interp CAtom} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {k : Nat} {υs : List Ty} (hlu : Variants.lookup V k = some υs)
    {τ : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep} {Γ₀ : LftCtx}
    (h : InnerPath Γ₀ τ P Pi (.variants T τs V) ns) (hF : τ.Formed D) :
    ∀ {U' : Share CAtom BCK BC.Shape} {τ' : Ty}, (shareIn ι τ).NarrowAt ns k U' →
      Ty.Write τ Pi (.cons T k τs υs) τ' → U' = shareIn ι τ' := by
  revert hF
  generalize e : Ty.variants T τs V = τa at h
  induction h with
  | base =>
    subst e
    intro _ _ _ hN hW
    rw [write_nil_inv hW]
    rw [shareIn_variants] at hN
    generalize eA : shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V = alts at hN
    cases hN with
    | here hm =>
      rw [← eA] at hm
      obtain ⟨υs', hlu', rfl⟩ := mem_shareVariants_iff.mp hm
      rw [hlu] at hlu'
      cases hlu'
      rw [shareIn_cons]
      rfl
  | @field τs₀ i _ _ _ _ hi _ ih =>
    intro hF _ _ hN hW
    rw [shareIn_tuple] at hN
    obtain ⟨_, _, rfl, hw'⟩ := write_tuple_inv hW rfl rfl
    cases hN with
    | field _ hN' =>
      rw [List.getElem_map] at hN'
      rw [ih e ((Ty.Formed.tuple_iff _).1 hF _ (List.getElem_mem hi)) hN' hw', shareIn_tuple, List.map_set]
  | @cons Tn n τs₀ υs₀ f _ _ _ _ hf _ ih =>
    intro hF _ _ hN hW
    rw [shareIn_cons] at hN
    obtain ⟨_, _, rfl, hw'⟩ := write_cons_inv' hW rfl rfl
    cases hN with
    | cfield _ hN' =>
      rw [List.getElem_map] at hN'
      rw [ih e (((Ty.Formed.cons_iff ..).1 hF).2 _ (List.getElem_mem hf)) hN' hw', shareIn_cons, List.map_set]
  | box hin ih =>
    intro hF _ _ hN hW
    rw [shareIn_box] at hN
    obtain ⟨_, rfl, hw'⟩ := write_box_inv' hW
    obtain ⟨_, hN', rfl⟩ := narrowAt_ptr_inv (innerPath_notRead hin (e ▸ variants_notRead)) hN
    subst e
    rw [ih rfl ((Ty.Formed.box_iff _).1 hF) hN' hw', shareIn_box,
      shapeOf_eq (ι := ι) (innerPath_write_shape hin hw' (by simp [Ty.shape]))]
  | shr hin ih =>
    intro hF _ _ hN hW
    rw [shareIn_shrBorrow] at hN
    obtain ⟨_, rfl, hw'⟩ := write_shrBorrow_inv hW
    cases hN with
    | box hN' => cases hN'
    | shr hN' =>
      subst e
      have hsh := innerPath_write_shape hin hw' (by simp [Ty.shape])
      rw [ih rfl ((Ty.Formed.shrBorrow_iff ..).1 hF) hN' hw', shareIn_shrBorrow,
        shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  | «mut» hin ih =>
    intro hF _ _ hN hW
    rw [shareIn_mutBorrow] at hN
    obtain ⟨_, rfl, hw'⟩ := write_mutBorrow_inv'' hW
    subst e
    have hsh := innerPath_write_shape hin hw' (by simp [Ty.shape])
    cases hN with
    | box hN' =>
      cases hN' with
      | owner hN' =>
        rw [ih rfl ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN' hw', shareIn_mutBorrow,
          shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
    | edit hN' =>
      rw [ih rfl ((Ty.Formed.mutBorrow_iff ..).1 hF).2 hN' hw', shareIn_mutBorrow,
        shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  | mutLoan _ _ ih =>
    intro hF _ _ hN hW
    rw [shareIn_mutLoan] at hN
    obtain ⟨_, rfl, hw'⟩ := write_mutLoan_inv' hW
    cases hN with
    | ended hN' => rw [ih e ((Ty.Formed.mutLoan_iff ..).1 hF) hN' hw', shareIn_mutLoan]
  | shrLoan _ ih =>
    intro hF _ _ hN hW
    rw [shareIn_shrLoan] at hN
    obtain ⟨_, rfl, hw'⟩ := write_shrLoan_inv hW
    cases hN with
    | shown hN' => rw [ih e ((Ty.Formed.shrLoan_iff ..).1 hF) hN' hw', shareIn_shrLoan]
  | resLoan _ hin ih =>
    intro hF _ _ hN hW
    have hs := Inv.enterResLoan_shape_of_formed hF
    rw [shareIn_resLoan hs] at hN
    obtain ⟨_, rfl, hw'⟩ := write_resLoan_inv hW
    have hs' : _ = _ := (innerPath_write_shape hin hw' (by subst e; simp [Ty.shape])).trans hs
    cases hN with
    | owner hN' => rw [ih e ((Ty.Formed.resLoan_iff ..).1 hF).2.1 hN' hw', shareIn_resLoan hs']

end InnerVariants

section Rules

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] [IslandsIdx GF CI interpI]
  [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]
  {hD : D.WellFormed}

/-- A variant share seen: the head of its constructor observed in the state. -/
theorem seen_look_variant {b : BC.Shape} {alts : List (Nat × List (Share CAtom BCK BC.Shape))} (S : PL.State) :
    LookS (GF := GF) D S (fun ℓ => ∃ T n τs vs, PL.Logic.StateReadC S ℓ.path ℓ.kind.tags (.adt T n τs vs))
      (.variant b alts) := by
  intro Bk ℓ
  iintro ⟨HS, H⟩
  imod (seen_tag (GF := GF) (Loc := PLoc) (Bk := Bk) (b := b) (alts := alts) (ℓ := ℓ)) $$ H with
    ⟨%n', %τs', _, Hc, Hback⟩
  ihave ⟨%hc, HS, Hc⟩ := obs_and (K := BCK) (B := BC.Shape) (obs_cnode (K := BCK) (B := BC.Shape) (ℓ := ℓ) (S := S)
    (b := b) (n := n') (m := τs'.length)) $$ [HS Hc]
  · iframe HS Hc
  obtain ⟨_, vs, -, ⟨T, τs, rfl, -⟩, hr⟩ := hc
  ihave H := Hback $$ Hc
  imodintro
  iexists ⟨(), T, n', τs, vs, hr⟩
  iframe HS H

/-- An empty variant share is never seen. -/
theorem seen_look_variant_void {b : BC.Shape} (S : PL.State) :
    LookS (GF := GF) D S (fun _ => False) (.variant b []) := fun _ _ =>
  sep_elim_right.trans ((seen_void (GF := GF)).trans (IslandsG.upd_mono false_elim))

/-- Case 0: `Eval-Match-Variants` at an empty set of variants: the place is never seen, PL's branch is never taken. -/
theorem stmtI_matchVariantsVoid (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.variants T τs V) π)
    (hemp : ∀ n, Variants.lookup V n = none) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁
  intro E σ' ι F J hA _ hok
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun _ => iprop(False)) (fun S => ?_) (fun _ _ _ => false_elim)
  unfold plFrame
  iintro HS ⟨_, ⟨_, %hn, _⟩, HCl⟩
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_variants_empty hemp]
      exact seen_look_variant_void (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  exact (hr.elim fun _ h => h.2.elim)

/-- Case 1: `Eval-Match-Variants` on a path with no shared reference or shared loan (`Env.NoShrAt`). -/
theorem stmtI_matchVariantsOwn (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.variants T τs V) π)
    (hcov : ∀ n υs, Variants.lookup V n = some υs → n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hns : Env.NoShrAt Ω π)
    (hwf : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁
  intro E σ' ι F J hA hAdm hok
  simp only [Statement.subst]
  have hpm := O.mutOfImmut hp hns
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ (hc : c ∈ branches) (υs : List Ty),
      ⌜Variants.lookup V c = some υs⌝ ∧ ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J)))
      (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, %υs, %hlu, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc υs hlu E σ' ι F J hA hAdm
      ⟨Inv.envAll_write hok.1 (Inv.matchVariants_valid (Inv.envAll_placeProj hok.1 (O.toBC hp)) hlu) (hw c hc υs hlu),
       Inv.matchVariants_formed hok.2.1 (O.toBC hp) hlu (hw c hc υs hlu), hwf c hc υs hlu⟩).trans
      (wpB_monoI (postI_mono (hsub c hc υs hlu)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_focusI_with O hpm hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  have hA1 : iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ), ⌜LeadsTo D E p ℓ' X⌝ ∧ (Timed.liftI X ∗
      RawI.ownO g (shareIn ι (.variants T τs V)) ℓ' ∗
      ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.variants T τs V) ∧
        τn.shape = (Ty.variants T τs V).shape⌝ →
        Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓ' -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J) ⊢
      ∃ (g : Option ℚ) (z : {z : PLoc × IProp GF // LeadsTo D E p z.1 z.2}), upd (interp := interpI) iprop(
        ∃ nm : {nm : Nat × Nat × List Ty // Variants.lookup V nm.1 = some nm.2.2},
        Timed.liftI z.1.2 ∗ (Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) ∗
          ((Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) -∗
            RawI.ownO g (shareIn ι (.cons T nm.1.1 τs nm.1.2.2)) z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.variants T τs V) ∧
            τn.shape = (Ty.variants T τs V).shape⌝ →
            Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)))) := by
    iintro ⟨⟨%ℓ', %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists g, ⟨(ℓ', X), hX⟩
    ihave HN := RawI.own_variants_narrowO (GF := GF) (Loc := PLoc) (ι := ι) (ℓ := ℓ') (V := V) (g := g) $$ HO
    imod HN with ⟨%n, %m, %υs, %hlu, Hn, Hback⟩
    imodintro
    iexists ⟨(n, m, υs), hlu⟩
    iframe
  ihave HCl := clG_mono hA1 $$ HCl
  icases clG_exists hE $$ HCl with ⟨%g, HCl⟩
  icases clG_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clG_run $$ HCl with HCl
  icases clG_exists hE $$ HCl with ⟨%nm, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨Hn, HCl⟩
  icases +keep (z.2 S _ _ (cnode_read (D := D))) $$ HS Hc HX Hn with %hpl
  have hc : nm.1.1 ∈ branches := hcov _ _ nm.2
  ihave HCl := clG_embed.2 $$ [Hn HCl]
  · isplitl [Hn]; iexact Hn; iexact HCl
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  have hfin : iprop(Timed.liftI z.1.2 ∗ (Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) ∗
      ((Timed.liftI (Mem.cnode z.1.1 (Shape.adt T (τs.map ι.shapeOf)) nm.1.1 nm.1.2.1) -∗
        RawI.ownO g (shareIn ι (.cons T nm.1.1 τs nm.1.2.2)) z.1.1) ∗
      ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.variants T τs V) ∧
        τn.shape = (Ty.variants T τs V).shape⌝ →
        Timed.liftI z.1.2 -∗ RawI.ownO g (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)))) ⊢
      upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs nm.1.1 hc) ∗ J) := by
    iintro ⟨HX, Hn, Hback, HW, HJ⟩
    ihave HO := Hback $$ Hn
    ihave HE := HW $$ %_ %(Ωs nm.1.1 hc) %⟨hw _ hc _ nm.2, by simp [Interp.layoutOf, Interp.shapeOf, Ty.shape], by simp [Ty.shape]⟩ HX HO
    imod HE
    imodintro
    iframe
  ihave HCl := clG_mono hfin $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists nm.1.1
  isplitr
  · ipureintro
    obtain ⟨v, hpv, T', τs', vs', rfl⟩ := hpl
    exact ⟨⟨T', τs', vs', _, hpv⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc, nm.1.2.2
  isplit
  · ipureintro; exact nm.2
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs nm.1.1 hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc _ nm.2)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc _ nm.2))) $$ HLf

/-- Case 2: `Eval-Match-Variants` through one shared reference (`MatchShrOk`). -/
theorem stmtI_matchVariantsShr (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.variants T τs V) π)
    (hcov : ∀ n υs, Variants.lookup V n = some υs → n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hms : MatchShrOk O.ok D Γ Ω p π (.variants T τs V))
    (hwf : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hemp : ∀ n, Variants.lookup V n = none
  · exact stmtI_matchVariantsVoid O hE h₁ hp hemp
  have hne : ∃ n υs, Variants.lookup V n = some υs := by
    by_contra h
    exact hemp fun n => by
      cases hlu : Variants.lookup V n with
      | none => rfl
      | some υs => exact (h ⟨n, υs, hlu⟩).elim
  subst h₁
  obtain ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hpP, hπ, hp₁, hin⟩ := hms
  intro E σ' ι F J hA hAdm hok
  have hvr : (Ty.shrBorrow (some (LftVar.free α)) τ_r).allLifetimes (LftValidV Γ) :=
    Inv.envAll_placeProj hok.1 (O.toBC hp₁)
  simp only [Ty.allLifetimes] at hvr
  have hα : LftLive Γ α := LftValidV_free.1 hvr.1
  have hFr : τ_r.Formed D := (Ty.Formed.shrBorrow_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp₁))
  have hnp : (shareIn ι τ_r).NarrowPathL ns := innerPath_narrowPathL_variants hne hin hFr
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ (hc : c ∈ branches) (υs : List Ty),
      ⌜Variants.lookup V c = some υs⌝ ∧ ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J)))
      (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, %υs, %hlu, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc υs hlu E σ' ι F J hA hAdm
      ⟨Inv.envAll_write hok.1 (Inv.matchVariants_valid (Inv.envAll_placeProj hok.1 (O.toBC hp)) hlu) (hw c hc υs hlu),
       Inv.matchVariants_formed hok.2.1 (O.toBC hp) hlu (hw c hc υs hlu), hwf c hc υs hlu⟩).trans
      (wpB_monoI (postI_mono (hsub c hc υs hlu)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_variants]; exact seen_look_variant (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
  obtain ⟨ℓ', hR', T', n, τs', vs', hrd⟩ := hr
  have hpl := hR' _ hrd hEnv
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  ihave HCl := clG_mono (sep_mono_left (lives_liveDead.trans (readLiveN_of (GF := GF) (Loc := PLoc) (P := liveIn ι Γ)
    (U := shareIn ι τ_r) (p := ns)
    (fun _ h => (innerPath_readAtom_variants hin hvr.2 hFr h).imp fun _ ⟨hβ, e⟩ => ⟨hβ, congrArg catom e⟩)
    (fun _ h => (innerPath_loanAtom_variants hin hFr h).imp fun _ ⟨hα, e⟩ => ⟨hα, congrArg catom e⟩)))) $$ HCl
  ihave HCl := clG_alive hα $$ HCl
  have eB : ∀ τ₀ : Ty, shareIn ι (.shrBorrow (some (LftVar.free α)) τ₀) = .ptr (.shrBorrow (ι.shapeOf τ₀))
      (.life (.read (shareIn ι τ₀)) (ι.lft (some α)) (.none (ι.layoutOf τ₀))) := fun τ₀ => by
    rw [shareIn_shrBorrow]; rfl
  have hA1 : iprop(Timed.alive (ι.lft (some α)).atom ∗ readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ), ⌜LeadsTo D E ⟨p.var, P₁⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrBorrow (some (LftVar.free α)) τ_r)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧ ι.layoutOf τn = ι.layoutOf (.shrBorrow (some (LftVar.free α)) τ_r) ∧
          τn.shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, P₁⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ ℓ₁ : PLoc, Timed.liftI z.1.2.1 ∗ Timed.liftI (Mem.ptr z.1.1 (.shrBorrow (ι.shapeOf τ_r)) ℓ₁ (ι.layoutOf τ_r)) ∗
          (Timed.alive (ι.lft (some α)).atom ∗ readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗
            shrI (shareIn ι τ_r) (ι.lft (some α)).atom ℓ₁) ∗
          (∀ U' : Share CAtom BCK BC.Shape, Timed.liftI (Mem.ptr z.1.1 (.shrBorrow (ι.shapeOf τ_r)) ℓ₁ (ι.layoutOf τ_r)) -∗
            shrI U' (ι.lft (some α)).atom ℓ₁ -∗ RawI.ownO z.1.2.2 (.ptr (.shrBorrow (ι.shapeOf τ_r))
              (.life (.read U') (ι.lft (some α)) (.none (ι.layoutOf τ_r)))) z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrBorrow (some (LftVar.free α)) τ_r) ∧
            τn.shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨#Ha, #Hf, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    rw [eB]
    imod (own_refCell (GF := GF) (U := shareIn ι τ_r) (a := ι.lft (some α)) (L := ι.layoutOf τ_r)
      (b := .shrBorrow (ι.shapeOf τ_r)) (ℓ := ℓc) (g := g)) $$ [HO] with ⟨%ℓ₁, Hp, #Hs, HB⟩
    · isplitl []; iexact Ha; iexact HO
    imodintro
    iexists ℓ₁
    iframe HX Hp HB HW HJ
    isplitl []; iexact Ha; isplitl []; iexact Hf; iexact Hs
  ihave HCl := clG_mono hA1 $$ HCl
  icases clG_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clG_run $$ HCl with HCl
  icases clG_exists hE $$ HCl with ⟨%ℓ₁, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  icases clG_embed.1 $$ HCl with ⟨Hp, HCl⟩
  icases +keep (ptr_deref (D := D) (S := S)) $$ HS Hp with %_hptr
  icases +keep (hX S _ (fun v => ∃ τ, v = .ptr ℓ₁.path τ) (by
      iintro HS' Hp'
      icases ptr_deref (D := D) (S := S) $$ HS' Hp' with %h
      ipureintro
      obtain ⟨τ, _, h1, -, -⟩ := h
      exact ⟨_, h1, τ, rfl⟩)) $$ HS Hc HX Hp with %hpre
  have hpre' : ∀ v₁ π₁', PL.Place D S ⟨p.var, P₁⟩ v₁ π₁' → ∃ τ, v₁ = .ptr ℓ₁.path τ := by
    intro v₁ π₁' h
    obtain ⟨v₀, h₀, τ, rfl⟩ := hpre
    obtain ⟨rfl, -⟩ := PL.Place.deterministic h₀ h
    exact ⟨τ, rfl⟩
  ihave HCl := (clG_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  ihave HCl := clG_open.mp $$ HCl
  have hA2 : ∀ J' : tProp GF CI, iprop(RdI ∗ (Timed.liftI (stateInterp D S) ∗ ((Timed.alive (ι.lft (some α)).atom ∗
      readLiveN (GF := GF) (Loc := PLoc) (shareIn ι τ_r) ns ∗ shrI (shareIn ι τ_r) (ι.lft (some α)).atom ℓ₁) ∗ J'))) ⊢
      upd (interp := interpI) iprop(∃ y : {y : Nat × Share CAtom BCK BC.Shape × PLoc × PL.Value //
        (shareIn ι τ_r).NarrowAt ns y.1 y.2.1 ∧
        RawI.Reach (GF := GF) (Loc := PLoc) (Val := PL.Value) (B := BC.Shape) S ℓ₁ ns y.2.2.1 ∧
        PL.Logic.StateReadC S y.2.2.1.path y.2.2.1.kind.tags y.2.2.2 ∧ ∃ T₀ τs₀ vs₀, y.2.2.2 = .adt T₀ y.1 τs₀ vs₀},
        RdI ∗ (Timed.liftI (stateInterp D S) ∗ (shrI y.1.2.1 (ι.lft (some α)).atom ℓ₁ ∗ J'))) := by
    intro J'
    iintro ⟨HRd, HSI, ⟨#Ha, #Hf, #Hs⟩, HJ⟩
    imod (shr_narrowX (GF := GF) (Loc := PLoc) (Val := PL.Value) (K := BCK) (B := BC.Shape) (S := S)
      (U := shareIn ι τ_r) (a := ι.lft (some α)) (ℓ := ℓ₁) hnp) $$ [HSI HRd] with
      ⟨%k, %U', %ℓk, %v, %vs, %b', %⟨hN, hRch, hrv, hcon⟩, HSI, HU, HRd⟩
    · iframe HSI HRd; isplitl []; iexact Ha; isplitl []; iexact Hf; iexact Hs
    obtain ⟨T₀, τs₀, rfl, _⟩ := hcon
    imodintro
    iexists ⟨(k, U', ℓk, _), hN, hRch, hrv, T₀, τs₀, vs, rfl⟩
    iframe
  ihave HCl := clGo_mono (hA2 _) $$ HCl
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%y, HCl⟩
  obtain ⟨⟨k, U', ℓk, v⟩, hN, hRch, hrv, T₀, τs₀, vs₀, hv⟩ := y
  simp only at hN hRch hrv hv
  subst hv
  have hpP' : p = ⟨p.var, P₁ ++ Proj.deref :: P₂⟩ := by
    obtain ⟨_, _⟩ := p
    simp only at hpP
    rw [hpP]
  have hpath : ℓ'.path = ℓk.path := place_shr_agree (hpP' ▸ hpl) hpre' hRch hin.proj
  obtain ⟨-, hvv⟩ := PL.Logic.StateReadC.deterministic hrd (hpath ▸ hrv)
  simp only [PL.Value.adt.injEq] at hvv
  obtain ⟨-, rfl, -, -⟩ := hvv
  obtain ⟨υs, hlu⟩ := narrowAt_variants_lookup hin hFr hN
  have hc : n ∈ branches := hcov n υs hlu
  have hwn := hw n hc υs hlu
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ_r', rfl, hW₂⟩ := write_shrBorrow_inv hυ
  have hU := narrowAt_write_variants hlu hin hFr hN hW₂
  subst hU
  have hsh : τ_r'.shape = τ_r.shape := innerPath_write_shape hin hW₂ (by simp [Ty.shape])
  have eO : RawI.ownO (GF := GF) g (.ptr (.shrBorrow (ι.shapeOf τ_r))
      (.life (.read (shareIn ι τ_r')) (ι.lft (some α)) (.none (ι.layoutOf τ_r)))) ℓc =
      RawI.ownO g (shareIn ι (.shrBorrow (some (LftVar.free α)) τ_r')) ℓc := by
    rw [eB, shapeOf_eq (ι := ι) hsh, layoutOf_eq (ι := ι) hsh]
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_embed.2 $$ [Hp HCl]
  · isplitl [Hp]; iexact Hp; iexact HCl
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs n hc) ∗ J)) (by
    iintro ⟨HX, Hp, HU, HB, HW, HJ⟩
    ihave HO := HB $$ %(shareIn ι τ_r') Hp HU
    rw [eO]
    ihave HE := HW $$ %(.shrBorrow (some (LftVar.free α)) τ_r') %(Ωs n hc)
      %⟨hW₁, layoutOf_eq (ι := ι) (by simp [Ty.shape, hsh]), by simp [Ty.shape, hsh]⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists n
  isplitr
  · ipureintro
    exact ⟨⟨T', τs', vs', _, hpl⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc, υs
  isplit
  · ipureintro; exact hlu
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs n hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc _ hlu)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc _ hlu))) $$ HLf

/-- Case 3: `Eval-Match-Variants` through the owner's own shared loan (`MatchOwnOk⁺`). -/
theorem stmtI_matchVariantsOwnRef
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.variants T τs V) π)
    (hcov : ∀ n υs, Variants.lookup V n = some υs → n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hml : MatchOwnOkP O.ok Γ Ω p π (.variants T τs V))
    (hwf : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hemp : ∀ n, Variants.lookup V n = none
  · exact stmtI_matchVariantsVoid O hE h₁ hp hemp
  have hne : ∃ n υs, Variants.lookup V n = some υs := by
    by_contra h
    exact hemp fun n => by
      cases hlu : Variants.lookup V n with
      | none => rfl
      | some υs => exact (h ⟨n, υs, hlu⟩).elim
  subst h₁
  obtain ⟨π₁, a, τ_l, ss, hπ, hp₁, hLP⟩ := hml
  set P₁ := p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))
  set P₂ := p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))
  have hpq : p.projs = P₁ ++ P₂ := (List.take_append_drop _ _).symm
  intro E σ' ι F J hA hAdm hok
  have hFl : τ_l.Formed D := (Ty.Formed.shrLoan_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp₁))
  have hVl : τ_l.ValidLifetimes Γ := (Ty.ValidLifetimes_shrLoan.1 (Inv.envAll_placeProj hok.1 (O.toBC hp₁))).2
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ (hc : c ∈ branches) (υs : List Ty),
      ⌜Variants.lookup V c = some υs⌝ ∧ ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J)))
      (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, %υs, %hlu, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc υs hlu E σ' ι F J hA hAdm
      ⟨Inv.envAll_write hok.1 (Inv.matchVariants_valid (Inv.envAll_placeProj hok.1 (O.toBC hp)) hlu) (hw c hc υs hlu),
       Inv.matchVariants_formed hok.2.1 (O.toBC hp) hlu (hw c hc υs hlu), hwf c hc υs hlu⟩).trans
      (wpB_monoI (postI_mono (hsub c hc υs hlu)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  have eL : ∀ τ₀ : Ty, shareIn ι (.shrLoan a τ₀) = .life .show (ι.lft (LftVar.toFree? a)) (shareIn ι τ₀) :=
    fun τ₀ => by rw [shareIn_shrLoan]
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := (clGo_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  have hA1 : iprop(Timed.liftI (stateInterp D S) ∗ (RdI ∗ (Lives ι Γ ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜LeadsTo D E ⟨p.var, P₁⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
          ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
          τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)))) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, P₁⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ k : {k : Nat × List Ty // Variants.lookup V k.1 = some k.2 ∧ ∃ v vs,
            RawI.ReadsPLG (GF := GF) S z.1.1 (shareIn ι τ_l) ss v ∧
            Mem.IsCon (GF := GF) (Loc := PLoc) v (.adt T (τs.map ι.shapeOf)) k.1 vs},
          Timed.liftI (stateInterp D S) ∗ RdI ∗ Timed.liftI z.1.2.1 ∗
          (∃ U', ⌜SetAtG (shareIn ι (.variants T τs V)) (shareIn ι (.cons T k.1.1 τs k.1.2))
            (shareIn ι τ_l) ss U'⌝ ∧ RawI.ownO z.1.2.2 (.life .show (ι.lft (LftVar.toFree? a)) U') z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
            τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨HSI, HRd, #HM, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    rw [eL]
    ihave ⟨%n, HRn, Hback⟩ := (rdI_index (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)) $$ HRd
    ihave Hd := (lives_deadAll (GF := GF) (ι := ι) (Γ := Γ)) $$ HM
    ihave Hl := (lives_openableAll (GF := GF) (ι := ι) (Γ := Γ)) $$ HM
    imod (matchOwn_midR_variants (Val := PL.Value) (n := n) (S := S) (g := g) (ι := ι)
      (A := ι.lft (LftVar.toFree? a)) (ℓ := ℓc) (loanPathP_getAtG hLP hFl) hne
      (loanPathP_pathAts hLP hFl hVl) (loanPathP_keyAfterRef hLP)) $$ [HRn Hd Hl HSI HO]
      with ⟨HRn, HSI, %k, %υs, %vs, %v, %⟨hlu, hr, hc⟩, %U', %hU', HO⟩
    · isplitl [HRn]; iexact HRn; isplitl [Hd]; iexact Hd; isplitl [Hl]; iexact Hl
      isplitl [HSI]; iexact HSI; iexact HO
    imodintro
    iexists ⟨(k, υs), hlu, v, vs, hr, hc⟩
    isplitl [HSI]; iexact HSI
    isplitl [Hback HRn]; iapply Hback; iexact HRn
    isplitl [HX]; iexact HX
    isplitl [HO]
    · iexists U'
      isplit
      · ipureintro; exact hU'
      · iapply (ownOR_ownO (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)); iexact HO
    · iframe
  ihave HCl := clGo_mono hA1 $$ HCl
  icases clGo_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%k, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  obtain ⟨⟨k, υs⟩, hlu, v, vs, hRP, hcon⟩ := k
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  obtain ⟨u, hu⟩ := readsPLG_head hRP
  have hY : ⊢@{IProp GF} stateInterp D S -∗ iprop(emp) -∗
      ⌜∃ u, PL.Logic.StateReadC S ℓc.path ℓc.kind.tags u ∧ ∃ π', PL.PlaceEval D S ℓc.path u P₂ v π'⌝ := by
    iintro - -; ipureintro; exact ⟨u, hu, readsPLG_placeEval hLP hFl hRP hu⟩
  icases +keep (hX S iprop(emp) _ hY) $$ HS Hc HX [] with %hplace
  · iempintro
  have hc : k ∈ branches := hcov k υs hlu
  obtain ⟨u', hpu, π', hev⟩ := hplace
  obtain ⟨T', τs'', rfl, -⟩ := hcon
  have hpv : PL.Place D S p (.adt T' k τs'' vs) π' := by
    cases hpu with
    | base e hl hr he =>
      simp only [Place.mk.injEq] at e
      obtain ⟨ex, eP⟩ := e
      subst ex eP
      have ep : p = ⟨p.var, P₁ ++ P₂⟩ := by rw [← hpq]
      exact .base ep hl hr (placeEval_append he hev)
  have hwn := hw k hc υs hlu
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ₁, rfl, hW₂⟩ := write_shrLoan_inv hυ
  have hS₁ := loanPathP_write (ι := ι) hLP hFl hW₂ (by simp [Ty.shape])
  have hsh₁ : τ₁.shape = τ_l.shape := LoanPathP.write_shape hLP hW₂ (by simp [Ty.shape])
  have hsh : (Ty.shrLoan a τ₁).shape = (Ty.shrLoan a τ_l).shape := by
    simp only [Ty.shape, hsh₁]
  have hlay : ι.layoutOf (.shrLoan a τ₁) = ι.layoutOf (.shrLoan a τ_l) := by
    simp only [Interp.layoutOf, Interp.shapeOf, hsh]
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs k hc) ∗ J)) (by
    iintro ⟨HX, ⟨%U', %hS', HO⟩, HW, HJ⟩
    rw [setAtG_func hS' hS₁, ← eL]
    ihave HE := HW $$ %_ %(Ωs k hc) %⟨hW₁, hlay, hsh⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact ⟨⟨T', τs'', vs, _, hpv⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc, υs
  isplit
  · ipureintro; exact hlu
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs k hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc _ hlu)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc _ hlu))) $$ HLf

open Timed in
/-- Case 4: `Eval-Match-Variants` through a shared reference inside a shared loan (`MatchRefOk⁺`). -/
theorem stmtI_matchVariantsRefV
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : O.ok Γ Ω p .immut (.variants T τs V) π)
    (hcov : ∀ n υs, Variants.lookup V n = some υs → n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hmr : MatchRefOkP O.ok Γ Ω p π (.variants T τs V))
    (hwf : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hemp : ∀ n, Variants.lookup V n = none
  · exact stmtI_matchVariantsVoid O hE h₁ hp hemp
  have hne : ∃ n υs, Variants.lookup V n = some υs := by
    by_contra h
    exact hemp fun n => by
      cases hlu : Variants.lookup V n with
      | none => rfl
      | some υs => exact (h ⟨n, υs, hlu⟩).elim
  subst h₁
  obtain ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, hπ, ht, hp₁, hPd, hLP, hin⟩ := hmr
  set Pt := p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))
  set Pd := p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))
  have hpq : p.projs = Pt ++ Pd := (List.take_append_drop _ _).symm
  intro E σ' ι F J hA hAdm hok
  have hvl : (Ty.shrLoan a τ_l).allLifetimes (LftValidV Γ) := Inv.envAll_placeProj hok.1 (O.toBC hp₁)
  have hFl : (Ty.shrLoan a τ_l).Formed D := Inv.placeProj_formed hok.2.1 (O.toBC hp₁)
  have hF : τ_l.Formed D := (Ty.Formed.shrLoan_iff ..).1 hFl
  have hV : τ_l.ValidLifetimes Γ := (Ty.ValidLifetimes_shrLoan.1 hvl).2
  have hvb : (Ty.shrBorrow (some (LftVar.free α)) τ_r).allLifetimes (LftValidV Γ) :=
    Inv.placeProj_all hLP.placeProj (Ty.allValidLifetimes_iff.1 hV)
  simp only [Ty.allLifetimes] at hvb
  have hα : LftLive Γ α := LftValidV_free.1 hvb.1
  have hFb : (Ty.shrBorrow (some (LftVar.free α)) τ_r).Formed D := Inv.tyPlaceProj_formed hLP.placeProj hF
  have hFr : τ_r.Formed D := (Ty.Formed.shrBorrow_iff ..).1 hFb
  have hG := loanPathP_getAtG (ι := ι) hLP hF
  rw [shareIn_shrBorrowF] at hG
  have hPA := loanPathP_pathAts (ι := ι) hLP hF hV
  have hnp : (shareIn ι τ_r).NarrowPathL ns := innerPath_narrowPathL_variants hne hin hFr
  simp only [Statement.subst]
  refine PL.Logic.wp_match_dep (R := fun c => iprop(∃ (hc : c ∈ branches) (υs : List Ty),
      ⌜Variants.lookup V c = some υs⌝ ∧ ▷ ContractsI GF D hD ∗
      plFrame D σ' E (Ωs c hc) ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs c hc) ∗ J)))
      (fun S => ?_) (fun c b hbc => ?_)
  rotate_left
  · iintro ⟨%hc, %υs, %hlu, H⟩
    rw [substCtorBranches_get?' hc, Option.some.injEq] at hbc
    subst hbc
    exact (hb c hc υs hlu E σ' ι F J hA hAdm
      ⟨Inv.envAll_write hok.1 (Inv.matchVariants_valid (Inv.envAll_placeProj hok.1 (O.toBC hp)) hlu) (hw c hc υs hlu),
       Inv.matchVariants_formed hok.2.1 (O.toBC hp) hlu (hw c hc υs hlu), hwf c hc υs hlu⟩).trans
      (wpB_monoI (postI_mono (hsub c hc υs hlu)))
  unfold plFrame
  iintro HS ⟨HC, ⟨Hc, %hn, #HLf⟩, HCl⟩
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_variants]; exact seen_look_variant (GF := GF) (D := D) S)) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
  obtain ⟨ℓ', hR', T'', n, τs'', vs'', hrd⟩ := hr
  have hpl := hR' _ hrd hEnv
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  ihave HCl := clG_mono (sep_mono_left lives_openDead) $$ HCl
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := (clGo_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  have hA1 : iprop(Timed.liftI (stateInterp D S) ∗ (RdI ∗
      ((□ (∀ b, ⌜liveIn ι Γ b⌝ → Timed.openable b) ∗ □ (∀ b, ⌜∃ β, LftDead Γ β ∧ (ι.lft β).atom = b⌝ → †b)) ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜LeadsTo D E ⟨p.var, Pt⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
          ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
          τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)))) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, Pt⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ k : {k : Nat × List Ty // Variants.lookup V k.1 = some k.2 ∧
            (∃ u, PL.Logic.StateReadC S z.1.1.path z.1.1.kind.tags u) ∧
            ∀ u w π', PL.Logic.StateReadC S z.1.1.path z.1.1.kind.tags u →
              PL.PlaceEval D S z.1.1.path u (P₁ ++ Proj.deref :: P₂) w π' → ∃ T' τs' vs, w = .adt T' k.1 τs' vs},
          Timed.liftI (stateInterp D S) ∗ RdI ∗ Timed.liftI z.1.2.1 ∗
          (∀ τ_l' : Ty, ⌜Ty.Write τ_l (Pi₁ ++ PathElem.deref :: Pi₂) (.cons T k.1.1 τs k.1.2) τ_l'⌝ →
            RawI.ownO z.1.2.2 (shareIn ι (.shrLoan a τ_l')) z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
            τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨HSI, HRd, ⟨#Hl, #Hd⟩, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    rw [shareIn_shrLoan]
    ihave ⟨%m, HRm, Hback⟩ := (rdI_index (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)) $$ HRd
    ihave ⟨HDd, HAl⟩ := (lives_facts_open (GF := GF) (Loc := PLoc) (ι := ι) (Γ := Γ)) $$ [Hl Hd]
    · isplitl []; iexact Hl; iexact Hd
    have hroot := matchRef_rootLV (GF := GF) (Val := PL.Value) (n := m) (S := S) (g := g) (ℓ := ℓc)
      (A := ι.lft (LftVar.toFree? a)) hG hPA ⟨some α, hα, rfl⟩ rfl
      (loanPathP_keyAfterRef hLP) hnp
      (fun _ he => by obtain ⟨β, hβ, rfl⟩ := innerPath_readAtom_variants hin hvb.2 hFr he; exact ⟨some β, hβ, rfl⟩)
      (fun _ he => by obtain ⟨β, hβ, rfl⟩ := innerPath_loanAtom_variants hin hFr he; exact ⟨β, hβ, rfl⟩)
    unfold RefOut at hroot
    imod hroot $$ [HRm HDd HAl HSI HO]
      with ⟨HRm, HSI, %v, %ℓz, %ℓ_y, %Ly, %U', %k, %ℓk, %vk, %bk, %vs, %⟨h1, _, h3, h4, h5, h6, h7⟩, HO⟩
    · isplitl [HRm]; iexact HRm; isplitl [HDd]; iexact HDd; isplitl [HAl]; iexact HAl
      isplitl [HSI]; iexact HSI; iexact HO
    obtain ⟨υs, hlu⟩ := narrowAt_variants_lookup hin hFr h4
    obtain ⟨u, hu⟩ := readsPLG_head h1
    imodintro
    iexists ⟨(k, υs), hlu, ⟨u, hu⟩, fun u' w' π' hu' he => matchRef_tag_agree hLP hF hin.proj h1 hu' h3 h5 h6 h7 he⟩
    isplitl [HSI]; iexact HSI
    isplitl [Hback HRm]; iapply Hback; iexact HRm
    isplitl [HX]; iexact HX
    isplitl [HO]
    · iintro %τ_l' %hW
      obtain ⟨υ'', hυ'', hW₃⟩ := placeProj_write_split hLP.placeProj (Q := PathElem.deref :: Pi₂) hW
      obtain ⟨τ_r', rfl, hW₄⟩ := write_shrBorrow_inv hυ''
      have hsr := innerPath_write_shape hin hW₄ (by simp [Ty.shape])
      have hsb : (Ty.shrBorrow (some (LftVar.free α)) τ_r').shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape := by
        simp [Ty.shape, hsr]
      have hSet := loanPathP_write (ι := ι) hLP hF hW₃ hsb
      have eU : U' = shareIn ι τ_r' := narrowAt_write_variants hlu hin hFr h4 hW₄
      have hsh : ι.shapeOf τ_r' = ι.shapeOf τ_r := by simp only [Interp.shapeOf, hsr]
      have hly : ι.layoutOf τ_r' = ι.layoutOf τ_r := by simp only [Interp.layoutOf, Interp.shapeOf, hsr]
      rw [shareIn_shrBorrowF, shareIn_shrBorrowF, hsh, hly, ← eU] at hSet
      rw [shareIn_shrLoan]
      iapply HO
      ipureintro
      exact hSet
    · iframe
  ihave HCl := clGo_mono hA1 $$ HCl
  icases clGo_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%k, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  obtain ⟨⟨k, υs⟩, hlu, ⟨u, hu⟩, hag⟩ := k
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  have hY : ⊢@{IProp GF} stateInterp D S -∗ iprop(emp) -∗
      ⌜∃ v, PL.Logic.StateReadC S ℓc.path ℓc.kind.tags v ∧ PL.Logic.StateReadC S ℓc.path ℓc.kind.tags v⌝ := by
    iintro - -; ipureintro; exact ⟨u, hu, hu⟩
  icases +keep (hX S iprop(emp) _ hY) $$ HS Hc HX [] with %hplace
  · iempintro
  obtain ⟨v₀, hpt, hv₀⟩ := hplace
  have hkn : k = n := by
    obtain ⟨e, hx, hr0, he⟩ := hpl
    obtain ⟨e', hx', hr', he'⟩ := hpt
    have hxv := congrArg Place.var e
    have hPv := congrArg Place.projs e
    simp only at hxv hPv
    simp only [Place.mk.injEq] at e'
    obtain ⟨e1, rfl⟩ := e'
    rw [← e1, hxv, hx, Option.some.injEq] at hx'
    subst hx'
    rw [← hPv, hpq] at he
    obtain ⟨v₁, π₁', h₁, h₂⟩ := placeEval_split he
    obtain rfl := PL.StateRead.deterministic hr0 hr'
    obtain ⟨rfl, rfl⟩ := PL.PlaceEval.deterministic he' _ _ h₁
    rw [hPd] at h₂
    obtain ⟨_, _, _, hw'⟩ := hag _ _ _ hv₀ h₂
    simp only [PL.Value.adt.injEq] at hw'
    exact hw'.2.1.symm
  subst hkn
  have hc : k ∈ branches := hcov k υs hlu
  have hpv := hpl
  have hwn := hw k hc υs hlu
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ₁, rfl, hW₂⟩ := write_shrLoan_inv hυ
  rw [ht] at hW₂
  obtain ⟨υ'', hυ'', hW₃⟩ := placeProj_write_split hLP.placeProj (Q := PathElem.deref :: Pi₂) hW₂
  obtain ⟨τ_r', rfl, hW₄⟩ := write_shrBorrow_inv hυ''
  have hsr := innerPath_write_shape hin hW₄ (by simp [Ty.shape])
  have hsb : (Ty.shrBorrow (some (LftVar.free α)) τ_r').shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape := by
    simp [Ty.shape, hsr]
  have hsh₁ : τ₁.shape = τ_l.shape := hLP.write_shape hW₃ hsb
  have hsh : (Ty.shrLoan a τ₁).shape = (Ty.shrLoan a τ_l).shape := by
    simp only [Ty.shape, hsh₁]
  have hlay : ι.layoutOf (.shrLoan a τ₁) = ι.layoutOf (.shrLoan a τ_l) := by
    simp only [Interp.layoutOf, Interp.shapeOf, hsh]
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]; iexact HX; iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs k hc) ∗ J)) (by
    iintro ⟨HX, HO, HW, HJ⟩
    ihave HO := HO $$ %τ₁ %hW₂
    ihave HE := HW $$ %_ %(Ωs k hc) %⟨hW₁, hlay, hsh⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact ⟨⟨T'', τs'', vs'', _, hpv⟩, _, substCtorBranches_get?' hc⟩
  iframe HS
  iexists hc, υs
  isplit
  · ipureintro; exact hlu
  iframe
  isplitr
  · ipureintro
    intro x τ hm
    have hx : x ∈ (Ωs k hc).bindings.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hm
    rw [Inv.write_names (hw _ hc _ hlu)] at hx
    obtain ⟨⟨_, τ'⟩, hm', rfl⟩ := List.mem_map.1 hx
    exact hn _ τ' hm'
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) (by simp [Ty.shape]) (hw _ hc _ hlu))) $$ HLf

/-- Combined `Eval-Match-Variants` rule covering all four place cases with zero residual. -/
theorem stmtI_matchVariants
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
    (hOimmut : ∀ {Γ Ω p τ π}, Env.PlaceProj Γ Ω p .immut τ π → O.ok Γ Ω p .immut τ π)
    (hOmut : ∀ {Γ Ω p τ π}, Env.PlaceProj Γ Ω p .mut τ π → O.ok Γ Ω p .mut τ π)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {π : Path} {T : String} {τs : List Ty} {branches : PartialMap Nat Block}
    {V : List (Option (List Ty))} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match p branches) (hp : Env.PlaceProj Γ Ω p .immut (.variants T τs V) π)
    (hcov : ∀ n υs, Variants.lookup V n = some υs → n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.Write Ω π (.cons T k τs υs) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hwf : ∀ k (hk : k ∈ branches) υs, Variants.lookup V k = some υs → Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  rcases placeProj_immut_cases D hp with hns | hms | hmo | hmr
  · exact stmtI_matchVariantsOwn O hE h₁ (hOimmut hp) hcov hw hsub hb hns hwf
  · obtain ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hP, hπ, hp₁, hin⟩ := hms
    exact stmtI_matchVariantsShr O hE h₁ (hOimmut hp) hcov hw hsub hb
      ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hP, hπ, hOmut hp₁, hin⟩ hwf
  · obtain ⟨π₁, a, τ_l, ss, hπ, hp₁, hLP⟩ := hmo
    exact stmtI_matchVariantsOwnRef O hE h₁ (hOimmut hp) hcov hw hsub hb
      ⟨π₁, a, τ_l, ss, hπ, hOmut hp₁, hLP⟩ hwf
  · obtain ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, hπ, ht, hp₁, hPd, hLP, hin⟩ := matchRefOkP_of_loanRef hmr
    exact stmtI_matchVariantsRefV O hE h₁ (hOimmut hp) hcov hw hsub hb
      ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, hπ, ht, hOmut hp₁, hPd, hLP, hin⟩ hwf

end Rules

end BorrowCheck.BL.RulesI
