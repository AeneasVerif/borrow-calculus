module

public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.VariantsPointwise

/-!
# Sets of variants: compatibility

BC has no compatibility rule between two sets of variants: two sets of variants
are compatible through the folded ADT (`Compat-Variants-Adt`). The lemma below
packages this for two sets of variants with the same type arguments whose present
fields are pointwise compatible.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- A well-formed set of variants is compatible with its folded ADT at the empty
    lifetime arguments (`Compat-Variants-Adt`). -/
theorem Compat.variants_fold {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {τs : List Ty} {V : List (Option (List Ty))} (hw : (Ty.variants T τs V).WellFormedL D Δ)
    (hd : D.HasTypeDecl T T_d) :
    Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) := by
  obtain ⟨-, ⟨T_d', hd', hlenτ, hV, hne, hlenF, hcomp⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
  have heq := hd.unique hd'
  subst T_d'
  exact Compat.variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl hlenτ.symm
    (fun _ _ => .refl) hV.symm hne rfl (fun n υs h => (hlenF n υs h).symm)
    (fun n υs h k hk hk' => Compat.symm (hcomp n υs h k hk hk'))

/-- A non-empty set of variants `T⟨τs⟩.W` whose present variants are present in a
    well-formed set of variants `T⟨τs⟩.V`, with pointwise compatible fields, is compatible
    with it. -/
theorem Compat.variants_of_fields {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V W : List (Option (List Ty))} (hw : (Ty.variants T τs V).WellFormedL D Δ)
    (hlen : W.length = V.length)
    (hsub : ∀ n υs, Variants.lookup W n = some υs → ∃ υs',
      Variants.lookup V n = some υs' ∧ υs.length = υs'.length ∧
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Compat D υs[k] υs'[k])
    (hne : ∃ n, Variants.lookup W n ≠ none) :
    Compat D (.variants T τs W) (.variants T τs V) := by
  obtain ⟨-, ⟨T_d, hd, hlenτ, hV, hneV, hlenF, hcomp⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
  have hold : Compat D (.variants T τs V)
      (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
    Compat.variantsAdt rfl rfl hd (by simp) rfl hlenτ.symm (fun _ _ => .refl) hV.symm hneV rfl
      (fun n υs h => (hlenF n υs h).symm)
      (fun n υs h k hk hk' => Compat.symm (hcomp n υs h k hk hk'))
  have hnew : Compat D (.variants T τs W)
      (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) := by
    refine Compat.variantsAdt rfl rfl hd (by simp) rfl hlenτ.symm (fun _ _ => .refl)
      (hlen.trans hV.symm) hne rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
    · obtain ⟨υs', h', hl, -⟩ := hsub n υs h
      exact hl.trans (hlenF n υs' h').symm
    · obtain ⟨υs', h', hl, hc⟩ := hsub n υs h
      have hlF := hlenF n υs' h'
      exact (hc k hk (by omega)).trans (Compat.symm (hcomp n υs' h' k (by omega) hk'))
  exact hnew.trans hold.symm

/-- `Compat.variants_of_fields` for a set of variants mapped by `f`, each field being
    compatible with its image. -/
theorem Compat.variants_map {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {f : Ty → Ty} (hw : (Ty.variants T τs V).WellFormedL D Δ)
    (hf : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Compat D (f υ) υ) :
    Compat D (.variants T τs (V.map (Option.map (List.map f)))) (.variants T τs V) := by
  obtain ⟨-, ⟨-, -, -, -, hne, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
  refine Compat.variants_of_fields hw (by simp) (fun n υs h => ?_)
    (Variants.exists_ne_none_map_optMap hne)
  obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
  refine ⟨υs₀, h₀, by simp, fun k hk hk' => ?_⟩
  simp only [List.getElem_map]
  exact hf υs₀ (Variants.lookup_mem h₀) _ (List.getElem_mem hk')

end BorrowCheck.BC

end
