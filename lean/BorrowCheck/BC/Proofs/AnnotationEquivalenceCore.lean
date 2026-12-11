module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

/-!
# Values differing only in the lifetimes of their layout annotations (proof-only)

`lifetimes(τ)` ignores the lifetimes of the layout annotations of `τ` (the type carried
by a bottom, the type arguments of a constructor application). Two values which differ
only there have the same erasure of their layout annotations (`Ty.eraseLayout`) and
the same erasure of all their lifetimes, bound ones included (`Ty.eraseAllLfts`).
Well-formed such values are layout equivalent (`Ty.LayoutEquivalent.of_erase`), hence
interchangeable in every judgement that ignores layout annotations.
-/

namespace BorrowCheck.BC

/-- `τ` with every lifetime erased, the bound ones and the constraints of function
    pointers included. Proof-only. -/
def Ty.eraseAllLfts : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Ty.eraseAllLfts)
  | .mutBorrow _ τ_p τ_c => .mutBorrow none τ_p.eraseAllLfts τ_c.eraseAllLfts
  | .shrBorrow _ τ => .shrBorrow none τ.eraseAllLfts
  | .mutLoan _ τ => .mutLoan none τ.eraseAllLfts
  | .shrLoan _ τ => .shrLoan none τ.eraseAllLfts
  | .resBorrow _ τ_p _ τ_f => .resBorrow none τ_p.eraseAllLfts none τ_f.eraseAllLfts
  | .resLoan _ τ_p τ_c _ τ_f =>
      .resLoan none τ_p.eraseAllLfts τ_c.eraseAllLfts none τ_f.eraseAllLfts
  | .box τ => .box τ.eraseAllLfts
  | .adt T αs τs => .adt T (αs.map fun _ => none) (τs.map Ty.eraseAllLfts)
  | .cons T n τs υs => .cons T n (τs.map Ty.eraseAllLfts) (υs.map Ty.eraseAllLfts)
  | .bot τ => .bot τ.eraseAllLfts
  | .fnPtr n _ τs τ => .fnPtr n [] (τs.map Ty.eraseAllLfts) τ.eraseAllLfts
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseAllLfts τ₁.eraseAllLfts
  | .variants T τs V =>
      .variants T (τs.map Ty.eraseAllLfts) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map Ty.eraseAllLfts))

theorem Ty.eraseAllLfts_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).eraseAllLfts =
      .variants T (τs.map Ty.eraseAllLfts) (V.map (Option.map (List.map Ty.eraseAllLfts))) := by
  simp only [Ty.eraseAllLfts, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- Erasing every lifetime keeps the shape. -/
theorem Ty.shape_eraseAllLfts (τ : Ty) : τ.eraseAllLfts.shape = τ.shape := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.eraseAllLfts, Ty.shape]
  | bot τ ih => simp only [Ty.eraseAllLfts, Ty.shape, ih]
  | tuple vs ih =>
      simp only [Ty.eraseAllLfts, Ty.shape, List.map_map, Function.comp_def,
        List.map_congr_left ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.eraseAllLfts, Ty.shape, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.eraseAllLfts, Ty.shape, ih]
  | mutLoan α τ ih => simp only [Ty.eraseAllLfts, Ty.shape, ih]
  | shrLoan α τ ih => simp only [Ty.eraseAllLfts, Ty.shape, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Ty.eraseAllLfts, Ty.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Ty.eraseAllLfts, Ty.shape, ihp, ihf]
  | box τ ih => simp only [Ty.eraseAllLfts, Ty.shape, ih]
  | adt T αs vs ih =>
      simp only [Ty.eraseAllLfts, Ty.shape, List.map_map, Function.comp_def,
        List.map_congr_left ih]
  | cons T n vs ws ihv ihw =>
      simp only [Ty.eraseAllLfts, Ty.shape, List.map_map, Function.comp_def,
        List.map_congr_left ihv]
  | fnPtr n C vs τ ihv ih =>
      simp only [Ty.eraseAllLfts, Ty.shape, List.map_map, Function.comp_def,
        List.map_congr_left ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.eraseAllLfts, Ty.shape, ih₀]
  | variants T τs V ihτ _ =>
      rw [Ty.eraseAllLfts_variants]
      simp only [Ty.shape, List.map_map, Function.comp_def, List.map_congr_left ihτ]

/-- Erasing every lifetime forgets an opening. -/
theorem Ty.eraseAllLfts_openLft (a : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open a k).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.open a k).eraseAllLfts = τ.eraseAllLfts) →
      ∀ k, (τs.map (Ty.open a k)).map Ty.eraseAllLfts = τs.map Ty.eraseAllLfts := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open, Ty.eraseAllLfts]
  | bot τ ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, ih k]
  | tuple vs ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, hlist vs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.open, Ty.eraseAllLfts, ih k]
  | adt T αs vs ih =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, hlist vs ih k, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, hlist vs ihv k, hlist ws ihw k]
  | fnPtr n C vs τ ihv ih =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, hlist vs ihv (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.open, Ty.eraseAllLfts, ih₀ k, ih₁ k]
  | variants T τs V ihτ ihV =>
      intro k
      rw [Ty.open_variants, Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants, hlist τs ihτ k,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs) k

@[simp] theorem Ty.eraseAllLfts_openBody (a : List (Option Lifetime)) (τ : Ty) :
    (τ.open a).eraseAllLfts = τ.eraseAllLfts :=
  Ty.eraseAllLfts_openLft a τ 0

/-- Erasing every lifetime forgets a closing. -/
theorem Ty.eraseAllLfts_closeLft (βs : List Lifetime) (τ : Ty) :
    ∀ k, (τ.close βs k).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.close βs k).eraseAllLfts = τ.eraseAllLfts) →
      ∀ k, (τs.map (Ty.close βs k)).map Ty.eraseAllLfts =
        τs.map Ty.eraseAllLfts := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.close, Ty.eraseAllLfts]
  | bot τ ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, ih k]
  | tuple vs ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, hlist vs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.close, Ty.eraseAllLfts, ih k]
  | adt T αs vs ih =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, hlist vs ih k, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, hlist vs ihv k, hlist ws ihw k]
  | fnPtr n C vs τ ihv ih =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, hlist vs ihv (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.close, Ty.eraseAllLfts, ih₀ k, ih₁ k]
  | variants T τs V ihτ ihV =>
      intro k
      rw [Ty.close_variants, Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants, hlist τs ihτ k,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs) k

/-- Erasing every lifetime forgets a shift. -/
theorem Ty.eraseAllLfts_shiftLft (τ : Ty) :
    ∀ c, (τ.shiftLft c).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ c,
      (τ.shiftLft c).eraseAllLfts = τ.eraseAllLfts) →
      ∀ c, (τs.map (Ty.shiftLft c)).map Ty.eraseAllLfts =
        τs.map Ty.eraseAllLfts := by
    intro τs ih c
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ c
  induction τ using Ty.induct with
  | lit | var | symbolic => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts]
  | bot τ ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih c]
  | tuple vs ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, hlist vs ih c]
  | mutBorrow α p q ihp ihq =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ihp c, ihq c]
  | shrBorrow α τ ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih c]
  | mutLoan α τ ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih c]
  | shrLoan α τ ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih c]
  | resLoan α p q β f ihp ihq ihf =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ihp c, ihq c, ihf c]
  | resBorrow α p β f ihp ihf =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ihp c, ihf c]
  | box τ ih => intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih c]
  | adt T αs vs ih =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, hlist vs ih c, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, hlist vs ihv c, hlist ws ihw c]
  | fnPtr n C vs τ ihv ih =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, hlist vs ihv (c + 1), ih (c + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c; simp only [Ty.shiftLft, Ty.eraseAllLfts, ih₀ c, ih₁ c]
  | variants T τs V ihτ ihV =>
      intro c
      rw [Ty.shiftLft_variants, Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants, hlist τs ihτ c,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs) c

/-- Erasing every lifetime forgets a map of the free lifetimes. -/
theorem Ty.eraseAllLfts_mapOptLifetimes (g : Option Lifetime → Option Lifetime)
    (τ : Ty) : (τ.mapOptLifetimes g).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs,
      (τ.mapOptLifetimes g).eraseAllLfts = τ.eraseAllLfts) →
      (τs.map (Ty.mapOptLifetimes g)).map Ty.eraseAllLfts =
        τs.map Ty.eraseAllLfts := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts]
  | bot τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih]
  | tuple vs ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih]
  | mutLoan α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih]
  | shrLoan α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ihp, ihf]
  | box τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih]
  | adt T αs vs ih =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, hlist vs ih, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, hlist vs ihv, hlist ws ihw]
  | fnPtr n C vs τ ihv ih =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.eraseAllLfts, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants,
        hlist τs ihτ, Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs)

/-- Erasing every lifetime forgets a renaming. -/
theorem Ty.eraseAllLfts_substLifetimes (ρ : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes ρ).eraseAllLfts = τ.eraseAllLfts := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.eraseAllLfts_mapOptLifetimes]

/-- The erasure of every lifetime of a declaration instantiation only depends on the
    erasures of the type arguments. -/
theorem Ty.eraseAllLfts_substDecl_congr (T_d : TypeDecl) (τ : Ty) :
    ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Ty),
      τs.map Ty.eraseAllLfts = τs'.map Ty.eraseAllLfts →
      (τ.substDecl T_d αs τs).eraseAllLfts = (τ.substDecl T_d αs' τs').eraseAllLfts := by
  have hlist : ∀ (vs : List Ty), (∀ v ∈ vs, ∀ (αs αs' : List (Option LftVar))
      (τs τs' : List Ty), τs.map Ty.eraseAllLfts = τs'.map Ty.eraseAllLfts →
      (v.substDecl T_d αs τs).eraseAllLfts = (v.substDecl T_d αs' τs').eraseAllLfts) →
      ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Ty),
      τs.map Ty.eraseAllLfts = τs'.map Ty.eraseAllLfts →
      (vs.map (Ty.substDecl T_d αs τs)).map Ty.eraseAllLfts =
        (vs.map (Ty.substDecl T_d αs' τs')).map Ty.eraseAllLfts := by
    intro vs ih αs αs' τs τs' h
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs αs' τs τs' h
  induction τ using Ty.induct with
  | lit | symbolic => intros; simp only [Ty.substDecl, Ty.eraseAllLfts]
  | var a =>
      intro αs αs' τs τs' h
      have hg : ∀ o : Option Ty, (o.getD (.var a)).eraseAllLfts =
          (o.map Ty.eraseAllLfts).getD (.var a) := by
        intro o
        cases o with
        | none => simp only [Option.getD_none, Option.map_none, Ty.eraseAllLfts]
        | some v => rfl
      simp only [Ty.substDecl, hg, ← TypeDecl.tyArg_map_ext, h]
  | bot τ ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih αs αs' τs τs' h]
  | tuple vs ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, hlist vs ih αs αs' τs τs' h]
  | mutBorrow α p c ihp ihc =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ihp αs αs' τs τs' h, ihc αs αs' τs τs' h]
  | shrBorrow α τ ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih αs αs' τs τs' h]
  | mutLoan α τ ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih αs αs' τs τs' h]
  | shrLoan α τ ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih αs αs' τs τs' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ihp αs αs' τs τs' h,
        ihc αs αs' τs τs' h, ihf αs αs' τs τs' h]
  | resBorrow α p β f ihp ihf =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ihp αs αs' τs τs' h, ihf αs αs' τs τs' h]
  | box τ ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih αs αs' τs τs' h]
  | adt T αs₀ vs ih =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, hlist vs ih αs αs' τs τs' h, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, hlist vs ihv αs αs' τs τs' h,
        hlist ws ihw αs αs' τs τs' h]
  | fnPtr n C vs τ ihv ih =>
      intro αs αs' τs τs' h
      have hs : (τs.map (Ty.shiftLft 0)).map Ty.eraseAllLfts =
          (τs'.map (Ty.shiftLft 0)).map Ty.eraseAllLfts := by
        simp only [List.map_map, Function.comp_def, Ty.eraseAllLfts_shiftLft]
        simpa only [List.map_map, Function.comp_def] using h
      simp only [Ty.substDecl, Ty.eraseAllLfts,
        hlist vs ihv (αs.map (·.map (LftVar.shift 0))) (αs'.map (·.map (LftVar.shift 0))) _ _ hs,
        ih (αs.map (·.map (LftVar.shift 0))) (αs'.map (·.map (LftVar.shift 0))) _ _ hs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs αs' τs τs' h
      simp only [Ty.substDecl, Ty.eraseAllLfts, ih₀ αs αs' τs τs' h, ih₁ αs αs' τs τs' h]
  | variants T τs₀ V ihτ ihV =>
      intro αs αs' τs τs' h
      rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.eraseAllLfts_variants,
        Ty.eraseAllLfts_variants, hlist τs₀ ihτ αs αs' τs τs' h, Variants.map_optMap_map,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map, ← List.map_map]
        exact hlist υs (ihV υs hυs) αs αs' τs τs' h

/-- The erasure of the layout annotations of a declaration instantiation only depends on
    the erasures of the type arguments. -/
theorem Ty.eraseLayout_substDecl_congr (T_d : TypeDecl) (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs τs' : List Ty),
      τs.map Ty.eraseLayout = τs'.map Ty.eraseLayout →
      (τ.substDecl T_d αs τs).eraseLayout = (τ.substDecl T_d αs τs').eraseLayout := by
  have hlist : ∀ (vs : List Ty), (∀ v ∈ vs, ∀ (αs : List (Option LftVar))
      (τs τs' : List Ty), τs.map Ty.eraseLayout = τs'.map Ty.eraseLayout →
      (v.substDecl T_d αs τs).eraseLayout = (v.substDecl T_d αs τs').eraseLayout) →
      ∀ (αs : List (Option LftVar)) (τs τs' : List Ty),
      τs.map Ty.eraseLayout = τs'.map Ty.eraseLayout →
      (vs.map (Ty.substDecl T_d αs τs)).map Ty.eraseLayout =
        (vs.map (Ty.substDecl T_d αs τs')).map Ty.eraseLayout := by
    intro vs ih αs τs τs' h
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs τs τs' h
  induction τ using Ty.induct with
  | lit | symbolic => intros; simp only [Ty.substDecl, Ty.eraseLayout]
  | var a =>
      intro αs τs τs' h
      have hg : ∀ o : Option Ty, (o.getD (.var a)).eraseLayout =
          (o.map Ty.eraseLayout).getD (.var a) := by
        intro o
        cases o with
        | none => simp only [Option.getD_none, Option.map_none, Ty.eraseLayout]
        | some v => rfl
      simp only [Ty.substDecl, hg, ← TypeDecl.tyArg_map_ext, h]
  | bot τ ih => intros; simp only [Ty.substDecl, Ty.eraseLayout]
  | tuple vs ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, hlist vs ih αs τs τs' h]
  | mutBorrow α p c ihp ihc =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h]
  | shrBorrow α τ ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ih αs τs τs' h]
  | mutLoan α τ ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ih αs τs τs' h]
  | shrLoan α τ ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ih αs τs τs' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h,
        ihf αs τs τs' h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ihp αs τs τs' h, ihf αs τs τs' h]
  | box τ ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ih αs τs τs' h]
  | adt T αs₀ vs ih =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, hlist vs ih αs τs τs' h]
  | cons T n vs ws ihv ihw =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, hlist ws ihw αs τs τs' h]
  | fnPtr n C vs τ ihv ih =>
      intro αs τs τs' h
      have hs : (τs.map (Ty.shiftLft 0)).map Ty.eraseLayout =
          (τs'.map (Ty.shiftLft 0)).map Ty.eraseLayout := by
        have h' := congrArg (List.map (Ty.shiftLft 0)) h
        simp only [List.map_map, Function.comp_def, Ty.eraseLayout_shiftLft] at h' ⊢
        exact h'
      simp only [Ty.substDecl, Ty.eraseLayout,
        hlist vs ihv (αs.map (·.map (LftVar.shift 0))) _ _ hs,
        ih (αs.map (·.map (LftVar.shift 0))) _ _ hs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs τs' h
      simp only [Ty.substDecl, Ty.eraseLayout, ih₀ αs τs τs' h, ih₁ αs τs τs' h]
  | variants T τs₀ V _ ihV =>
      intro αs τs τs' h
      rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.eraseLayout_variants,
        Ty.eraseLayout_variants, Variants.map_optMap_map, Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        rw [← List.map_map, ← List.map_map]
        exact hlist υs (ihV υs hυs) αs τs τs' h

/-- Two lists with the same images have the same images elementwise. -/
private theorem map_eq_getElem {f : Ty → Ty} {xs ys : List Ty}
    (h : xs.map f = ys.map f) (i : Nat) (hi : i < xs.length) (hi' : i < ys.length) :
    f xs[i] = f ys[i] := by
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this

/-- Well-formed annotations with the same erasure of every lifetime are compatible. -/
private theorem compat_of_eraseAllLfts {D : DeclCtx} {Δ : TyVarCtx} {a b : Ty}
    (ha : a.WellFormedLayout D Δ) (hb : b.WellFormedLayout D Δ)
    (h : a.eraseAllLfts = b.eraseAllLfts) : Compat D a b :=
  Compat.ofShapeRec ha.toL hb.toL (ha.closed _) (hb.closed _) (by
    rw [← Ty.shape_eraseAllLfts a, h, Ty.shape_eraseAllLfts])

private theorem layoutEquivalent_of_erase_aux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ v w : Ty, v.nodes < N → v.WellFormedLayout D Δ → w.WellFormedLayout D Δ →
      w.eraseLayout = v.eraseLayout → w.eraseAllLfts = v.eraseAllLfts →
      Ty.LayoutEquivalent D v w := by
  induction N with
  | zero => intro v _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro v w hN hv hw he ha
    have hlt : ∀ {vs : List Ty} {i : Nat} (hi : i < vs.length),
        Tys.nodes vs < N → vs[i].nodes < N := fun hi h =>
      lt_of_le_of_lt (Tys.nodes_getElem_le _ _ hi) h
    cases v with
    | lit l => exact .refl (Ty.eraseLayout_eq_lit he).symm
    | var a => exact .refl (Ty.eraseLayout_eq_var he).symm
    | symbolic s l => exact .refl (Ty.eraseLayout_eq_symbolic he).symm
    | tuple vs =>
        obtain ⟨ws, rfl, hes⟩ := Ty.eraseLayout_eq_tuple he
        simp only [Ty.eraseAllLfts, Ty.tuple.injEq] at ha
        simp only [Ty.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        refine .tuple rfl rfl hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
          (Ty.WellFormedLayout.tuple_iff.mp hv _ (List.getElem_mem hi))
          (Ty.WellFormedLayout.tuple_iff.mp hw _ (List.getElem_mem _))
          (map_eq_getElem hes i _ hi) (map_eq_getElem ha i _ hi))
    | mutBorrow α p c =>
        obtain ⟨p', c', rfl, hp, hc⟩ := Ty.eraseLayout_eq_mutBorrow he
        simp only [Ty.eraseAllLfts, Ty.mutBorrow.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        obtain ⟨-, hvp, hvc, -⟩ := Ty.WellFormedLayout.mutBorrow_iff.mp hv
        obtain ⟨-, hwp, hwc, -⟩ := Ty.WellFormedLayout.mutBorrow_iff.mp hw
        exact .mutBorrow rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvc hwc hc ha.2)
    | shrBorrow α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Ty.eraseLayout_eq_shrBorrow he
        simp only [Ty.eraseAllLfts, Ty.shrBorrow.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        exact .shrBorrow rfl rfl (ih _ _ (by omega) (Ty.WellFormedLayout.shrBorrow_iff.mp hv).1
          (Ty.WellFormedLayout.shrBorrow_iff.mp hw).1 hτ ha)
    | mutLoan α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Ty.eraseLayout_eq_mutLoan he
        simp only [Ty.eraseAllLfts, Ty.mutLoan.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        exact .mutLoan rfl rfl (ih _ _ (by omega) (Ty.WellFormedLayout.mutLoan_iff.mp hv).1
          (Ty.WellFormedLayout.mutLoan_iff.mp hw).1 hτ ha)
    | shrLoan α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Ty.eraseLayout_eq_shrLoan he
        simp only [Ty.eraseAllLfts, Ty.shrLoan.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        exact .shrLoan rfl rfl (ih _ _ (by omega) (Ty.WellFormedLayout.shrLoan_iff.mp hv).1
          (Ty.WellFormedLayout.shrLoan_iff.mp hw).1 hτ ha)
    | box τ =>
        obtain ⟨τ', rfl, hτ⟩ := Ty.eraseLayout_eq_box he
        simp only [Ty.eraseAllLfts, Ty.box.injEq] at ha
        simp only [Ty.nodes] at hN
        exact .box rfl rfl (ih _ _ (by omega) (Ty.WellFormedLayout.box_iff.mp hv)
          (Ty.WellFormedLayout.box_iff.mp hw) hτ ha)
    | resBorrow α p β f =>
        obtain ⟨p', f', rfl, hp, hf⟩ := Ty.eraseLayout_eq_resBorrow he
        simp only [Ty.eraseAllLfts, Ty.resBorrow.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        obtain ⟨-, hvp, hvf, -⟩ := Ty.WellFormedLayout.resBorrow_iff.mp hv
        obtain ⟨-, hwp, hwf, -⟩ := Ty.WellFormedLayout.resBorrow_iff.mp hw
        exact .resBorrow rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvf hwf hf ha.2)
    | resLoan α p c β f =>
        obtain ⟨p', c', f', rfl, hp, hc, hf⟩ := Ty.eraseLayout_eq_resLoan he
        simp only [Ty.eraseAllLfts, Ty.resLoan.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        obtain ⟨-, -, hvp, hvc, hvf, -⟩ := Ty.WellFormedLayout.resLoan_iff.mp hv
        obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormedLayout.resLoan_iff.mp hw
        exact .resLoan rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvc hwc hc ha.2.1) (ih _ _ (by omega) hvf hwf hf ha.2.2)
    | adt T αs vs =>
        obtain ⟨ws, rfl, hes⟩ := Ty.eraseLayout_eq_adt he
        simp only [Ty.eraseAllLfts, Ty.adt.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        obtain ⟨⟨T_d, hT, -, -⟩, hvs, -⟩ := Ty.WellFormedLayout.adt_iff.mp hv
        obtain ⟨-, hws, -⟩ := Ty.WellFormedLayout.adt_iff.mp hw
        exact .adt rfl rfl hT hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
          (hvs _ (List.getElem_mem hi)) (hws _ (List.getElem_mem _))
          (map_eq_getElem hes i _ hi) (map_eq_getElem ha i _ hi))
    | cons T n ts us =>
        obtain ⟨ts', us', rfl, hes⟩ := Ty.eraseLayout_eq_cons he
        simp only [Ty.eraseAllLfts, Ty.cons.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        have hlenτ : ts'.length = ts.length := by simpa using congrArg List.length ha.1
        obtain ⟨hvts, -, hvus⟩ := Ty.WellFormedLayout.cons_iff.mp hv
        obtain ⟨hwts, -, hwus⟩ := Ty.WellFormedLayout.cons_iff.mp hw
        exact .cons rfl rfl hlenτ.symm
          (fun i hi => compat_of_eraseAllLfts (hvts _ (List.getElem_mem hi))
            (hwts _ (List.getElem_mem _)) (map_eq_getElem ha.1 i _ hi).symm)
          hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
            (hvus _ (List.getElem_mem hi)) (hwus _ (List.getElem_mem _))
            (map_eq_getElem hes i _ hi) (map_eq_getElem ha.2 i _ hi))
    | bot a =>
        obtain ⟨a', rfl⟩ := Ty.eraseLayout_eq_bot he
        simp only [Ty.eraseAllLfts, Ty.bot.injEq] at ha
        exact .bot rfl rfl (compat_of_eraseAllLfts (Ty.WellFormedLayout.bot_iff.mp hv)
          (Ty.WellFormedLayout.bot_iff.mp hw) ha.symm)
    | fnPtr n C ts t =>
        obtain ⟨ts', t', rfl, hes, het⟩ := Ty.eraseLayout_eq_fnPtr he
        simp only [Ty.eraseAllLfts, Ty.fnPtr.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        refine .fnPtr rfl rfl hlen.symm (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
        · obtain ⟨-, hvts, -⟩ := Ty.WellFormedLayout.fnPtr_at hD hv hγ
          obtain ⟨-, hwts, -⟩ := Ty.WellFormedLayout.fnPtr_at hD hw hγ
          refine ih _ _ (by rw [Ty.nodes_openBody]; exact hlt hi (by omega))
            (hvts _ (List.getElem_mem hi)) (hwts _ (List.getElem_mem _))
            (Ty.eraseLayout_openBody_congr _ (map_eq_getElem hes i _ hi)) ?_
          rw [Ty.eraseAllLfts_openBody, Ty.eraseAllLfts_openBody]
          exact map_eq_getElem ha.1 i _ hi
        · obtain ⟨-, -, hvt⟩ := Ty.WellFormedLayout.fnPtr_at hD hv hγ
          obtain ⟨-, -, hwt⟩ := Ty.WellFormedLayout.fnPtr_at hD hw hγ
          refine ih _ _ (by rw [Ty.nodes_openBody]; omega) hvt hwt
            (Ty.eraseLayout_openBody_congr _ het) ?_
          rw [Ty.eraseAllLfts_openBody, Ty.eraseAllLfts_openBody]
          exact ha.2
    | ifThenElse s τ₀ τ₁ =>
        obtain ⟨τ₀', τ₁', rfl, h₀, h₁⟩ := Ty.eraseLayout_eq_ifThenElse he
        simp only [Ty.eraseAllLfts, Ty.ifThenElse.injEq, true_and] at ha
        simp only [Ty.nodes] at hN
        obtain ⟨-, hv₀, hv₁⟩ := Ty.WellFormedLayout.ifThenElse_iff.mp hv
        obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormedLayout.ifThenElse_iff.mp hw
        exact .ifThenElse rfl rfl (ih _ _ (by omega) hv₀ hw₀ h₀ ha.1)
          (ih _ _ (by omega) hv₁ hw₁ h₁ ha.2)
    | variants T τs V =>
        obtain ⟨τs', V', rfl, hes⟩ := Ty.eraseLayout_eq_variants he
        rw [Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants, Ty.variants.injEq] at ha
        obtain ⟨-, haτ, haV⟩ := ha
        simp only [Ty.nodes] at hN
        obtain ⟨hvτ, -, hvυ⟩ := Ty.WellFormedLayout.variants_iff.mp hv
        obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp hw
        have hlenτ : τs'.length = τs.length := by simpa using congrArg List.length haτ
        have hlenV : V'.length = V.length := by simpa using congrArg List.length hes
        have hpair : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
            υs'.map Ty.eraseLayout = υs.map Ty.eraseLayout ∧
              υs'.map Ty.eraseAllLfts = υs.map Ty.eraseAllLfts := by
          intro n υs υs' h h'
          obtain ⟨w₁, hw₁, he₁⟩ := Variants.lookup_of_map_optMap_eq hes h
          obtain ⟨w₂, hw₂, he₂⟩ := Variants.lookup_of_map_optMap_eq haV h
          rw [h'] at hw₁ hw₂
          cases hw₁
          cases hw₂
          exact ⟨he₁, he₂⟩
        refine .variants rfl rfl hlenτ.symm (fun i hi => compat_of_eraseAllLfts
            (hvτ _ (List.getElem_mem hi)) (hwτ _ (List.getElem_mem _))
            (map_eq_getElem haτ i _ hi).symm) hlenV.symm (fun n => ?_)
          (fun n υs υs' h h' => (List.length_eq_of_map_eraseLayout (hpair n υs υs' h h').1).symm)
          (fun n υs υs' h h' k hk hk' => ih _ _ (hlt hk (by
              have := Variants.nodes_le_of_mem (Variants.lookup_mem h)
              omega))
            (hvυ υs (Variants.lookup_mem h) _ (List.getElem_mem hk))
            (hwυ υs' (Variants.lookup_mem h') _ (List.getElem_mem hk'))
            (map_eq_getElem (hpair n υs υs' h h').1 k hk' hk)
            (map_eq_getElem (hpair n υs υs' h h').2 k hk' hk))
        have := congrArg (fun W => Variants.lookup W n) hes
        simp only [Variants.lookup_map_optMap] at this
        constructor
        · intro h
          rw [h, Option.map_none] at this
          exact Option.map_eq_none_iff.mp this
        · intro h
          rw [h, Option.map_none] at this
          exact Option.map_eq_none_iff.mp this.symm

/-- **Values differing only in the lifetimes of their layout annotations are layout
    equivalent**: well-formed values with the same erasure of their layout annotations
    and the same erasure of every lifetime. -/
theorem Ty.LayoutEquivalent.of_erase {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {v w : Ty} (hv : v.WellFormedLayout D Δ) (hw : w.WellFormedLayout D Δ)
    (he : v.eraseLayout = w.eraseLayout) (ha : v.eraseAllLfts = w.eraseAllLfts) :
    Ty.LayoutEquivalent D v w :=
  layoutEquivalent_of_erase_aux hD _ v w (Nat.lt_succ_self _) hv hw he.symm ha.symm

/-- Declaration substitution commutes with erasing the layout annotations, up to
    erasure. -/
theorem Ty.eraseLayout_substDecl_eraseLayout (T_d : TypeDecl) (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (τ.eraseLayout.substDecl T_d αs τs).eraseLayout =
        (τ.substDecl T_d αs τs).eraseLayout := by
  have hlist : ∀ (vs : List Ty), (∀ v ∈ vs, ∀ αs τs,
      (v.eraseLayout.substDecl T_d αs τs).eraseLayout =
        (v.substDecl T_d αs τs).eraseLayout) → ∀ αs τs,
      ((vs.map Ty.eraseLayout).map (Ty.substDecl T_d αs τs)).map Ty.eraseLayout =
        (vs.map (Ty.substDecl T_d αs τs)).map Ty.eraseLayout := by
    intro vs ih αs τs
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs τs
  induction τ using Ty.induct with
  | lit | var | symbolic => intro αs τs; simp only [Ty.eraseLayout]
  | bot τ _ => intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, List.map_nil]
  | tuple vs ih =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, hlist vs ih αs τs]
  | mutBorrow α p c ihp ihc =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ihp αs τs, ihc αs τs]
  | shrBorrow α τ ih =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ih αs τs]
  | mutLoan α τ ih =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ih αs τs]
  | shrLoan α τ ih =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ih αs τs]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs
      simp only [Ty.eraseLayout, Ty.substDecl, ihp αs τs, ihc αs τs, ihf αs τs]
  | resBorrow α p β f ihp ihf =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ihp αs τs, ihf αs τs]
  | box τ ih => intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ih αs τs]
  | adt T βs vs ih =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, hlist vs ih αs τs]
  | cons T n vs ws _ ihw =>
      intro αs τs
      simp only [Ty.eraseLayout, Ty.substDecl, List.map_nil, hlist ws ihw αs τs]
  | fnPtr n C vs τ ihv ih =>
      intro αs τs
      simp only [Ty.eraseLayout, Ty.substDecl, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs; simp only [Ty.eraseLayout, Ty.substDecl, ih₀ αs τs, ih₁ αs τs]
  | variants T τs₀ V _ ihV =>
      intro αs τs
      simp only [Ty.eraseLayout_variants, Ty.substDecl_variants, List.map_nil,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        have := hlist υs (ihV υs hυs) αs τs
        simp only [List.map_map] at this ⊢
        exact this

/-- Erasing the layout annotations commutes with a map of the free lifetimes. -/
theorem Ty.eraseLayout_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes g).eraseLayout = τ.eraseLayout.mapOptLifetimes g := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs,
      (τ.mapOptLifetimes g).eraseLayout = τ.eraseLayout.mapOptLifetimes g) →
      (τs.map (Ty.mapOptLifetimes g)).map Ty.eraseLayout =
        (τs.map Ty.eraseLayout).map (Ty.mapOptLifetimes g) := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes, Ty.eraseLayout]
  | bot τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.eraseLayout, List.map_nil]
  | tuple vs ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ih]
  | mutLoan α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ih]
  | shrLoan α τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ihp, ihf]
  | box τ ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ih]
  | adt T αs vs ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, hlist vs ih]
  | cons T n vs ws ihv ihw =>
      simp only [Ty.mapOptLifetimes, Ty.eraseLayout, hlist ws ihw, List.map_nil]
  | fnPtr n C vs τ ihv ih => simp only [Ty.mapOptLifetimes, Ty.eraseLayout, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.eraseLayout, ih₀, ih₁]
  | variants T τs V _ ihV =>
      simp only [Ty.mapOptLifetimes_variants, Ty.eraseLayout_variants, List.map_nil,
        Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => by
        have := hlist υs (ihV υs hυs)
        simp only [List.map_map] at this ⊢
        exact this

/-- Erasing the layout annotations introduces no `∅`. -/
theorem Ty.noEmptyLifetime_eraseLayout (τ : Ty) (h : τ.noEmptyLifetime) :
    τ.eraseLayout.noEmptyLifetime := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
  | bot τ _ =>
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime, List.not_mem_nil, false_imp_iff,
        forall_const]
  | tuple vs ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv (h v hv)
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ih h
  | adt T αs vs ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime, List.mem_map]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv (h.2 v hv)
  | cons T n vs ws _ ihw =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime, List.mem_map, List.not_mem_nil,
        false_imp_iff, forall_const, true_and]
      rintro _ ⟨w, hw, rfl⟩
      exact ihw w hw (h.2 w hw)
  | fnPtr n C vs τ ihv ih =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime, List.mem_map]
      refine ⟨h.1, ?_, ih h.2.2⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ihv v hv (h.2.1 v hv)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.noEmptyLifetime] at h
      simp only [Ty.eraseLayout, Ty.noEmptyLifetime]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      simp only [Ty.noEmptyLifetime] at h
      rw [Ty.eraseLayout_variants]
      simp only [Ty.noEmptyLifetime, List.not_mem_nil, false_imp_iff, forall_const, true_and]
      intro υs' hυs' υ' hυ'
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ (h.2 υs h₀ υ hυ)

end BorrowCheck.BC

end
