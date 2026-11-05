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
only there have the same erasure of their layout annotations (`Value.eraseLayout`) and
the same erasure of all their lifetimes, bound ones included (`Value.eraseAllLfts`).
Well-formed such values are layout equivalent (`Value.LayoutEquivalent.of_erase`), hence
interchangeable in every judgement that ignores layout annotations.
-/

namespace BorrowCheck.BC

/-- `τ` with every lifetime erased, the bound ones and the constraints of function
    pointers included. Proof-only. -/
def Value.eraseAllLfts : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Value.eraseAllLfts)
  | .mutBorrow _ τ_p τ_c => .mutBorrow none τ_p.eraseAllLfts τ_c.eraseAllLfts
  | .shrBorrow _ τ => .shrBorrow none τ.eraseAllLfts
  | .mutLoan _ τ => .mutLoan none τ.eraseAllLfts
  | .shrLoan _ τ => .shrLoan none τ.eraseAllLfts
  | .resBorrow _ τ_p _ τ_f => .resBorrow none τ_p.eraseAllLfts none τ_f.eraseAllLfts
  | .resLoan _ τ_p τ_c _ τ_f =>
      .resLoan none τ_p.eraseAllLfts τ_c.eraseAllLfts none τ_f.eraseAllLfts
  | .box τ => .box τ.eraseAllLfts
  | .adt T αs τs => .adt T (αs.map fun _ => none) (τs.map Value.eraseAllLfts)
  | .cons T n τs υs => .cons T n (τs.map Value.eraseAllLfts) (υs.map Value.eraseAllLfts)
  | .bot τ => .bot τ.eraseAllLfts
  | .fnPtr n _ τs τ => .fnPtr n [] (τs.map Value.eraseAllLfts) τ.eraseAllLfts
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseAllLfts τ₁.eraseAllLfts

/-- Erasing every lifetime keeps the shape. -/
theorem Value.shape_eraseAllLfts (τ : Value) : τ.eraseAllLfts.shape = τ.shape := by
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.eraseAllLfts, Value.shape]
  | bot τ ih => simp only [Value.eraseAllLfts, Value.shape, ih]
  | tuple vs ih =>
      simp only [Value.eraseAllLfts, Value.shape, List.map_map, Function.comp_def,
        List.map_congr_left ih]
  | mutBorrow α p c ihp ihc => simp only [Value.eraseAllLfts, Value.shape, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.eraseAllLfts, Value.shape, ih]
  | mutLoan α τ ih => simp only [Value.eraseAllLfts, Value.shape, ih]
  | shrLoan α τ ih => simp only [Value.eraseAllLfts, Value.shape, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Value.eraseAllLfts, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Value.eraseAllLfts, Value.shape, ihp, ihf]
  | box τ ih => simp only [Value.eraseAllLfts, Value.shape, ih]
  | adt T αs vs ih =>
      simp only [Value.eraseAllLfts, Value.shape, List.map_map, Function.comp_def,
        List.map_congr_left ih]
  | cons T n vs ws ihv ihw =>
      simp only [Value.eraseAllLfts, Value.shape, List.map_map, Function.comp_def,
        List.map_congr_left ihv]
  | fnPtr n C vs τ ihv ih =>
      simp only [Value.eraseAllLfts, Value.shape, List.map_map, Function.comp_def,
        List.map_congr_left ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.eraseAllLfts, Value.shape, ih₀]

/-- Erasing every lifetime forgets an opening. -/
theorem Value.eraseAllLfts_openLft (a : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k a).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).eraseAllLfts = τ.eraseAllLfts) →
      ∀ k, (τs.map (Value.openLft k a)).map Value.eraseAllLfts = τs.map Value.eraseAllLfts := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.eraseAllLfts]
  | bot τ ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, ih k]
  | tuple vs ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, hlist vs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.eraseAllLfts, ih k]
  | adt T αs vs ih =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, hlist vs ih k, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, hlist vs ihv k, hlist ws ihw k]
  | fnPtr n C vs τ ihv ih =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, hlist vs ihv (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.eraseAllLfts, ih₀ k, ih₁ k]

@[simp] theorem Value.eraseAllLfts_openBody (a : List (Option Lifetime)) (τ : Value) :
    (τ.openBody a).eraseAllLfts = τ.eraseAllLfts :=
  Value.eraseAllLfts_openLft a τ 0

/-- Erasing every lifetime forgets a closing. -/
theorem Value.eraseAllLfts_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ k, (τ.closeLft k βs).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.closeLft k βs).eraseAllLfts = τ.eraseAllLfts) →
      ∀ k, (τs.map (Value.closeLft k βs)).map Value.eraseAllLfts =
        τs.map Value.eraseAllLfts := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.closeLft, Value.eraseAllLfts]
  | bot τ ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih k]
  | tuple vs ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, hlist vs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih k]
  | adt T αs vs ih =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, hlist vs ih k, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, hlist vs ihv k, hlist ws ihw k]
  | fnPtr n C vs τ ihv ih =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, hlist vs ihv (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.eraseAllLfts, ih₀ k, ih₁ k]

/-- Erasing every lifetime forgets a shift. -/
theorem Value.eraseAllLfts_shiftLft (τ : Value) :
    ∀ c, (τ.shiftLft c).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ c,
      (τ.shiftLft c).eraseAllLfts = τ.eraseAllLfts) →
      ∀ c, (τs.map (Value.shiftLft c)).map Value.eraseAllLfts =
        τs.map Value.eraseAllLfts := by
    intro τs ih c
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ c
  induction τ using Value.induct with
  | lit | var | symbolic => intro c; simp only [Value.shiftLft, Value.eraseAllLfts]
  | bot τ ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih c]
  | tuple vs ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, hlist vs ih c]
  | mutBorrow α p q ihp ihq =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ihp c, ihq c]
  | shrBorrow α τ ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih c]
  | mutLoan α τ ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih c]
  | shrLoan α τ ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih c]
  | resLoan α p q β f ihp ihq ihf =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ihp c, ihq c, ihf c]
  | resBorrow α p β f ihp ihf =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ihp c, ihf c]
  | box τ ih => intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih c]
  | adt T αs vs ih =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, hlist vs ih c, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, hlist vs ihv c, hlist ws ihw c]
  | fnPtr n C vs τ ihv ih =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, hlist vs ihv (c + 1), ih (c + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c; simp only [Value.shiftLft, Value.eraseAllLfts, ih₀ c, ih₁ c]

/-- Erasing every lifetime forgets a map of the free lifetimes. -/
theorem Value.eraseAllLfts_mapOptLifetimes (g : Option Lifetime → Option Lifetime)
    (τ : Value) : (τ.mapOptLifetimes g).eraseAllLfts = τ.eraseAllLfts := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs,
      (τ.mapOptLifetimes g).eraseAllLfts = τ.eraseAllLfts) →
      (τs.map (Value.mapOptLifetimes g)).map Value.eraseAllLfts =
        τs.map Value.eraseAllLfts := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.eraseAllLfts]
  | bot τ ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih]
  | tuple vs ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih]
  | mutLoan α τ ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih]
  | shrLoan α τ ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ihp, ihf]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih]
  | adt T αs vs ih =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, hlist vs ih, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, hlist vs ihv, hlist ws ihw]
  | fnPtr n C vs τ ihv ih =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.eraseAllLfts, ih₀, ih₁]

/-- Erasing every lifetime forgets a renaming. -/
theorem Value.eraseAllLfts_substLifetimes (ρ : Lifetime → Lifetime) (τ : Value) :
    (τ.substLifetimes ρ).eraseAllLfts = τ.eraseAllLfts := by
  rw [Value.substLifetimes_eq_mapOpt, Value.eraseAllLfts_mapOptLifetimes]

/-- The erasure of every lifetime of a declaration instantiation only depends on the
    erasures of the type arguments. -/
theorem Value.eraseAllLfts_substDecl_congr (T_d : TypeDecl) (τ : Value) :
    ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Value),
      τs.map Value.eraseAllLfts = τs'.map Value.eraseAllLfts →
      (τ.substDecl T_d αs τs).eraseAllLfts = (τ.substDecl T_d αs' τs').eraseAllLfts := by
  have hlist : ∀ (vs : List Value), (∀ v ∈ vs, ∀ (αs αs' : List (Option LftVar))
      (τs τs' : List Value), τs.map Value.eraseAllLfts = τs'.map Value.eraseAllLfts →
      (v.substDecl T_d αs τs).eraseAllLfts = (v.substDecl T_d αs' τs').eraseAllLfts) →
      ∀ (αs αs' : List (Option LftVar)) (τs τs' : List Value),
      τs.map Value.eraseAllLfts = τs'.map Value.eraseAllLfts →
      (vs.map (Value.substDecl T_d αs τs)).map Value.eraseAllLfts =
        (vs.map (Value.substDecl T_d αs' τs')).map Value.eraseAllLfts := by
    intro vs ih αs αs' τs τs' h
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs αs' τs τs' h
  induction τ using Value.induct with
  | lit | symbolic => intros; simp only [Value.substDecl, Value.eraseAllLfts]
  | var a =>
      intro αs αs' τs τs' h
      have hg : ∀ o : Option Value, (o.getD (.var a)).eraseAllLfts =
          (o.map Value.eraseAllLfts).getD (.var a) := by
        intro o
        cases o with
        | none => simp only [Option.getD_none, Option.map_none, Value.eraseAllLfts]
        | some v => rfl
      simp only [Value.substDecl, hg, ← TypeDecl.tyArg_map_ext, h]
  | bot τ ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih αs αs' τs τs' h]
  | tuple vs ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, hlist vs ih αs αs' τs τs' h]
  | mutBorrow α p c ihp ihc =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ihp αs αs' τs τs' h, ihc αs αs' τs τs' h]
  | shrBorrow α τ ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih αs αs' τs τs' h]
  | mutLoan α τ ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih αs αs' τs τs' h]
  | shrLoan α τ ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih αs αs' τs τs' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ihp αs αs' τs τs' h,
        ihc αs αs' τs τs' h, ihf αs αs' τs τs' h]
  | resBorrow α p β f ihp ihf =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ihp αs αs' τs τs' h, ihf αs αs' τs τs' h]
  | box τ ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih αs αs' τs τs' h]
  | adt T αs₀ vs ih =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, hlist vs ih αs αs' τs τs' h, List.map_map,
        Function.comp_def]
  | cons T n vs ws ihv ihw =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, hlist vs ihv αs αs' τs τs' h,
        hlist ws ihw αs αs' τs τs' h]
  | fnPtr n C vs τ ihv ih =>
      intro αs αs' τs τs' h
      have hs : (τs.map (Value.shiftLft 0)).map Value.eraseAllLfts =
          (τs'.map (Value.shiftLft 0)).map Value.eraseAllLfts := by
        simp only [List.map_map, Function.comp_def, Value.eraseAllLfts_shiftLft]
        simpa only [List.map_map, Function.comp_def] using h
      simp only [Value.substDecl, Value.eraseAllLfts,
        hlist vs ihv (αs.map (·.map (LftVar.shift 0))) (αs'.map (·.map (LftVar.shift 0))) _ _ hs,
        ih (αs.map (·.map (LftVar.shift 0))) (αs'.map (·.map (LftVar.shift 0))) _ _ hs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs αs' τs τs' h
      simp only [Value.substDecl, Value.eraseAllLfts, ih₀ αs αs' τs τs' h, ih₁ αs αs' τs τs' h]

/-- The erasure of the layout annotations of a declaration instantiation only depends on
    the erasures of the type arguments. -/
theorem Value.eraseLayout_substDecl_congr (T_d : TypeDecl) (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs τs' : List Value),
      τs.map Value.eraseLayout = τs'.map Value.eraseLayout →
      (τ.substDecl T_d αs τs).eraseLayout = (τ.substDecl T_d αs τs').eraseLayout := by
  have hlist : ∀ (vs : List Value), (∀ v ∈ vs, ∀ (αs : List (Option LftVar))
      (τs τs' : List Value), τs.map Value.eraseLayout = τs'.map Value.eraseLayout →
      (v.substDecl T_d αs τs).eraseLayout = (v.substDecl T_d αs τs').eraseLayout) →
      ∀ (αs : List (Option LftVar)) (τs τs' : List Value),
      τs.map Value.eraseLayout = τs'.map Value.eraseLayout →
      (vs.map (Value.substDecl T_d αs τs)).map Value.eraseLayout =
        (vs.map (Value.substDecl T_d αs τs')).map Value.eraseLayout := by
    intro vs ih αs τs τs' h
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs τs τs' h
  induction τ using Value.induct with
  | lit | symbolic => intros; simp only [Value.substDecl, Value.eraseLayout]
  | var a =>
      intro αs τs τs' h
      have hg : ∀ o : Option Value, (o.getD (.var a)).eraseLayout =
          (o.map Value.eraseLayout).getD (.var a) := by
        intro o
        cases o with
        | none => simp only [Option.getD_none, Option.map_none, Value.eraseLayout]
        | some v => rfl
      simp only [Value.substDecl, hg, ← TypeDecl.tyArg_map_ext, h]
  | bot τ ih => intros; simp only [Value.substDecl, Value.eraseLayout]
  | tuple vs ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, hlist vs ih αs τs τs' h]
  | mutBorrow α p c ihp ihc =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h]
  | shrBorrow α τ ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ih αs τs τs' h]
  | mutLoan α τ ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ih αs τs τs' h]
  | shrLoan α τ ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ih αs τs τs' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h,
        ihf αs τs τs' h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ihp αs τs τs' h, ihf αs τs τs' h]
  | box τ ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ih αs τs τs' h]
  | adt T αs₀ vs ih =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, hlist vs ih αs τs τs' h]
  | cons T n vs ws ihv ihw =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, hlist ws ihw αs τs τs' h]
  | fnPtr n C vs τ ihv ih =>
      intro αs τs τs' h
      have hs : (τs.map (Value.shiftLft 0)).map Value.eraseLayout =
          (τs'.map (Value.shiftLft 0)).map Value.eraseLayout := by
        have h' := congrArg (List.map (Value.shiftLft 0)) h
        simp only [List.map_map, Function.comp_def, Value.eraseLayout_shiftLft] at h' ⊢
        exact h'
      simp only [Value.substDecl, Value.eraseLayout,
        hlist vs ihv (αs.map (·.map (LftVar.shift 0))) _ _ hs,
        ih (αs.map (·.map (LftVar.shift 0))) _ _ hs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs τs' h
      simp only [Value.substDecl, Value.eraseLayout, ih₀ αs τs τs' h, ih₁ αs τs τs' h]

/-- Two lists with the same images have the same images elementwise. -/
private theorem map_eq_getElem {f : Value → Value} {xs ys : List Value}
    (h : xs.map f = ys.map f) (i : Nat) (hi : i < xs.length) (hi' : i < ys.length) :
    f xs[i] = f ys[i] := by
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this

/-- Well-formed annotations with the same erasure of every lifetime are compatible. -/
private theorem compat_of_eraseAllLfts {D : DeclCtx} {Δ : TyVarCtx} {a b : Value}
    (ha : a.WellFormedLayout D Δ) (hb : b.WellFormedLayout D Δ)
    (h : a.eraseAllLfts = b.eraseAllLfts) : Compat D a b :=
  Compat.ofShapeRec ha.toL hb.toL (ha.closed _) (hb.closed _) (by
    rw [← Value.shape_eraseAllLfts a, h, Value.shape_eraseAllLfts])

private theorem layoutEquivalent_of_erase_aux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ v w : Value, v.nodes < N → v.WellFormedLayout D Δ → w.WellFormedLayout D Δ →
      w.eraseLayout = v.eraseLayout → w.eraseAllLfts = v.eraseAllLfts →
      Value.LayoutEquivalent D v w := by
  induction N with
  | zero => intro v _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro v w hN hv hw he ha
    have hlt : ∀ {vs : List Value} {i : Nat} (hi : i < vs.length),
        Values.nodes vs < N → vs[i].nodes < N := fun hi h =>
      lt_of_le_of_lt (Values.nodes_getElem_le _ _ hi) h
    cases v with
    | lit l => exact .refl (Value.eraseLayout_eq_lit he).symm
    | var a => exact .refl (Value.eraseLayout_eq_var he).symm
    | symbolic s l => exact .refl (Value.eraseLayout_eq_symbolic he).symm
    | tuple vs =>
        obtain ⟨ws, rfl, hes⟩ := Value.eraseLayout_eq_tuple he
        simp only [Value.eraseAllLfts, Value.tuple.injEq] at ha
        simp only [Value.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        refine .tuple rfl rfl hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
          (Value.WellFormedLayout.tuple_iff.mp hv _ (List.getElem_mem hi))
          (Value.WellFormedLayout.tuple_iff.mp hw _ (List.getElem_mem _))
          (map_eq_getElem hes i _ hi) (map_eq_getElem ha i _ hi))
    | mutBorrow α p c =>
        obtain ⟨p', c', rfl, hp, hc⟩ := Value.eraseLayout_eq_mutBorrow he
        simp only [Value.eraseAllLfts, Value.mutBorrow.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        obtain ⟨-, hvp, hvc, -⟩ := Value.WellFormedLayout.mutBorrow_iff.mp hv
        obtain ⟨-, hwp, hwc, -⟩ := Value.WellFormedLayout.mutBorrow_iff.mp hw
        exact .mutBorrow rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvc hwc hc ha.2)
    | shrBorrow α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_shrBorrow he
        simp only [Value.eraseAllLfts, Value.shrBorrow.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        exact .shrBorrow rfl rfl (ih _ _ (by omega) (Value.WellFormedLayout.shrBorrow_iff.mp hv).1
          (Value.WellFormedLayout.shrBorrow_iff.mp hw).1 hτ ha)
    | mutLoan α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_mutLoan he
        simp only [Value.eraseAllLfts, Value.mutLoan.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        exact .mutLoan rfl rfl (ih _ _ (by omega) (Value.WellFormedLayout.mutLoan_iff.mp hv).1
          (Value.WellFormedLayout.mutLoan_iff.mp hw).1 hτ ha)
    | shrLoan α τ =>
        obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_shrLoan he
        simp only [Value.eraseAllLfts, Value.shrLoan.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        exact .shrLoan rfl rfl (ih _ _ (by omega) (Value.WellFormedLayout.shrLoan_iff.mp hv).1
          (Value.WellFormedLayout.shrLoan_iff.mp hw).1 hτ ha)
    | box τ =>
        obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_box he
        simp only [Value.eraseAllLfts, Value.box.injEq] at ha
        simp only [Value.nodes] at hN
        exact .box rfl rfl (ih _ _ (by omega) (Value.WellFormedLayout.box_iff.mp hv)
          (Value.WellFormedLayout.box_iff.mp hw) hτ ha)
    | resBorrow α p β f =>
        obtain ⟨p', f', rfl, hp, hf⟩ := Value.eraseLayout_eq_resBorrow he
        simp only [Value.eraseAllLfts, Value.resBorrow.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        obtain ⟨-, hvp, hvf, -⟩ := Value.WellFormedLayout.resBorrow_iff.mp hv
        obtain ⟨-, hwp, hwf, -⟩ := Value.WellFormedLayout.resBorrow_iff.mp hw
        exact .resBorrow rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvf hwf hf ha.2)
    | resLoan α p c β f =>
        obtain ⟨p', c', f', rfl, hp, hc, hf⟩ := Value.eraseLayout_eq_resLoan he
        simp only [Value.eraseAllLfts, Value.resLoan.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        obtain ⟨-, -, hvp, hvc, hvf, -⟩ := Value.WellFormedLayout.resLoan_iff.mp hv
        obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Value.WellFormedLayout.resLoan_iff.mp hw
        exact .resLoan rfl rfl (ih _ _ (by omega) hvp hwp hp ha.1)
          (ih _ _ (by omega) hvc hwc hc ha.2.1) (ih _ _ (by omega) hvf hwf hf ha.2.2)
    | adt T αs vs =>
        obtain ⟨ws, rfl, hes⟩ := Value.eraseLayout_eq_adt he
        simp only [Value.eraseAllLfts, Value.adt.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        obtain ⟨⟨T_d, hT, -, -⟩, hvs, -⟩ := Value.WellFormedLayout.adt_iff.mp hv
        obtain ⟨-, hws, -⟩ := Value.WellFormedLayout.adt_iff.mp hw
        exact .adt rfl rfl hT hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
          (hvs _ (List.getElem_mem hi)) (hws _ (List.getElem_mem _))
          (map_eq_getElem hes i _ hi) (map_eq_getElem ha i _ hi))
    | cons T n ts us =>
        obtain ⟨ts', us', rfl, hes⟩ := Value.eraseLayout_eq_cons he
        simp only [Value.eraseAllLfts, Value.cons.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        have hlenτ : ts'.length = ts.length := by simpa using congrArg List.length ha.1
        obtain ⟨hvts, -, hvus⟩ := Value.WellFormedLayout.cons_iff.mp hv
        obtain ⟨hwts, -, hwus⟩ := Value.WellFormedLayout.cons_iff.mp hw
        exact .cons rfl rfl hlenτ.symm
          (fun i hi => compat_of_eraseAllLfts (hvts _ (List.getElem_mem hi))
            (hwts _ (List.getElem_mem _)) (map_eq_getElem ha.1 i _ hi).symm)
          hlen.symm (fun i hi => ih _ _ (hlt hi (by omega))
            (hvus _ (List.getElem_mem hi)) (hwus _ (List.getElem_mem _))
            (map_eq_getElem hes i _ hi) (map_eq_getElem ha.2 i _ hi))
    | bot a =>
        obtain ⟨a', rfl⟩ := Value.eraseLayout_eq_bot he
        simp only [Value.eraseAllLfts, Value.bot.injEq] at ha
        exact .bot rfl rfl (compat_of_eraseAllLfts (Value.WellFormedLayout.bot_iff.mp hv)
          (Value.WellFormedLayout.bot_iff.mp hw) ha.symm)
    | fnPtr n C ts t =>
        obtain ⟨ts', t', rfl, hes, het⟩ := Value.eraseLayout_eq_fnPtr he
        simp only [Value.eraseAllLfts, Value.fnPtr.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        have hlen := List.length_eq_of_map_eraseLayout hes
        refine .fnPtr rfl rfl hlen.symm (fun γs hγ i hi => ?_) (fun γs hγ => ?_)
        · obtain ⟨-, hvts, -⟩ := Value.WellFormedLayout.fnPtr_at hD hv hγ
          obtain ⟨-, hwts, -⟩ := Value.WellFormedLayout.fnPtr_at hD hw hγ
          refine ih _ _ (by rw [Value.nodes_openBody]; exact hlt hi (by omega))
            (hvts _ (List.getElem_mem hi)) (hwts _ (List.getElem_mem _))
            (Value.eraseLayout_openBody_congr _ (map_eq_getElem hes i _ hi)) ?_
          rw [Value.eraseAllLfts_openBody, Value.eraseAllLfts_openBody]
          exact map_eq_getElem ha.1 i _ hi
        · obtain ⟨-, -, hvt⟩ := Value.WellFormedLayout.fnPtr_at hD hv hγ
          obtain ⟨-, -, hwt⟩ := Value.WellFormedLayout.fnPtr_at hD hw hγ
          refine ih _ _ (by rw [Value.nodes_openBody]; omega) hvt hwt
            (Value.eraseLayout_openBody_congr _ het) ?_
          rw [Value.eraseAllLfts_openBody, Value.eraseAllLfts_openBody]
          exact ha.2
    | ifThenElse s τ₀ τ₁ =>
        obtain ⟨τ₀', τ₁', rfl, h₀, h₁⟩ := Value.eraseLayout_eq_ifThenElse he
        simp only [Value.eraseAllLfts, Value.ifThenElse.injEq, true_and] at ha
        simp only [Value.nodes] at hN
        obtain ⟨-, hv₀, hv₁⟩ := Value.WellFormedLayout.ifThenElse_iff.mp hv
        obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormedLayout.ifThenElse_iff.mp hw
        exact .ifThenElse rfl rfl (ih _ _ (by omega) hv₀ hw₀ h₀ ha.1)
          (ih _ _ (by omega) hv₁ hw₁ h₁ ha.2)

/-- **Values differing only in the lifetimes of their layout annotations are layout
    equivalent**: well-formed values with the same erasure of their layout annotations
    and the same erasure of every lifetime. -/
theorem Value.LayoutEquivalent.of_erase {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {v w : Value} (hv : v.WellFormedLayout D Δ) (hw : w.WellFormedLayout D Δ)
    (he : v.eraseLayout = w.eraseLayout) (ha : v.eraseAllLfts = w.eraseAllLfts) :
    Value.LayoutEquivalent D v w :=
  layoutEquivalent_of_erase_aux hD _ v w (Nat.lt_succ_self _) hv hw he.symm ha.symm

/-- Declaration substitution commutes with erasing the layout annotations, up to
    erasure. -/
theorem Value.eraseLayout_substDecl_eraseLayout (T_d : TypeDecl) (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value),
      (τ.eraseLayout.substDecl T_d αs τs).eraseLayout =
        (τ.substDecl T_d αs τs).eraseLayout := by
  have hlist : ∀ (vs : List Value), (∀ v ∈ vs, ∀ αs τs,
      (v.eraseLayout.substDecl T_d αs τs).eraseLayout =
        (v.substDecl T_d αs τs).eraseLayout) → ∀ αs τs,
      ((vs.map Value.eraseLayout).map (Value.substDecl T_d αs τs)).map Value.eraseLayout =
        (vs.map (Value.substDecl T_d αs τs)).map Value.eraseLayout := by
    intro vs ih αs τs
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv αs τs
  induction τ using Value.induct with
  | lit | var | symbolic => intro αs τs; simp only [Value.eraseLayout]
  | bot τ _ => intro αs τs; simp only [Value.eraseLayout, Value.substDecl, List.map_nil]
  | tuple vs ih =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, hlist vs ih αs τs]
  | mutBorrow α p c ihp ihc =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ihp αs τs, ihc αs τs]
  | shrBorrow α τ ih =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ih αs τs]
  | mutLoan α τ ih =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ih αs τs]
  | shrLoan α τ ih =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ih αs τs]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs
      simp only [Value.eraseLayout, Value.substDecl, ihp αs τs, ihc αs τs, ihf αs τs]
  | resBorrow α p β f ihp ihf =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ihp αs τs, ihf αs τs]
  | box τ ih => intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ih αs τs]
  | adt T βs vs ih =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, hlist vs ih αs τs]
  | cons T n vs ws _ ihw =>
      intro αs τs
      simp only [Value.eraseLayout, Value.substDecl, List.map_nil, hlist ws ihw αs τs]
  | fnPtr n C vs τ ihv ih =>
      intro αs τs
      simp only [Value.eraseLayout, Value.substDecl, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs; simp only [Value.eraseLayout, Value.substDecl, ih₀ αs τs, ih₁ αs τs]

/-- Erasing the layout annotations commutes with a map of the free lifetimes. -/
theorem Value.eraseLayout_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Value) :
    (τ.mapOptLifetimes g).eraseLayout = τ.eraseLayout.mapOptLifetimes g := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs,
      (τ.mapOptLifetimes g).eraseLayout = τ.eraseLayout.mapOptLifetimes g) →
      (τs.map (Value.mapOptLifetimes g)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.mapOptLifetimes g) := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.eraseLayout]
  | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.eraseLayout, List.map_nil]
  | tuple vs ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, hlist vs ih]
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.eraseLayout, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, ih]
  | mutLoan α τ ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, ih]
  | shrLoan α τ ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.eraseLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.eraseLayout, ihp, ihf]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, ih]
  | adt T αs vs ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, hlist vs ih]
  | cons T n vs ws ihv ihw =>
      simp only [Value.mapOptLifetimes, Value.eraseLayout, hlist ws ihw, List.map_nil]
  | fnPtr n C vs τ ihv ih => simp only [Value.mapOptLifetimes, Value.eraseLayout, hlist vs ihv, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.eraseLayout, ih₀, ih₁]

/-- Erasing the layout annotations introduces no `∅`. -/
theorem Value.noEmptyLifetime_eraseLayout (τ : Value) (h : τ.noEmptyLifetime) :
    τ.eraseLayout.noEmptyLifetime := by
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.eraseLayout, Value.noEmptyLifetime]
  | bot τ _ =>
      simp only [Value.eraseLayout, Value.noEmptyLifetime, List.not_mem_nil, false_imp_iff,
        forall_const]
  | tuple vs ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv (h v hv)
  | mutBorrow α p c ihp ihc =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ih h
  | adt T αs vs ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime, List.mem_map]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv (h.2 v hv)
  | cons T n vs ws _ ihw =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime, List.mem_map, List.not_mem_nil,
        false_imp_iff, forall_const, true_and]
      rintro _ ⟨w, hw, rfl⟩
      exact ihw w hw (h.2 w hw)
  | fnPtr n C vs τ ihv ih =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime, List.mem_map]
      refine ⟨h.1, ?_, ih h.2.2⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ihv v hv (h.2.1 v hv)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.noEmptyLifetime] at h
      simp only [Value.eraseLayout, Value.noEmptyLifetime]
      exact ⟨ih₀ h.1, ih₁ h.2⟩

end BorrowCheck.BC

end
