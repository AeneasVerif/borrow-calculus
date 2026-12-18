/-
  BorrowCheck.BC.Proofs.HR.ReorgLCv — local closedness outside the layout
  annotations (`Ty.LCv`) is preserved by lifetime ending and lifetime
  renaming.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.ExpandFn
public import BorrowCheck.BC.Proofs.VariantsPointwise

@[expose] public section

namespace BorrowCheck.BC

theorem LftVar.LC_map_rename {A : List Nat} {σ : Lifetime → Lifetime}
    {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.ClosedIn A (α.map (LftVar.rename σ)) := by
  rcases α with _ | ⟨α | b⟩
  · trivial
  · trivial
  · exact h

private theorem lcv_get {A : List Nat} {τs : List Ty} (h : Tys.LCv A τs)
    {i : Nat} (hi : i < τs.length) : τs[i].LCv A :=
  Tys.LCv_iff.mp h _ (List.getElem_mem hi)

private theorem lcv_of_get {A : List Nat} {τs τs' : List Ty}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs'[i].LCv A) : Tys.LCv A τs' := by
  refine Tys.LCv_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact h i (by omega)

private theorem lcvV_map {A : List Nat} {f : Ty → Ty} {V : List (Option (List Ty))}
    (hf : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.LCv A → (f υ).LCv A) (h : Variants.LCv A V) :
    Variants.LCv A (V.map (Option.map (List.map f))) :=
  Variants.LCv_iff.mpr (Variants.forall_map_optMap_of hf (Variants.LCv_iff.mp h))

/-- Opening keeps a lifetime closed under the same binders. -/
theorem LftVar.closedIn_bind_openLft {B : List Nat} {x : Option LftVar} (h : LftVar.ClosedIn B x)
    (k : Nat) (bs : List (Option Lifetime)) : LftVar.ClosedIn B (x.bind (LftVar.open bs k)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [Option.bind_some, LftVar.open]
    by_cases hd : d = k
    · rw [ite_eq_left hd]
      cases hb : bs[i]? with
      | none => exact h
      | some β =>
          cases β with
          | none => trivial
          | some β => trivial
    · rw [ite_eq_right hd]; exact h

theorem LftVar.closedIn_map_closeLft {B : List Nat} {x : Option LftVar} (h : LftVar.ClosedIn B x)
    {k : Nat} {βs : List Lifetime} (hk : B[k]? = some βs.length) :
    LftVar.ClosedIn B (x.map (LftVar.close βs k)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · simp only [Option.map_some, LftVar.close]
    cases hi : βs.idxOf? γ with
    | none => trivial
    | some i =>
        obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.mp hi
        obtain ⟨hkB, hBk⟩ := List.getElem?_eq_some_iff.mp hk
        exact ⟨hkB, by rw [hBk]; exact hlt⟩
  · exact h

theorem Ty.LCv_openLft_any (τ : Ty) :
    ∀ (B : List Nat) (k : Nat) (bs : List (Option Lifetime)), τ.LCv B →
      (τ.open bs k).LCv B := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ (B : List Nat) (k : Nat)
      (bs : List (Option Lifetime)), τ.LCv B → (τ.open bs k).LCv B) →
      ∀ (B : List Nat) (k : Nat) (bs : List (Option Lifetime)), Tys.LCv B τs →
        Tys.LCv B (τs.map (Ty.open bs k)) := by
    intro τs ih B k bs h
    rw [Tys.LCv_iff] at h ⊢
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ih u hu B k bs (h u hu)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B k bs _; simp only [Ty.open, Ty.LCv]
  | bot v _ => intro B k bs _; simp only [Ty.open, Ty.LCv]
  | tuple vs ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact hlist vs ih B k bs h
  | mutBorrow α p c ihp ihc =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1, ihc B k bs h.2.2⟩
  | shrBorrow α v ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | mutLoan α v ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | shrLoan α v ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ih B k bs h.2⟩
  | resBorrow α p β f ihp ihf =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1,
        LftVar.closedIn_bind_openLft h.2.2.1 k bs, ihf B k bs h.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_bind_openLft h.1 k bs, ihp B k bs h.2.1, ihc B k bs h.2.2.1,
        LftVar.closedIn_bind_openLft h.2.2.2.1 k bs, ihf B k bs h.2.2.2.2⟩
  | box v ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ih B k bs h
  | adt T αs vs ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv, List.mem_map] at h ⊢
      refine ⟨?_, hlist vs ih B k bs h.2⟩
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.closedIn_bind_openLft (h.1 a ha) k bs
  | cons T n ts vs _ ihv =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact hlist vs ihv B k bs h
  | fnPtr n C τs τ ihs ih =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv, LftVarConstraint.open, List.mem_map] at h ⊢
      refine ⟨?_, hlist τs ihs (n :: B) (k + 1) bs h.2.1, ih (n :: B) (k + 1) bs h.2.2⟩
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.closedIn_bind_openLft (h.1 c hc).1 (k + 1) bs,
        LftVar.closedIn_bind_openLft (h.1 c hc).2 (k + 1) bs⟩
  | ifThenElse s a b iha ihb =>
      intro B k bs h
      simp only [Ty.open, Ty.LCv] at h ⊢
      exact ⟨iha B k bs h.1, ihb B k bs h.2⟩
  | variants T τs V _ ihV =>
      intro B k bs h
      rw [Ty.open_variants]
      simp only [Ty.LCv] at h ⊢
      exact lcvV_map (fun υs hυs υ hυ => ihV υs hυs υ hυ B k bs) h

theorem Ty.LCv_closeLft_any (βs : List Lifetime) (τ : Ty) :
    ∀ (B : List Nat) (k : Nat), B[k]? = some βs.length → τ.LCv B →
      (τ.close βs k).LCv B := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ (B : List Nat) (k : Nat),
      B[k]? = some βs.length → τ.LCv B → (τ.close βs k).LCv B) →
      ∀ (B : List Nat) (k : Nat), B[k]? = some βs.length → Tys.LCv B τs →
        Tys.LCv B (τs.map (Ty.close βs k)) := by
    intro τs ih B k hk h
    rw [Tys.LCv_iff] at h ⊢
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ih u hu B k hk (h u hu)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B k _ _; simp only [Ty.close, Ty.LCv]
  | bot v _ => intro B k _ _; simp only [Ty.close, Ty.LCv]
  | tuple vs ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact hlist vs ih B k hk h
  | mutBorrow α p c ihp ihc =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1, ihc B k hk h.2.2⟩
  | shrBorrow α v ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | mutLoan α v ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | shrLoan α v ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ih B k hk h.2⟩
  | resBorrow α p β f ihp ihf =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1,
        LftVar.closedIn_map_closeLft h.2.2.1 hk, ihf B k hk h.2.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨LftVar.closedIn_map_closeLft h.1 hk, ihp B k hk h.2.1, ihc B k hk h.2.2.1,
        LftVar.closedIn_map_closeLft h.2.2.2.1 hk, ihf B k hk h.2.2.2.2⟩
  | box v ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ih B k hk h
  | adt T αs vs ih =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv, List.mem_map] at h ⊢
      refine ⟨?_, hlist vs ih B k hk h.2⟩
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.closedIn_map_closeLft (h.1 a ha) hk
  | cons T n ts vs _ ihv =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact hlist vs ihv B k hk h
  | fnPtr n C τs τ ihs ih =>
      intro B k hk h
      have hk' : (n :: B)[k + 1]? = some βs.length := by simpa using hk
      simp only [Ty.close, Ty.LCv, LftVarConstraint.close, List.mem_map] at h ⊢
      refine ⟨?_, hlist τs ihs (n :: B) (k + 1) hk' h.2.1, ih (n :: B) (k + 1) hk' h.2.2⟩
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.closedIn_map_closeLft (h.1 c hc).1 hk',
        LftVar.closedIn_map_closeLft (h.1 c hc).2 hk'⟩
  | ifThenElse s a b iha ihb =>
      intro B k hk h
      simp only [Ty.close, Ty.LCv] at h ⊢
      exact ⟨iha B k hk h.1, ihb B k hk h.2⟩
  | variants T τs V _ ihV =>
      intro B k hk h
      rw [Ty.close_variants]
      simp only [Ty.LCv] at h ⊢
      exact lcvV_map (fun υs hυs υ hυ => ihV υs hυs υ hυ B k hk) h

/-- Ending lifetimes keeps a value locally closed outside its layout
    annotations. -/
theorem Ty.EndLifetimes.LCv {D : DeclCtx} {Γ : LftCtx} :
    ∀ {τ τ' : Ty} {A : List Nat}, τ.EndLifetimes D Γ τ' → τ.LCv A → τ'.LCv A := by
  intro τ τ' A hend hlc
  induction hend generalizing A with
  | symbolic he he' => subst_vars; trivial
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst_vars
      exact ⟨ih₀ hlc.1, ih₁ hlc.2⟩
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars
      exact ⟨LftVar.closedIn_bind_free _ _, ihp hlc.2.1, ihc hlc.2.2.1,
        LftVar.closedIn_bind_free _ _, ihf hlc.2.2.2.2⟩
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst_vars
      exact ⟨LftVar.closedIn_bind_free _ _, ihp hlc.2.1,
        LftVar.closedIn_bind_free _ _, ihf hlc.2.2.2⟩
  | lit hτ hτ' => subst_vars; trivial
  | var hτ hτ' => subst_vars; trivial
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      exact lcv_of_get hlen fun i hi => ih i hi (lcv_get hlc hi)
  | mutBorrowDead hτ hτ' hmem hp hc ihp ihc =>
      subst_vars
      exact ⟨trivial, ihp hlc.2.1, ihc hlc.2.2⟩
  | mutBorrowLive hτ hτ' hnot hp hc ihp ihc =>
      subst_vars
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2⟩
  | shrBorrowDead hτ hτ' hmem hinner ih
  | mutLoanDead hτ hτ' hmem hinner ih
  | shrLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      exact ⟨trivial, ih hlc.2⟩
  | shrBorrowLive hτ hτ' hnot hinner ih
  | mutLoanLive hτ hτ' hnot hinner ih
  | shrLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      exact ⟨hlc.1, ih hlc.2⟩
  | box hτ hτ' hinner ih =>
      subst_vars
      exact ih hlc
  | @adt _ _ _ _ αs αs' τs τs' hτ hτ' hlenα hα hlen hends ih =>
      subst_vars
      refine ⟨fun α hαm => ?_, lcv_of_get hlen fun j hj => ih j hj (lcv_get hlc.2 hj)⟩
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hαm
      exact LftVar.closedIn_ofOpt _ _
  | cons hτ hτ' hlenτ hcompat hlenυ hendsυ ihυ =>
      subst_vars
      exact lcv_of_get hlenυ fun k hk => ihυ k hk (lcv_get hlc hk)
  | bot hτ hτ' _ => subst_vars; trivial
  | variants he he' _ _ _ hnone hlenυ _ ih =>
      subst_vars
      exact Variants.LCv_iff.mpr (Variants.forall_of_pointwise hnone hlenυ
        (fun n υs υs' hn k hk hk' h => ih n υs υs' hn k hk hk' h) (Variants.LCv_iff.mp hlc))
  | @fnPtr Γ₀ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he₀ he₁ hfr hΓ' hlen hlen' _ hcl _ hcl₀ _ hC
      ihs ih =>
      subst he₀; subst he₁; subst hC
      simp only [Ty.LCv] at hlc ⊢
      have hk : (n :: A)[0]? = some βs.length := by simp [hfr.1]
      refine ⟨?_, lcv_of_get hlen' fun k hk' => ?_, ?_⟩
      · intro c hc
        simp only [LftOptConstraint.close,
          LftVarConstraint.close, List.map_map, List.mem_map, Function.comp_apply] at hc
        obtain ⟨c₀, -, rfl⟩ := hc
        exact ⟨LftVar.closedIn_map_closeLft (LftVar.closedIn_ofOpt _ _) hk,
          LftVar.closedIn_map_closeLft (LftVar.closedIn_ofOpt _ _) hk⟩
      · rw [hcl k hk']
        exact Ty.LCv_closeLft_any βs _ (n :: A) 0 hk
          (ihs k hk' (Ty.LCv_openLft_any _ (n :: A) 0 _ (lcv_get hlc.2.1 hk')))
      · rw [hcl₀]
        exact Ty.LCv_closeLft_any βs _ (n :: A) 0 hk
          (ih (Ty.LCv_openLft_any _ (n :: A) 0 _ hlc.2.2))

/-- Renaming the free lifetimes keeps a value locally closed outside its layout
    annotations. -/
theorem Ty.LCv_substLifetimes' (σ : Lifetime → Lifetime) (τ : Ty) :
    ∀ (A : List Nat), τ.LCv A → (τ.substLifetimes σ).LCv A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → (τ.substLifetimes σ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.LCv A τs →
      Tys.LCv A (τs.map (Ty.substLifetimes σ)))
    (motive_3 := fun V => ∀ (A : List Nat), Variants.LCv A V →
      Variants.LCv A (V.map (Option.map (List.map (Ty.substLifetimes σ)))))
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.LCv A υs? →
      OptTys.LCv A (υs?.map (List.map (Ty.substLifetimes σ))))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.substLifetimes, Ty.LCv]
  case tuple => intro τs ih A h; simp only [Ty.substLifetimes, Ty.LCv] at h ⊢; exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ih A h.2⟩
  case box => intro τ ih A h; simp only [Ty.substLifetimes, Ty.LCv] at h ⊢; exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, LftVar.LC_map_rename h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_rename h.1, ihp A h.2.1, ihq A h.2.2.1, LftVar.LC_map_rename h.2.2.2.1,
      ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    refine ⟨fun α hα => ?_, ih A h.2⟩
    obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
    exact LftVar.LC_map_rename (h.1 α₀ hα₀)
  case cons => intro T m τs υs _ ihυ A h; simp only [Ty.substLifetimes, Ty.LCv] at h ⊢; exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.substLifetimes, Ty.LCv] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact ⟨LftVar.LC_map_rename (h.1 c₀ hc₀).1, LftVar.LC_map_rename (h.1 c₀ hc₀).2⟩
  case ifThenElse => intro s τ₀ τ₁ ih₀ ih₁ A h; simp only [Ty.substLifetimes, Ty.LCv] at h ⊢; exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    rw [Ty.substLifetimes_variants]
    simp only [Ty.LCv] at h ⊢
    exact ihV A h
  case nil => intros; trivial
  case cons => intro τ τs ih ihs A h; exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons => intro υs? V h₀ h A hc; exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some => intro υs ih A hc; exact ih A hc

theorem Ty.LCv_substLifetimes (σ : Lifetime → Lifetime) {τ : Ty} {A : List Nat}
    (h : τ.LCv A) : (τ.substLifetimes σ).LCv A :=
  Ty.LCv_substLifetimes' σ τ A h

/-- Expanding a symbol preserves local closedness outside the layout
    annotations. -/
theorem Ty.LCv_expand' (gs : SymbolicId) (gb : Bool) (v : Ty) :
    ∀ (A : List Nat), v.LCv A → (v.expandFn gs gb).LCv A := by
  apply Ty.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.LCv A → (v.expandFn gs gb).LCv A)
    (motive_2 := fun vs => ∀ (A : List Nat), Tys.LCv A vs →
      Tys.LCv A (vs.map (Ty.expandFn gs gb)))
    (motive_3 := fun V => ∀ (A : List Nat), Variants.LCv A V →
      Variants.LCv A (V.map (Option.map (List.map (Ty.expandFn gs gb)))))
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.LCv A υs? →
      OptTys.LCv A (υs?.map (List.map (Ty.expandFn gs gb))))
    (t := v)
  case lit | var | symbolic | bot =>
    intros
    simp only [Ty.expandFn, Ty.LCv]
  case tuple =>
    intro vs ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ih _ h
  case adt =>
    intro T αs vs ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs _ ihv A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ihv _ h
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Ty.LCv] at h
    rw [Ty.expandFn, Ty.LCv]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Ty.LCv] at h
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihb _ h.2
      | true => simpa only [Ty.expandFn, ↓reduceIte] using iha _ h.1
    · simp only [Ty.expandFn, hs, ↓reduceIte, Ty.LCv]
      exact ⟨iha _ h.1, ihb _ h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    rw [Ty.expandFn_variants]
    simp only [Ty.LCv] at h ⊢
    exact ihV A h
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Tys.LCv] at h
    rw [List.map_cons, Tys.LCv]
    exact ⟨ih _ h.1, iht _ h.2⟩
  case nil => intros; trivial
  case cons => intro υs? V h₀ h A hc; exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some => intro υs ih A hc; exact ih A hc

theorem Ty.LCv.expandFn (gs : SymbolicId) (gb : Bool) {A : List Nat} {v : Ty}
    (hv : v.LCv A) : (v.expandFn gs gb).LCv A :=
  Ty.LCv_expand' gs gb v A hv

end BorrowCheck.BC

end
