module

public import BorrowCheck.BL.Spec.SoundPort
public import BorrowCheck.BL.Spec.NomUnfold

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The fields of the `adt` family that need one unfolding of the nominal node: `consAdt`, `adtStruct`,
    `ForgettableLaws.struct`. Exact given an invariant: `D` well formed, the unfolding reads `D`'s declarations
    (`AdtsDecls D`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type}

section Generic
variable {W K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W} {σs τs : List (Share A K B)} {t : B}

theorem con_leR_variant {n : Nat} {alts : List (Nat × List (Share A K B))} (ha : (n, τs) ∈ alts)
    (h : List.Forall₂ (fun σ τ => w ⊩ σ ≤ʳ τ) σs τs) : w ⊩ .con t n σs ≤ʳ .variant t alts := by
  refine leR_iff.2 fun _ hv => .inr ?_
  cases alts with
  | nil => simp at ha
  | cons x xs =>
    simp only [Share.hdR, Head.MatchS, List.mem_singleton, forall_eq, true_and]
    exact ⟨_, ha, rfl, forall₂_imp_mem h fun _ _ _ _ g => leR_mono g hv⟩

end Generic

variable {W : Type} [Worlds W A] {ι : Interp A} {w : W} {D : DeclCtx} {Δ : TyVarCtx}

theorem mem_instAlts {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    (hn : n < T_d.constructors.length) :
    (n, (T_d.ctor n).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) ∈ instAlts ι T_d αs τs := by
  unfold instAlts
  refine List.mem_iff_getElem.2 ⟨n, by simpa using hn, ?_⟩
  simp [List.getElem_mapIdx, TypeDecl.ctor, List.getElem?_eq_getElem hn]

theorem instAlts_struct {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (h1 : T_d.constructors.length = 1) :
    instAlts ι T_d αs τs = [(0, (T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))] := by
  unfold instAlts
  obtain ⟨C, hC⟩ : ∃ C, T_d.constructors = [C] := List.length_eq_one_iff.1 h1
  simp [hC, TypeDecl.ctor]

theorem shapes_ofI {τs τs' : List Ty} (hlen : τs.length = τs'.length) {P : Nat → Prop}
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) : τs.map ι.shapeOf = τs'.map ι.shapeOf := by
  have hs := shapes_eq hlen fun j hj => (hc j hj).toShape
  have := congrArg (List.map (shapeSubst ι.args.shp)) hs
  simp only [List.map_map] at this
  exact this

theorem forall₂_fields {υs : List Ty} {fs : List Field} {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop}
    {g : Ty → Share A BCLeaf Shape} (hlen : υs.length = fs.length)
    (h : ∀ k (hk : k < υs.length), R (shareIn ι υs[k]) (g fs[k].type)) :
    List.Forall₂ R (υs.map (shareIn ι)) ((fs.map Field.type).map g) :=
  forall₂_of_getElem (by simpa using hlen) fun i h₁ h₂ => by simpa using h i (by simpa using h₁)

theorem forall₂_fields' {υs : List Ty} {fs : List Field} {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop}
    {g : Ty → Share A BCLeaf Shape} (hlen : υs.length = fs.length)
    (h : ∀ k (hk : k < υs.length), R (g fs[k].type) (shareIn ι υs[k])) :
    List.Forall₂ R ((fs.map Field.type).map g) (υs.map (shareIn ι)) :=
  forall₂_of_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by simpa using h i (by simpa using h₂)

theorem allZero_of_struct {T_d : TypeDecl} (h1 : T_d.constructors.length = 1) (hex0 : T_d.ctorExists 0 = []) :
    ∀ C ∈ T_d.constructors, C.exists = [] := by
  intro C hC
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
  have hk0 : k = 0 := by omega
  subst hk0
  simpa [TypeDecl.ctorExists, TypeDecl.ctor, List.getElem?_eq_getElem hk] using hex0

theorem variant_le_nom0 {K B : Type} [Leaf K B] [LeafLe W K] {t : B} {kc : K} {ats : List A}
    {σs : List (Share A K B)} {alts : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ alt ∈ Leaf.unfoldEx t kc ats σs, ∃ h0 : alt.exCount = 0, a.1 = alt.tag ∧ a.2 = alt.inst0 h0) :
    w ⊩ .variant t alts ≤ .nom t kc ats σs := by
  refine le_iff.2 fun v _ => ⟨?_, ?_, ?_⟩
  · cases alts with
    | nil => rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd]; rfl
    | cons x xs =>
      obtain ⟨alt0, halt0, -⟩ := h x List.mem_cons_self
      have hne : Leaf.unfoldEx t kc ats σs ≠ [] := List.ne_nil_of_mem halt0
      simp only [Share.hd]
      cases e : Leaf.unfoldEx t kc ats σs with
      | nil => exact absurd e hne
      | cons y ys =>
        simp only [Head.ofNomAlts]
        split_ifs with hz
        · refine (Head.match_variant' rfl).2 ⟨x :: xs, rfl, fun a ha => ?_⟩
          obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
          exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
            e1, e2 ▸ List.forall₂_same.2 fun _ _ => le_refl _ _⟩
        · refine (Head.match_nom' rfl).2 (.inr (.inl ⟨x :: xs, rfl, fun a ha => ?_⟩))
          obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
          exact ⟨alt, e ▸ halt, e1, h0, e2 ▸ List.forall₂_same.2 fun _ _ => le_refl _ _⟩
  · cases alts with
    | nil => exact .inr (Head.matchS_absurd_left.2 (by rw [Share.layout_hdR]; rfl))
    | cons x xs =>
      obtain ⟨alt0, halt0, -⟩ := h x List.mem_cons_self
      have hne : Leaf.unfoldEx t kc ats σs ≠ [] := List.ne_nil_of_mem halt0
      simp only [Share.hdR]
      cases e : Leaf.unfoldEx t kc ats σs with
      | nil => exact absurd e hne
      | cons y ys =>
        simp only [Head.ofNomAlts]
        split_ifs with hz
        · refine .inr ⟨rfl, fun a ha => ?_⟩
          obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
          exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, e ▸ halt, h0, rfl⟩,
            e1, e2 ▸ List.forall₂_same.2 fun _ _ => leR_refl _ _⟩
        · refine .inr ⟨rfl, fun a ha => ?_⟩
          obtain ⟨alt, halt, h0, e1, e2⟩ := h a ha
          exact ⟨alt, e ▸ halt, e1, h0, e2 ▸ List.forall₂_same.2 fun _ _ => leR_refl _ _⟩
  · rintro ⟨g, o⟩ ho
    cases ho with
    | @variant _ _ _ _ j τ _ _ ha hj hd =>
      obtain ⟨alt, halt, h0, e1, e2⟩ := h _ ha
      simp only at e1 e2
      subst e1 e2
      refine Chain.of_mem (le_refl v) ?_
      have hj' : (alt.inst fun i => (h0 ▸ i).elim0)[j]? = some τ := by rwa [NomAlt.inst_zero h0]
      exact Share.duesUnder_nom halt hj' (Share.duesUnder_self hd)

/-- Fold a zero-existential constructor into its ADT (works even for mixed enums). -/
theorem con_le_shareIn_adt0 [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    (hn : n < T_d.constructors.length) (hlenτ : τs.length = T_d.typeVars.length)
    (hex0 : T_d.ctorExists n = []) :
    w ⊩ .con (.adt T (τs.map ι.shapeOf)) n
        ((T_d.ctor n).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) ≤
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  rw [shareIn_adt', Share.con]
  refine variant_le_nom0 fun a ha => ?_
  rw [List.mem_singleton] at ha; subst ha
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hn hlenτ hex0
  exact ⟨alt, halt, h0, htag.symm, hinst.symm⟩

/-- Subset of `instAlts` restricted to the variants present in `V`. -/
def instAltsOf (ι : Interp A) (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty)
    (V : List (Option (List Ty))) : List (Nat × List (Share A BCLeaf Shape)) :=
  (instAlts ι T_d αs τs).filter fun a => (Variants.lookup V a.1).isSome

theorem mem_instAltsOf {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (hn : n < T_d.constructors.length) (hlu : Variants.lookup V n = some υs) :
    (n, (T_d.ctor n).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) ∈
      instAltsOf ι T_d αs τs V :=
  List.mem_filter.2 ⟨mem_instAlts hn, by simp [hlu]⟩

/-- Fold a set of zero-existential variants into its ADT (works even for mixed enums). -/
theorem instAltsOf_le_shareIn_adt0 [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty}
    {V : List (Option (List Ty))} (hlenτ : τs.length = T_d.typeVars.length)
    (hex0 : ∀ n υs, Variants.lookup V n = some υs → T_d.ctorExists n = []) :
    w ⊩ .variant (.adt T (τs.map ι.shapeOf)) (instAltsOf ι T_d αs τs V) ≤
      shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  rw [shareIn_adt']
  refine variant_le_nom0 fun a ha => ?_
  obtain ⟨haI, hsome⟩ := List.mem_filter.1 ha
  obtain ⟨υs, hlu⟩ := Option.isSome_iff_exists.1 hsome
  unfold instAlts at haI
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 haI
  have hn' : n < T_d.constructors.length := by simpa using hn
  have hc : T_d.constructors[n] = T_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  simp only [List.getElem_mapIdx] at hlu ⊢
  obtain ⟨alt, h0, halt, htag, hinst⟩ := unfoldEx_shareIn_adt_inst0 hD hd hn' hlenτ (hex0 n υs hlu)
  exact ⟨alt, halt, h0, htag.symm, by rw [hc]; exact hinst.symm⟩

end BorrowCheck.BL.Sound
