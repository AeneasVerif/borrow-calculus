module

public import BorrowCheck.BL.Logic.ModelLdOwnNorm

@[expose] public noncomputable section

/-! `norm` on `RegLR` (the loop of `norm_loopX`, by induction on the islands not gone). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

/-- Parameterized dead end: a claim or show end carrying its extra resource `Gc t` / `Gs t`. -/
def DeadEndR (Gc Gs : Slot → IProp GF) (t : Slot) (q : C) : LPropI GF C :=
  iprop(tok (End.claim t q) (Gc t) ∨ tok (End.show t q) (Gs t))

theorem norm_loopLRK {w : W} (Rel : C → C → IProp GF) (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (Gc Gs : Slot → IProp GF) (G' : Slot → C → C → Finset (End C) → IProp GF)
    (hPl : ∀ c q t c₀ f₀, Pl c q t ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interp c₀ w f ∗ G' t q c₀ f ∗ SatCert w q c₀ ∗
      FinM (GF := GF) (W := W) t c₀ f₀))) ⊢
      ∃ c', embed (Rel c' c) ∗ Q c')
    (hPlF : ∀ c q t c₁ f₁, PlF c q t c₁ f₁ ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ G' t q c₁ f ∗ SatCert w q c₁))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (PlS : C → C → Slot → LPropI GF C)
    (hPlS : ∀ c q t f₁, PlS c q t ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ G' t q q f ∗ SatCert w q q))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (hG : ∀ c, Q c ⊢ iprop(∃ d : C, embed (Rel d c) ∗ (N d ∨ ∃ (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
      ((DeadEndR Gc Gs t q ∗ (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
        embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
       (tok (End.show t q) (Gs t) ∗ PlS d q t)))))
    (hXc : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .claim c₀ f → i.prom = q → Disjoint (Port.toks t i .claim) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gc t ⊢ |==> (RegX.XP P_O (ls.st.take t i .claim c₀ f) ∗ G' t q c₀ f))
    (hXs : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .shown c₀ f → i.code = q → Disjoint (Port.toks t i .shown) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gs t ⊢ |==> (RegX.XP P_O (ls.st.take t i .shown c₀ f) ∗ G' t q c₀ f)) :
    ∀ (n : Nat) (o f : Finset (End C)) (c : C), Disjoint o f →
      RegLRN interp w (o ∪ f) n ∗ Q c f ⊢
        |==> ∃ f', ⌜Disjoint o f'⌝ ∗ RegLR interp w (o ∪ f') ∗
          (iprop(∃ c' : C, embed (Rel c' c) ∗ N c') : LPropI GF C) f' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o f c₁ hd
  refine (sep_mono_right ((entails_iff.mp (hG c₁) f).trans exists_at.1)).trans ?_
  iintro ⟨HR, ⟨%c, HD⟩⟩
  icases embed_sep_at $$ HD with ⟨Hrc, HD⟩
  rw [or_at]
  icases HD with (HG | HT)
  · imodintro
    iexists f
    isplitl []
    · ipureintro; exact hd
    isplitl [HR]
    · iapply regLRN_regLR; iexact HR
    · iapply exists_at.2
      iexists c
      iapply sep_embed_at
      iframe Hrc HG
  icases exists_at.1 $$ HT with ⟨%t, HT⟩
  icases exists_at.1 $$ HT with ⟨%q, HT⟩
  rw [and_at, pure_at]
  icases HT with ⟨%htd, HT⟩
  have back : ∀ (c' : C) (f₂ f₃ : Finset (End C)) (m : Nat), m < n → Disjoint o (f₂ ∪ f₃) →
      Rel c' c₁ ∗ RegLRN interp w (o ∪ f₂ ∪ f₃) m ∗ Q c' (f₂ ∪ f₃) ⊢
        |==> ∃ f', ⌜Disjoint o f'⌝ ∗ RegLR interp w (o ∪ f') ∗
          (iprop(∃ c' : C, embed (Rel c' c₁) ∗ N c') : LPropI GF C) f' := by
    intro c' f₂ f₃ m hmn hdo'
    iintro ⟨Hr, HR, Hc⟩
    have hR : o ∪ f₂ ∪ f₃ = o ∪ (f₂ ∪ f₃) := Finset.union_assoc _ _ _
    rw [hR]
    imod ih m hmn o (f₂ ∪ f₃) c' hdo' $$ [HR Hc] with ⟨%f', %hf', HR, HY⟩
    · iframe
    imodintro
    iexists f'
    isplitl []
    · ipureintro; exact hf'
    iframe HR
    icases exists_at.1 $$ HY with ⟨%c'', HY⟩
    icases embed_sep_at $$ HY with ⟨Hr', HY⟩
    iapply exists_at.2
    iexists c''
    iapply sep_embed_at
    iframe HY
    iapply (hRt c'' c' c₁)
    iframe
  rw [or_at]
  icases HT with (HT | HT)
  rotate_left
  · irevert Hrc
    iapply (sep_elim_at (P := tok (End.show t q) (Gs t)) (f := f) fun f₁ f₂ hf hd₁₂ => ?_ : _ ⊢ _ -∗ _) $$ HT HR
    rw [tok_at]
    iintro ⟨⟨%h₁, HGs⟩, HP⟩ HR Hrc
    subst h₁
    have hdo : Disjoint (o ∪ f₂) {End.show t q} := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_left _ hx) hd, hd₁₂.symm⟩
    have hO : o ∪ f = o ∪ f₂ ∪ {End.show t q} := by rw [hf, Finset.union_comm {End.show t q} f₂, Finset.union_assoc]
    rw [hO]
    have hdo' : ∀ f₃, Disjoint (o ∪ f₂) f₃ → Disjoint o (f₂ ∪ f₃) := fun f₃ hd₃ => Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_right _ hx) hd,
       Finset.disjoint_of_subset_left Finset.subset_union_left hd₃⟩
    imod (issue_regLRN (O := o ∪ f₂ ∪ {End.show t q}) (q := q) htd (.inr rfl) (by simp)) $$ HR with ⟨%k₁, %g₁, %hk, HR, #Hf⟩
    have hq := hk rfl
    subst hq
    imod deadEnd_openLR (o := o ∪ f₂) (K := some (k₁, g₁)) (Gc := Gc t) (Gs := Gs t) htd (.inr rfl) hdo (hXc t k₁) (hXs t k₁) $$ [HR Hf HGs] with
      ⟨%c₀, %f₃, %m, %hm, HR, Hi⟩
    · have hne : End.show t k₁ ≠ End.claim t k₁ := by intro h; cases h
      simp only [hne, ↓reduceIte]
      iframe HR HGs; unfold FinO; iexact Hf
    obtain ⟨hd₃, hmn, hK⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hK _ rfl)
    have hd23 : Disjoint f₂ g₁ := Finset.disjoint_of_subset_left Finset.subset_union_right hd₃
    ihave Hc := (sep_union (P := PlS c k₁ t)
      (Q := fun f => iprop(⌜f = g₁⌝ ∧ (interp k₁ w f ∗ G' t k₁ k₁ f ∗ SatCert w k₁ k₁))) hd23).trans
      (entails_iff.mp (hPlS c k₁ t g₁) (f₂ ∪ g₁)) $$ [HP Hi]
    · iframe HP
      isplit
      · ipureintro; rfl
      · iexact Hi
    icases exists_at.1 $$ Hc with ⟨%c', Hc⟩
    icases embed_sep_at $$ Hc with ⟨Hr, Hc⟩
    iapply (back c' f₂ g₁ m hmn (hdo' g₁ hd₃))
    iframe HR Hc
    iapply (hRt c' c c₁)
    iframe
  irevert Hrc
  iapply (sep_elim_at (P := DeadEndR Gc Gs t q) (f := f) fun f₁ f₂ hf hd₁₂ => ?_ : _ ⊢ _ -∗ _) $$ HT HR
  unfold DeadEndR
  rw [or_at, tok_at, tok_at]
  have key : ∀ e, (e = End.claim t q ∨ e = End.show t q) →
      ((iprop(⌜f₁ = {e}⌝ ∧ (if e = End.claim t q then Gc t else Gs t)) : IProp GF) ∗
        iprop(Pl c q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
          embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF c q t c₁ f₁) f₂ ⊢ RegLRN interp w (o ∪ f) n -∗
        Rel c c₁ -∗ |==> ∃ f', ⌜Disjoint o f'⌝ ∗ RegLR interp w (o ∪ f') ∗
          (iprop(∃ c' : C, embed (Rel c' c₁) ∗ N c') : LPropI GF C) f') := by
    intro e he
    iintro ⟨⟨%h₁, HG0⟩, HP⟩ HR Hrc
    subst h₁
    have hdo : Disjoint (o ∪ f₂) {e} := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_left _ hx) hd, hd₁₂.symm⟩
    have hO : o ∪ f = o ∪ f₂ ∪ {e} := by rw [hf, Finset.union_comm {e} f₂, Finset.union_assoc]
    rw [hO]
    have hdo' : ∀ f₃, Disjoint (o ∪ f₂) f₃ → Disjoint o (f₂ ∪ f₃) := fun f₃ hd₃ => Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_right (fun x hx => hf ▸ Finset.mem_union_right _ hx) hd,
       Finset.disjoint_of_subset_left Finset.subset_union_left hd₃⟩
    rw [or_at]
    icases HP with (HP | HP)
    · imod (issue_regLRN (O := o ∪ f₂ ∪ {e}) htd he (by simp)) $$ HR with ⟨%k₁, %g₁, %-, HR, #Hf⟩
      imod deadEnd_openLR (o := o ∪ f₂) (K := some (k₁, g₁)) (Gc := Gc t) (Gs := Gs t) htd he hdo (hXc t q) (hXs t q) $$ [HR Hf HG0] with
        ⟨%c₀, %f₃, %m, %hm, HR, Hi⟩
      · iframe HR HG0; unfold FinO; iexact Hf
      obtain ⟨hd₃, hmn, hK⟩ := hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hK _ rfl)
      have hd23 : Disjoint f₂ g₁ := Finset.disjoint_of_subset_left Finset.subset_union_right hd₃
      ihave Hc := (sep_union (P := Pl c q t) (Q := fun f => iprop(⌜f = g₁⌝ ∧ (interp k₁ w f ∗ G' t q k₁ f ∗
          SatCert w q k₁ ∗ FinM (GF := GF) (W := W) t k₁ g₁))) hd23).trans
        (entails_iff.mp (hPl c q t k₁ g₁) (f₂ ∪ g₁)) $$ [HP Hi Hf]
      · iframe HP
        isplit
        · ipureintro; rfl
        · icases Hi with ⟨Hi1, Hi2, Hi3⟩; iframe Hi1 Hi2 Hi3; iexact Hf
      icases exists_at.1 $$ Hc with ⟨%c', Hc⟩
      icases embed_sep_at $$ Hc with ⟨Hr, Hc⟩
      iapply (back c' f₂ g₁ m hmn (hdo' g₁ hd₃))
      iframe HR Hc
      iapply (hRt c' c c₁)
      iframe
    · icases exists_at.1 $$ HP with ⟨%k₁, HP⟩
      icases exists_at.1 $$ HP with ⟨%g₁, HP⟩
      icases embed_sep_at $$ HP with ⟨#Hf, HP⟩
      imod deadEnd_openLR (o := o ∪ f₂) (K := some (k₁, g₁)) (Gc := Gc t) (Gs := Gs t) htd he hdo (hXc t q) (hXs t q) $$ [HR Hf HG0]
        with ⟨%c₀, %f₃, %m, %hm, HR, Hi⟩
      · iframe HR HG0; unfold FinO; iexact Hf
      obtain ⟨hd₃, hmn, hK⟩ := hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hK _ rfl)
      have hd23 : Disjoint f₂ g₁ := Finset.disjoint_of_subset_left Finset.subset_union_right hd₃
      ihave Hc := (sep_union (P := PlF c q t k₁ g₁)
        (Q := fun f => iprop(⌜f = g₁⌝ ∧ (interp k₁ w f ∗ G' t q k₁ f ∗ SatCert w q k₁))) hd23).trans
        (entails_iff.mp (hPlF c q t k₁ g₁) (f₂ ∪ g₁)) $$ [HP Hi]
      · iframe HP
        isplit
        · ipureintro; rfl
        · iexact Hi
      icases exists_at.1 $$ Hc with ⟨%c', Hc⟩
      icases embed_sep_at $$ Hc with ⟨Hr, Hc⟩
      iapply (back c' f₂ g₁ m hmn (hdo' g₁ hd₃))
      iframe HR Hc
      iapply (hRt c' c c₁)
      iframe
  iintro ⟨(H1 | H1), HP⟩ HR Hrc
  · iapply (key _ (.inl rfl)) $$ [H1 HP] HR Hrc
    simp only [↓reduceIte]
    iframe
  · iapply (key _ (.inr rfl)) $$ [H1 HP] HR Hrc
    have hne : End.show t q ≠ End.claim t q := by intro h; cases h
    simp only [hne, ↓reduceIte]
    iframe

/-- `norm` on `RegLR` along a transitive relation held without footprint. -/
theorem norm_lawLRK {w : W} (Rel : C → C → IProp GF) (hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c)
    (Q N : C → LPropI GF C) (Pl : C → C → Slot → LPropI GF C)
    (PlF : C → C → Slot → C → Finset (End C) → LPropI GF C)
    (Gc Gs : Slot → IProp GF) (G' : Slot → C → C → Finset (End C) → IProp GF)
    (hPl : ∀ c q t c₀ f₀, Pl c q t ∗ (fun f => iprop(⌜f = f₀⌝ ∧ (interp c₀ w f ∗ G' t q c₀ f ∗ SatCert w q c₀ ∗
      FinM (GF := GF) (W := W) t c₀ f₀))) ⊢
      ∃ c', embed (Rel c' c) ∗ Q c')
    (hPlF : ∀ c q t c₁ f₁, PlF c q t c₁ f₁ ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ G' t q c₁ f ∗ SatCert w q c₁))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (PlS : C → C → Slot → LPropI GF C)
    (hPlS : ∀ c q t f₁, PlS c q t ∗
      (fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ G' t q q f ∗ SatCert w q q))) ⊢ ∃ c', embed (Rel c' c) ∗ Q c')
    (hG : ∀ c, Q c ⊢ iprop(∃ d : C, embed (Rel d c) ∗ (N d ∨ ∃ (t : Slot) (q : C), ⌜dead w t.atom⌝ ∧
      ((DeadEndR Gc Gs t q ∗ (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (End C)),
        embed (FinM (GF := GF) (W := W) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
       (tok (End.show t q) (Gs t) ∗ PlS d q t)))))
    (hXc : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .claim c₀ f → i.prom = q → Disjoint (Port.toks t i .claim) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gc t ⊢ |==> (RegX.XP P_O (ls.st.take t i .claim c₀ f) ∗ G' t q c₀ f))
    (hXs : ∀ (t : Slot) (q : C) (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)),
      LInvV ls → ls.st.TakePre t i .shown c₀ f → i.code = q → Disjoint (Port.toks t i .shown) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gs t ⊢ |==> (RegX.XP P_O (ls.st.take t i .shown c₀ f) ∗ G' t q c₀ f)) {c : C} :
    Q c ⊢ updLR interp w iprop(∃ c' : C, embed (Rel c' c) ∗ N c') := by
  refine UpdG_of fun o g hdo => ?_
  iintro ⟨HR, Hi⟩
  icases regLR_regLRN $$ HR with ⟨%n, HR⟩
  iapply norm_loopLRK Rel hRt Q N Pl PlF Gc Gs G' hPl hPlF PlS hPlS hG hXc hXs n o g c hdo
  iframe

end Lodger

end BorrowCheck.BL.Islands2
