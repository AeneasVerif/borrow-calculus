module

public import BorrowCheck.BL.Sem.DnfSeatUALoc
public import BorrowCheck.BL.Sem.DnfUALoc
public import BorrowCheck.BL.Sem.LdSpineGLoc

@[expose] public noncomputable section

/-! L4, located: the head split of a segment of the walk. The payload `PayA w T` says that the content is below,
    after unfolding, a code whose unfolding is below `T` at `w`, or that the log in hand is inconsistent (`Incon`).
    Every dead claim on the head spine is pulled; a pulled content `none` contradicts `T` not hollow
    (`spineTo_claim_none`), which the answer records as `IncL`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open Worlds (dead)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

/-- An unfolding of `u` through `L`, `D` below `T'` at `w` in the head order. -/
def LeRat (w : World) (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop) (u : LCode Loc K B)
    (T' : Share CAtom K B) : Prop :=
  ∃ R : LCode Loc K B, Islands2.Codes.unf (W := World) L D u R ∧ LeF LeHf w R.1 T'

/-- A log in hand that no single-valued registry extends. -/
def Incon : T := iprop(∃ (Zs : SLog Loc K B) (Ds : List Atom), ⌜¬ FunL (finOf Zs)⌝ ∧ evLog Zs Ds)

/-- The order part of the payload. -/
def PayR (w : World) (T' : Share CAtom K B) (u c : LCode Loc K B) : T :=
  iprop((∃ (Zs : SLog Loc K B) (Ds : List Atom),
    ⌜LeRat w (finOf Zs) (· ∈ Ds) u T'⌝ ∧ (evLog Zs Ds ∗ NLe c u)) ∨ (Incon ∗ True))

/-- The payload of a segment at `w` with type `T'` started at `u`. -/
def PayA (w : World) (T' : Share CAtom K B) (u c : LCode Loc K B) : T := iprop(now (· = w) ∗ PayR w T' u c)

instance incon_persistent : Persistent (Incon (GF := GF) (Loc := Loc) (K := K) (B := B)) := by
  unfold Incon; infer_instance

instance nle_persistentH {c u : LCode Loc K B} : Persistent (NLe (GF := GF) c u) := by
  unfold NLe; infer_instance

/-- No unfolding of `σ` through a single-valued extension of the log in hand is below `T'` at `w`. -/
def IncL (w : World) (T' σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ (Zs : SLog Loc K B) (Ds : List Atom),
    ⌜∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop), (∀ t c, finOf Zs t c → L t c) → FunL L →
      (∀ a, a ∈ Ds → D a) → (∀ a, D a → a ∈ w.dead) → ∀ R, ResF true L D (σ, ℓ) R → ¬ LeF LeHf w R T'⌝ ∧
    evLog Zs Ds)

instance incL_persistent {w : World} {T' σ : Share CAtom K B} {ℓ : Loc} :
    Persistent (IncL (GF := GF) (Loc := Loc) w T' σ ℓ) := by
  unfold IncL; infer_instance

/-- What a head split answers: as `AnsU`, or a contradiction with `T'`. -/
abbrev AnsUH (w : World) (T' σ : Share CAtom K B) (ℓ : Loc) : T := iprop(AnsU σ ℓ ∨ (IncL w T' σ ℓ ∗ True))

abbrev DeadUH (w : World) (T' σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ t q, †t.atom ∗ ExhU interpI t q (AnsUH w T' σ ℓ))

theorem alive_now_at {w : World} {a : Atom} : now (· = w) ∗ alive a ⊢@{T} ⌜a ∉ w.dead⌝ :=
  now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h)

theorem dead_now_at {w : World} {a : Atom} : now (· = w) ∗ †a ⊢@{T} ⌜a ∈ w.dead⌝ := by
  unfold Timed.dead; exact now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h)

theorem fact_now_at {w : World} {φ : World → Prop} : now (· = w) ∗ fact φ ⊢@{T} ⌜φ w⌝ :=
  (sep_mono_right fact_elim).trans (now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h))

theorem leF_now_at {w : World} {c p : LCode Loc K B} :
    now (· = w) ∗ leF c p ⊢@{T} ⌜Islands2.Codes.le w c p⌝ := by
  unfold leF; exact fact_now_at

theorem incL_pin {w : World} {T' σ : Share CAtom K B} {ℓ : Loc} {y : Nat} :
    IncL w T' σ ℓ ⊢@{T} IncL w T' (.pin y σ) ℓ := by
  unfold IncL
  refine exists_mono fun _ => exists_mono fun _ => and_mono_left (pure_mono fun h L D hL hf hD hd R hR hle => ?_)
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_pin hR
  exact h L D hL hf hD hd ρ hρ ((PeelW.pin .refl).leF hle)

theorem incL_wrap {w : World} {T' C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : dead w e = true) :
    IncL w T' κ ℓ ⊢@{T} IncL w T' (.life (.edit C P) e κ) ℓ := by
  unfold IncL
  refine exists_mono fun _ => exists_mono fun _ => and_mono_left (pure_mono fun h L D hL hf hD hd R hR hle => ?_)
  rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
  · exact h L D hL hf hD hd κ .keep ((PeelW.wrap he .refl).leF hle)
  · exact h L D hL hf hD hd κ .keep ((PeelW.wrap he .refl).leF hle)
  · exact h L D hL hf hD hd R_σ hσ ((PeelW.wrap he .refl).leF hle)

/-- A dead claim whose pulled content is `none`, against a type not hollow. -/
theorem incL_claim {w : World} {T' P : Share CAtom K B} {t : Slot} {L₀ : Layout B} {ℓ : Loc}
    {f₀ : Finset (EndC Loc K B)} (hT : T'.hollow (dead w) = false) :
    now (· = w) ∗ †t.atom ∗ liftI (IslandsTok.FinR (GF := GF) t ((.none L₀, ℓ) : LCode Loc K B) f₀) ∗
      leU ((.none L₀, ℓ) : LCode Loc K B) (P, ℓ) ⊢@{T} IncL w T' (.life .none t P) ℓ := by
  iintro ⟨#Hw, #Hd, HF, HU⟩
  ihave %hd := dead_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (a := t.atom) $$ [Hw Hd]
  · isplitl []; iexact Hw; iexact Hd
  unfold leU
  icases HU with ⟨%R, %Zs, %Ds, %hR, HZ, #HL⟩
  obtain rfl := ResCore.ResLaws.inv_noneLeaf hR
  ihave %hle := leF_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HL]
  · isplitl []; iexact Hw; iexact HL
  have hP : LeF LeHf w (.none L₀) P := leHf_leF hle.2
  unfold IncL
  iexists (t, ((.none L₀, ℓ) : LCode Loc K B), f₀) :: Zs, t.atom :: Ds
  isplit
  rotate_left
  · icases HZ with ⟨HZ, HD⟩
    unfold evLog evFin
    isplitl [HF HZ]
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ (z : FinE Loc K B) =>
        (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : T))).2
      isplitl [HF]; iexact HF; iexact HZ
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : T))).2
      isplitl []; iexact Hd; iexact HD
  ipureintro
  intro L D hL hf _ _ R hRes' hle'
  exact spineTo_claim_none (fun t c₁ c₂ h₁ h₂ => hf t c₁ c₂ h₁ h₂) (World.dead_iff.2 hd)
    (hL _ _ ⟨f₀, by simp⟩) hP hT .refl hRes' hle'

/-- THE UNSEATED HEAD SPLIT: no dead claim and no dead lender left on the head spine, or a dead end. -/
theorem splitHU {w : World} {T' : Share CAtom K B} (hT : T'.hollow (dead w) = false) :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), now (· = w) ∗ rawI σ ℓ ⊢@{T}
      (⌜HeadG w false σ⌝ ∧ rawI σ ℓ) ∨ DeadUH w T' σ ℓ
  | .pin x σ, ℓ => by
    rw [rawI]
    iintro ⟨#Hw, %hx, HR⟩
    ihave Hs := splitHU hT σ ℓ $$ [HR]
    · isplitl []; iexact Hw; iexact HR
    icases Hs with (⟨%hg, HR⟩ | ⟨%t, %q, #Hd, HC⟩)
    · ileft; isplit
      · ipureintro; exact hg
      · isplit; ipureintro; exact hx; iexact HR
    iright; iexists t, q
    isplitl []; iexact Hd
    iapply (exhU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsUH w T' σ ℓ))
    isplitl [HC]; iexact HC
    iintro (⟨%σ', %hp, HO, HS, HR'⟩ | ⟨HI, HTr⟩)
    · ileft
      iexists .pin x σ'
      isplit
      · ipureintro; exact ⟨.inr rfl, by simp [Share.layout, hp.2.1], hp.2.2.1, fun _ _ => rfl,
          fun hc => by cases hc with | pin hc => exact .pin (hp.2.2.2.2 hc)⟩
      isplitl [HO]
      · iapply (nle_pin (GF := GF) (y := x) (σ := σ) (σ' := σ') (ℓ := ℓ)); iexact HO
      isplitl [HS]
      · iapply (sameUR_map (GF := GF) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (σ', ℓ)) (d := (.pin x σ, ℓ))
          (d' := (.pin x σ', ℓ)) fun L D _ h => ResCore.same_pin h)
        iexact HS
      iapply (rawI_pin_intro (GF := GF) (x := x) (σ := σ') (ℓ := ℓ))
      isplit; ipureintro; exact hx; iexact HR'
    · iright; isplitl [HI]
      · iapply (incL_pin (GF := GF) (Loc := Loc) (w := w) (T' := T') (σ := σ) (ℓ := ℓ) (y := x)); iexact HI
      · itrivial
  | .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      iintro ⟨-, HR⟩; ileft; isplit
      · ipureintro; intro _ hn; exact (hn L rfl).elim
      · iexact HR
    by_cases hs : ∃ s L, σ' = .life .show s (.none L)
    · obtain ⟨s, L, rfl⟩ := hs
      iintro ⟨-, HR⟩; ileft; isplit
      · ipureintro; intro _ _ hn; exact (hn s L rfl).elim
      · iexact HR
    have hnn : ∀ L, σ' ≠ .none L := fun L e => h ⟨L, e⟩
    rw [rawI_owner hnn]
    iintro ⟨#Hw, HR⟩
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; intro hd; simp [alive_iff.1 ha] at hd
      · iexact HR
    ihave %hda := dead_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
    · isplitl []; iexact Hw; iexact Ha
    have hde : dead w a = true := World.dead_iff.2 hda
    icases HR with ⟨#HL, HK, HO⟩
    ihave ⟨-, HR⟩ := ownerK_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave Hs := splitHU hT σ' ℓ $$ [HR]
    · isplitl []; iexact Hw; iexact HR
    icases Hs with (⟨%hg, HR⟩ | ⟨%t, %q, #Hd, HC⟩)
    · ileft; isplit
      · ipureintro; exact fun _ _ _ => hg
      isplitl []; iexact HL
      isplitl [HK]; iexact HK
      iapply (ownerK_dead (GF := GF) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ)); isplitl []; iexact Ha; iexact HR
    iright; iexists t, q
    isplitl []; iexact Hd
    iapply (exhU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsUH w T' σ' ℓ))
    isplitl [HC]; iexact HC
    iintro (⟨%σ'', %hp, HO, HS, HR'⟩ | ⟨HI, HTr⟩)
    · ileft
      obtain ⟨-, hy, -, hn, hch⟩ := hp
      have hn' : ∀ L, σ'' ≠ .none L := fun L e => by
        subst e
        have := hn (isNone_eq_false hnn) fun s L' e => hs ⟨s, L', e⟩
        simp at this
      iexists .life (.edit C P) a σ''
      isplit
      · ipureintro
        exact ⟨.inl rfl, by simp [Share.layout, hy], fun hr => absurd (Share.refPointee_edit_cont hr rfl) h,
          fun _ _ => rfl, fun hc => by cases hc with | edit hc => exact .edit (hch hc)⟩
      isplitl [HO]
      · iapply (nle_editK (GF := GF) (C := C) (P := P) (e := a) (X' := σ'') (X := σ') (ℓ := ℓ) (isNone_eq_false hnn))
        isplitl []; iexact Ha; iexact HO
      isplitl [HS]
      · iapply (sameUR_dead (GF := GF) (m := a.atom) (c := ((σ', ℓ) : LCode Loc K B)) (c' := (σ'', ℓ))
          fun L D _ hD h => ResCore.same_edit_dead hD h)
        iframe Ha HS
      iapply (rawI_owner_introD (GF := GF) (C := C) (P := P) (σ := σ'') rfl hn')
      isplitl []; iexact Ha
      isplitl []; rw [hy]; iexact HL
      iframe HK HR'
    · iright; isplitl [HI]
      · iapply (incL_wrap (GF := GF) (Loc := Loc) (w := w) (T' := T') (C := C) (P := P) (κ := σ') (e := a)
          (ℓ := ℓ) hde); iexact HI
      · itrivial
  | .life .none a P, ℓ => by
    rw [rawI_loan]
    iintro ⟨#Hw, #HL, HC⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    · iright; iexists a, (P, ℓ)
      isplitl []; iexact Hd
      unfold ExhU
      ileft; iframe HC
      iintro %c₀ %f₀ ⟨#HF, HU, HI⟩
      obtain ⟨σ₀, ℓ₀⟩ := c₀
      ihave ⟨%hll, HU⟩ := (leU_locLay (GF := GF) (c₀ := ((σ₀, ℓ₀) : LCode Loc K B)) (P := P) (ℓ := ℓ)) $$ HU
      obtain ⟨hl, hy⟩ := hll
      simp only at hl hy
      subst hl
      have hn : σ₀.isNone = false ∨ ∃ L₀, σ₀ = .none L₀ := by
        cases σ₀ <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
      rcases hn with hn | ⟨L₀, rfl⟩
      rotate_left
      · iright; isplitl [HU]
        · iapply (incL_claim (GF := GF) (w := w) (T' := T') (P := P) (t := a) (L₀ := L₀) (ℓ := ℓ₀) (f₀ := f₀) hT)
          iframe Hw Hd HF HU
        · itrivial
      ileft
      iexists σ₀
      isplit
      · ipureintro
        exact ⟨.inl rfl, by simp [Share.layout, hy], fun h => by simp [Share.RefPointee] at h, fun _ _ => hn,
          fun hc => by cases hc⟩
      isplitl [HU]
      · iapply (nle_pull (GF := GF) (t := a) (P := P) (ℓ := ℓ₀) (c₀ := ((σ₀, ℓ₀) : LCode Loc K B)) (f := f₀))
        iframe Hd HF HU
      isplitl []
      · iapply (sameU_claim (GF := GF) (t := a) (P := P) (σ₀ := σ₀) (ℓ := ℓ₀) (f₀ := f₀) hy hn); iframe Hd HF
      iexact HI
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; exact alive_iff.1 ha
      · isplitl []; iexact HL; iexact HC
  | .life .show a R, ℓ => by
    rw [rawI_show]
    iintro ⟨#Hw, %pk, HK⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    · iright; iexists a, (R, ℓ)
      isplitl []; iexact Hd
      iapply (key_exhU (GF := GF) (s := a) (R := R) (ℓ := ℓ) (pk := pk))
      iframe Hd HK
      iintro HR
      ileft
      iexists R
      isplit
      · ipureintro
        refine ⟨.inl rfl, by simp [Share.layout], fun h => by simp [Share.RefPointee] at h, fun _ hs => ?_,
          fun hc => by cases hc⟩
        cases R <;> first | rfl | exact absurd rfl (hs a _)
      isplitl []
      · iapply (nle_lendDead (GF := GF) (s := a) (X := R) (ℓ := ℓ)); iexact Hd
      isplitl []
      · iapply (sameUR_pure (GF := GF) (c := ((.life .show a R, ℓ) : LCode Loc K B)) (d := (R, ℓ))
          fun L D => ResCore.same_show_dead); iempintro
      · iexact HR
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; exact ⟨alive_iff.1 ha, nofun⟩
      · iexists pk; iexact HK
  | .val _, _ | .empty _, _ | .none _, _ | .nom _ _ _ _, _ | .fn _ _ _, _ | .tuple _, _ | .variant _ _, _
  | .ptr _ _, _ | .life (.read _) _ _, _ | .ex _ _, _ => by
    iintro ⟨-, HR⟩; ileft; isplit
    · ipureintro; simp [HeadG]
    · iexact HR
termination_by σ => σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem incon_sameU {c d : LCode Loc K B} : Incon ⊢@{T} SameU c d := by
  unfold Incon SameU
  iintro ⟨%Zs, %Ds, %hn, HE⟩
  iexists Zs, Ds
  isplit
  · ipureintro
    intro L D hL hf _
    exact (hn fun t c₁ c₂ h₁ h₂ => hf t c₁ c₂ (hL _ _ h₁) (hL _ _ h₂)).elim
  · iexact HE

theorem evLog_deads_at {w : World} {Zs : SLog Loc K B} {Ds : List Atom} :
    now (· = w) ∗ evLog Zs Ds ⊢@{T} ⌜∀ m ∈ Ds, m ∈ w.dead⌝ :=
  (sep_mono_right (ResCore.evLog_now (GF := GF) (C := LCode Loc K B))).trans
    (now_sep_now.trans (now_elim fun _ ⟨e, h⟩ => e ▸ h))

theorem evLog_deads_keep {w : World} {Zs : SLog Loc K B} {Ds : List Atom} :
    now (· = w) ∗ evLog Zs Ds ⊢@{T} ⌜∀ m ∈ Ds, m ∈ w.dead⌝ ∧ evLog Zs Ds :=
  and_intro evLog_deads_at sep_elim_right

/-- `IncL` against the payload's order part: the log in hand is inconsistent. -/
theorem incon_of_incL {w : World} {T' σ : Share CAtom K B} {ℓ : Loc} {u : LCode Loc K B} :
    now (· = w) ∗ IncL w T' σ ℓ ∗ (∃ (Zs : SLog Loc K B) (Ds : List Atom),
      ⌜LeRat w (finOf Zs) (· ∈ Ds) u T'⌝ ∧ (evLog Zs Ds ∗ NLe ((σ, ℓ) : LCode Loc K B) u)) ⊢@{T} Incon := by
  unfold IncL NLe
  iintro ⟨#Hw, ⟨%Zs₁, %Ds₁, %h₁, HE₁⟩, ⟨%Zs₂, %Ds₂, %hle, HE₂, %Zs₃, %Ds₃, HE₃, #HU⟩⟩
  ihave %hU := fact_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HU]
  · isplitl []; iexact Hw; iexact HU
  ihave ⟨%hd₁, HE₁⟩ := evLog_deads_keep (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HE₁]
  · isplitl []; iexact Hw; iexact HE₁
  ihave ⟨%hd₂, HE₂⟩ := evLog_deads_keep (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HE₂]
  · isplitl []; iexact Hw; iexact HE₂
  ihave ⟨%hd₃, HE₃⟩ := evLog_deads_keep (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HE₃]
  · isplitl []; iexact Hw; iexact HE₃
  ihave HE := (ResCore.evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HE₁ HE₂]
  · isplitl [HE₁]; iexact HE₁; iexact HE₂
  ihave HE := (ResCore.evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HE HE₃]
  · isplitl [HE]; iexact HE; iexact HE₃
  unfold Incon
  iexists Zs₁ ++ Zs₂ ++ Zs₃, Ds₁ ++ Ds₂ ++ Ds₃
  isplit
  · ipureintro
    intro hf
    let L : Slot → LCode Loc K B → Prop := finOf (Zs₁ ++ Zs₂ ++ Zs₃)
    let D : Atom → Prop := (· ∈ Ds₁ ++ Ds₂ ++ Ds₃)
    have hDd : ∀ a, D a → a ∈ w.dead := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact hd₁ a ha
        · exact hd₂ a ha
      · exact hd₃ a ha
    obtain ⟨R, ⟨hRl, hRr⟩, hRle⟩ := hle
    have hRu : Islands2.Codes.unf (W := World) L D u R :=
      ⟨hRl, ResF.mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ (List.mem_append_right _ hf)⟩)
        (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) hRr⟩
    obtain ⟨R', ⟨hR'l, hR'r⟩, hR'le⟩ := hU L D (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_right _ hf⟩) hf
      (fun _ h => List.mem_append_right _ h) (fun a ha => hDd a ha) R hRu
    have hle' : LeF LeHf w R'.1 T' :=
      leFz_trans (fun _ _ _ _ => leHf_trans) (leHf_leF (hR'le w le_rfl).2) hRle
    obtain ⟨R'', ℓ''⟩ := R'
    simp only at hR'l hR'r
    subst hR'l
    exact h₁ L D (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ (List.mem_append_left _ hf)⟩) hf
      (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) hDd R'' hR'r hle'
  · iexact HE

/-- THE SPLIT `normUA` asks for at a segment of type `T'` not hollow: the head spine cleared. -/
theorem rawI_headUA_split {w : World} {T' : Share CAtom K B} {u : LCode Loc K B} (hT : T'.hollow (dead w) = false) :
    NormSplitUA (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (PayA w T' u)
      (fun v c => HeadG v false c.1) := normSplitUA_exh <| by
  rintro ⟨σ, ℓ⟩
  unfold PayA PayR
  iintro ⟨⟨#Hw, HP⟩, HR⟩
  ihave Hs := splitHU hT σ ℓ $$ [HR]
  · isplitl []; iexact Hw; iexact HR
  iexists (σ, ℓ)
  isplitl []
  · iapply (sameUR_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  icases Hs with (⟨%hg, HR⟩ | ⟨%t, %q, #Hd, HC⟩)
  · ileft
    isplitl []
    · iapply (now_mono (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) (ν := (· = w))
        (μ := fun v => HeadG v false σ) fun _ e => e ▸ hg); iexact Hw
    isplitl [HP]
    · isplitl []; iexact Hw; iexact HP
    iexact HR
  iright; iexists t, q
  isplitl []; iexact Hd
  iapply (exhU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsUH w T' σ ℓ))
  isplitl [HC]; iexact HC
  iintro (⟨%σ', -, HO, HS, HR'⟩ | ⟨#HI, HTr⟩)
  · unfold AnsUA
    iexists (σ', ℓ)
    iframe HS HR'
    isplitl []; iexact Hw
    icases HP with (⟨%Zs, %Ds, %hle, HE, HN⟩ | HInc)
    · ileft; iexists Zs, Ds
      isplit; ipureintro; exact hle
      isplitl [HE]; iexact HE
      iapply (nle_trans (GF := GF) (c'' := ((σ', ℓ) : LCode Loc K B)) (c' := (σ, ℓ)))
      isplitl [HO]; iexact HO; iexact HN
    · iright; iexact HInc
  · unfold AnsUA
    iexists ((.none σ.layout, ℓ) : LCode Loc K B)
    icases HP with (HP | ⟨#HInc, HTr'⟩)
    · ihave #HInc := (incon_of_incL (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (T' := T') (σ := σ) (ℓ := ℓ) (u := u))
        $$ [Hw HI HP]
      · isplitl []; iexact Hw; isplitl []; iexact HI; iexact HP
      isplitl []
      · iapply (incon_sameU (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HInc
      isplitl [HTr]
      · isplitl []; iexact Hw; iright; isplitl []; iexact HInc; itrivial
      · unfold interpI; rw [rawI]; iempintro
    · isplitl []
      · iapply (incon_sameU (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HInc
      isplitl [HTr HTr']
      · isplitl []; iexact Hw; iright; isplitl []; iexact HInc; itrivial
      · unfold interpI; rw [rawI]; iempintro

theorem headG_of_cell {w : World} {thru : Bool} {σ : Share CAtom K B} (h : CellHead σ) : HeadG w thru σ := by
  induction h with
  | edit _ ih => exact fun _ _ _ => ih
  | pin _ ih => exact ih
  | _ => simp [HeadG]

/-- What a seated head split answers: as `AnsRU`, or a contradiction with `T'` with a seated `none` in hand. -/
abbrev AnsRUH (w : World) (T' : Share CAtom K B) (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(AnsRU l σ ℓ ∨ (IncL w T' σ ℓ ∗ (∃ L₀ : Layout B, SeatR l (.none L₀) ℓ) ∗ True))

abbrev DeadISUH (w : World) (T' : Share CAtom K B) (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ t q, †t.atom ∗ ExhSU interpI t q (AnsRUH w T' l σ ℓ))

/-- THE SEATED HEAD SPLIT. -/
theorem splitHSU {w : World} {T' : Share CAtom K B} (hT : T'.hollow (dead w) = false) (l : ℚ) :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), now (· = w) ∗ SeatR l σ ℓ ⊢@{T}
      (⌜HeadG w false σ⌝ ∧ SeatR l σ ℓ) ∨ DeadISUH w T' l σ ℓ
  | .pin x σ₁, ℓ => by
    by_cases hc : CellHead σ₁
    · iintro ⟨-, HS⟩; ileft; isplit
      · ipureintro; exact headG_of_cell (.pin hc)
      · iexact HS
    have e1 : rawI (GF := GF) (.pin x σ₁) ℓ = iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) := by rw [rawI]
    iintro ⟨#Hw, HS⟩
    ihave HS := seatedC_mono (GF := GF) (C := LCode Loc K B) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ))
      (show rawI (GF := GF) (.pin x σ₁) ℓ ⊢ iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) by rw [e1]) $$ HS
    ihave ⟨%hx, HS⟩ := seatedC_pure (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (φ := Mem.addr GF ℓ = x)
      (P := rawI σ₁ ℓ) $$ HS
    ihave HS := seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (c' := (σ₁, ℓ)) (R := emp)
      (P := rawI σ₁ ℓ) (Q := rawI σ₁ ℓ) emp_sep.1 (fun h => ⟨h.1, by cases h.2 with | pin h => exact h⟩)
      (fun _ h => headL_pin_inv h) $$ [HS]
    · isplitr; iempintro; iexact HS
    ihave Hs := splitHSU hT l σ₁ ℓ $$ [HS]
    · isplitl []; iexact Hw; iexact HS
    have back : ∀ σ', SeatR l σ' ℓ ⊢@{T} SeatR l (.pin x σ') ℓ := fun σ' =>
      emp_sep.2.trans (seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (σ', ℓ)) (c' := (.pin x σ', ℓ)) (R := emp)
        (P := rawI σ' ℓ) (Q := rawI (.pin x σ') ℓ) (emp_sep.1.trans ((and_intro (pure_intro hx) .rfl).trans
          (rawI_pin_intro (GF := GF) (x := x) (σ := σ') (ℓ := ℓ)))) (fun h => ⟨h.1, .pin h.2⟩)
      (fun _ h => HeadL.pin h))
    icases Hs with (⟨%hg, HS⟩ | ⟨%t, %q, #Hd, HC⟩)
    · ileft; isplit
      · ipureintro; exact hg
      · iapply (back σ₁); iexact HS
    iright; iexists t, q
    isplitl []; iexact Hd
    iapply (exhSU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsRUH w T' l σ₁ ℓ))
    isplitl [HC]; iexact HC
    iintro (⟨%σ', %hp, HO, HS, HR'⟩ | ⟨HI, HN, HTr⟩)
    · ileft
      iexists .pin x σ'
      isplit
      · ipureintro; exact ⟨by simp [Share.layout, hp.1], fun _ _ => rfl⟩
      isplitl [HO]
      · iapply (nle_pin (GF := GF) (y := x) (σ := σ₁) (σ' := σ') (ℓ := ℓ)); iexact HO
      isplitl [HS]
      · iapply (sameUR_map (GF := GF) (c := ((σ₁, ℓ) : LCode Loc K B)) (c' := (σ', ℓ)) (d := (.pin x σ₁, ℓ))
          (d' := (.pin x σ', ℓ)) fun L D _ h => ResCore.same_pin h)
        iexact HS
      iapply (back σ'); iexact HR'
    · iright; isplitl [HI]
      · iapply (incL_pin (GF := GF) (Loc := Loc) (w := w) (T' := T') (σ := σ₁) (ℓ := ℓ) (y := x)); iexact HI
      isplitl [HN]; iexact HN
      itrivial
  | .life .none a P, ℓ => by
    iintro ⟨#Hw, HS⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    rotate_left
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; exact alive_iff.1 ha
      · iexact HS
    ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life .none a P) (ℓ := ℓ) (l := l)
      (fun h => by cases h) $$ HS
    ihave HE := holdsE_mono (e := e) (P := rawI (.life .none a P) ℓ)
      (Q := iprop(liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim a (P, ℓ))) (by rw [rawI_loan]) $$ HE
    ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ P.layout))
      (P := IslandsI.Claim a (P, ℓ)) only_liftI $$ HE
    ihave ⟨%he, HC⟩ := holdsE_claim (GF := GF) (e := e) (s := a) (p := (P, ℓ)) $$ HE
    subst he
    ihave #Hl := (show (liftI (IslandsTok.LvlR (Islands2.End.claim a ((P, ℓ) : LCode Loc K B)).slot l' p') : T) ⊢
      liftI (IslandsTok.LvlR a l' p') from .rfl) $$ Hl
    iright; iexists a, (P, ℓ)
    isplitl []; iexact Hd
    unfold ExhSU
    ileft; iframe HC
    iintro %c₀ %f₀ %l₀ %p₀ ⟨#HF, HU, #Hl0, HS0⟩
    ihave %hag := lvlR_agreeT (GF := GF) (s := a) (l := l') (l' := l₀) (p := p') (p' := p₀) $$ [Hl Hl0]
    · isplitl []; iexact Hl; iexact Hl0
    obtain ⟨σ₀, ℓ₀⟩ := c₀
    ihave ⟨%hll, HU⟩ := (leU_locLay (GF := GF) (c₀ := ((σ₀, ℓ₀) : LCode Loc K B)) (P := P) (ℓ := ℓ)) $$ HU
    obtain ⟨hl0, hy⟩ := hll
    simp only at hl0 hy
    subst hl0
    ihave HS0 := (seatedC_lower (GF := GF) (C := LCode Loc K B) (P := rawI σ₀ ℓ₀) (l := l₀) (l₁ := l) (x := ℓ₀)
      (c := (σ₀, ℓ₀)) (by rw [← hag.1]; exact le_of_lt hl)) $$ HS0
    have hn : σ₀.isNone = false ∨ ∃ L₀, σ₀ = .none L₀ := by
      cases σ₀ <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
    rcases hn with hn | ⟨L₀, rfl⟩
    rotate_left
    · iright; isplitl [HU]
      · iapply (incL_claim (GF := GF) (w := w) (T' := T') (P := P) (t := a) (L₀ := L₀) (ℓ := ℓ₀) (f₀ := f₀) hT)
        iframe Hw Hd HF HU
      isplitl [HS0]
      · iexists L₀; iexact HS0
      itrivial
    ileft
    iexists σ₀
    isplit
    · ipureintro; exact ⟨by simp [Share.layout, hy], fun _ _ => hn⟩
    isplitl [HU]
    · iapply (nle_pull (GF := GF) (t := a) (P := P) (ℓ := ℓ₀) (c₀ := ((σ₀, ℓ₀) : LCode Loc K B)) (f := f₀))
      iframe Hd HF HU
    isplitl []
    · iapply (sameU_claim (GF := GF) (t := a) (P := P) (σ₀ := σ₀) (ℓ := ℓ₀) (f₀ := f₀) hy hn); iframe Hd HF
    iexact HS0
  | .life .show a R, ℓ => by
    iintro ⟨#Hw, HS⟩
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    rotate_left
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; exact ⟨alive_iff.1 ha, nofun⟩
      · iexact HS
    ihave ⟨%l', %p', %pk, %hl, HK, #Hl⟩ :=
      seatR_show_dec (GF := GF) (l := l) (a := a) (R := R) (ℓ := ℓ) $$ HS
    iright; iexists a, (R, ℓ)
    isplitl []; iexact Hd
    unfold ExhSU
    iright; iexists pk
    iframe HK
    iintro %f HA
    ihave ⟨%l₀, %p₀, -, #Hl0, HA⟩ := (dlSX_openU (GF := GF) (t := a) (q := (R, ℓ)) (c := (R, ℓ)) (f := f)) $$ HA
    ihave %hag := lvlR_agreeT (GF := GF) (interp' := interpI) (s := a) (l := l') (l' := l₀) (p := p') (p' := p₀) $$ [Hl Hl0]
    · isplitl []; iexact Hl; iexact Hl0
    obtain ⟨hl0, -⟩ := hag
    subst hl0
    ihave HA := seatedC_atFp (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
    ihave HA := onlyE_elim (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
    ihave HLd := (nle_lendDead (GF := GF) (s := a) (X := R) (ℓ := ℓ)) $$ Hd
    iexists 0
    iapply (opens_intro (GF := GF) (C := LCode Loc K B) (Dl := DlSX interpI) (n := 0)
      (P := AnsRUH w T' l (.life .show a R) ℓ))
    ileft
    iexists R
    isplit
    · ipureintro
      refine ⟨by simp [Share.layout], fun _ hs => ?_⟩
      cases R <;> first | rfl | exact absurd rfl (hs a _)
    isplitl [HLd]
    · iexact HLd
    isplitl []
    · iapply (sameUR_pure (GF := GF) (c := ((.life .show a R, ℓ) : LCode Loc K B)) (d := (R, ℓ))
        fun L D => ResCore.same_show_dead); iempintro
    iapply (seatedC_lower (GF := GF) (C := LCode Loc K B) (P := rawI R ℓ) (x := ℓ) (c := (R, ℓ))
      (l := l') (l₁ := l) (le_of_lt hl)); iexact HA
  | .life (.edit C P) a σ', ℓ => by
    by_cases hn : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := hn
      iintro ⟨-, HS⟩; ileft; isplit
      · ipureintro; intro _ hn; exact (hn L rfl).elim
      · iexact HS
    by_cases hs : ∃ s L, σ' = .life .show s (.none L)
    · obtain ⟨s, L, rfl⟩ := hs
      iintro ⟨-, HS⟩; ileft; isplit
      · ipureintro; intro _ _ hn; exact (hn s L rfl).elim
      · iexact HS
    by_cases hc : CellHead σ'
    · iintro ⟨-, HS⟩; ileft; isplit
      · ipureintro; exact headG_of_cell (.edit hc)
      · iexact HS
    have hnn : ∀ L, σ' ≠ .none L := fun L e => hn ⟨L, e⟩
    iintro ⟨#Hw, HS⟩
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ihave %ha := alive_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
      · isplitl []; iexact Hw; iexact Ha
      ileft; isplit
      · ipureintro; intro hd; simp [alive_iff.1 ha] at hd
      · iexact HS
    ihave %hda := dead_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw Ha]
    · isplitl []; iexact Hw; iexact Ha
    have hde : dead w a = true := World.dead_iff.2 hda
    ihave ⟨⟨#HL, #HG, HK⟩, HS⟩ := seatR_owner_dec (GF := GF) (l := l) (C := C) (P := P) (σ' := σ')
      (a := a) (ℓ := ℓ) hnn hc $$ HS
    ihave HS' := seatK_rawI (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ) $$ HS
    ihave Hs := splitHSU hT l σ' ℓ $$ [HS']
    · isplitl []; iexact Hw; iexact HS'
    icases Hs with (⟨%hg, HS'⟩ | ⟨%t, %q, #Hd, HC⟩)
    · ileft; isplit
      · ipureintro; exact fun _ _ _ => hg
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) hnn)
      isplitl [HK]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
      · iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ)); isplitl []; iexact Ha; iexact HS'
    iright; iexists t, q
    isplitl []; iexact Hd
    iapply (exhSU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsRUH w T' l σ' ℓ))
    isplitl [HC]; iexact HC
    iintro (⟨%σ'', %⟨hy, hn'⟩, HO, HS, HR'⟩ | ⟨HI, HN, HTr⟩)
    · ileft
      have hn'' : ∀ L, σ'' ≠ .none L := fun L e => by
        subst e
        have := hn' (isNone_eq_false hnn) fun s L' e => hs ⟨s, L', e⟩
        simp at this
      iexists .life (.edit C P) a σ''
      isplit
      · ipureintro; exact ⟨by simp [Share.layout, hy], fun _ _ => rfl⟩
      isplitl [HO]
      · iapply (nle_editK (GF := GF) (C := C) (P := P) (e := a) (X' := σ'') (X := σ') (ℓ := ℓ) (isNone_eq_false hnn))
        isplitl []; iexact Ha; iexact HO
      isplitl [HS]
      · iapply (sameUR_dead (GF := GF) (m := a.atom) (c := ((σ', ℓ) : LCode Loc K B)) (c' := (σ'', ℓ))
          fun L D _ hD h => ResCore.same_edit_dead hD h)
        iframe Ha HS
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ'') (a := a) (ℓ := ℓ) hn'')
      isplitl [HK]
      · isplitl []; rw [hy]; iexact HL
        isplitl []; unfold ownerGuard; ileft; iexact Ha
        iexact HK
      · iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ'') (ℓ := ℓ))
        isplitl []; iexact Ha; iexact HR'
    · iright; isplitl [HI]
      · iapply (incL_wrap (GF := GF) (Loc := Loc) (w := w) (T' := T') (C := C) (P := P) (κ := σ') (e := a)
          (ℓ := ℓ) hde); iexact HI
      isplitl [HN]; iexact HN
      itrivial
  | .val k, _ | .empty _, _ | .tuple _, _ | .ptr _ _, _ | .none _, _ | .life (.read _) _ _, _
  | .variant _ _, _ | .fn _ _ _, _ | .nom _ _ _ _, _ | .ex _ _, _ => by
    iintro ⟨-, HS⟩; ileft; isplit
    · ipureintro; simp [HeadG]
    · iexact HS
termination_by σ => σ.size
decreasing_by all_goals simp only [Share.size]; omega

/-- THE SPLIT `normSUA` asks for at a segment of type `T'` not hollow. -/
theorem rawI_headSUA_split {w : World} {T' : Share CAtom K B} {u : LCode Loc K B} (hT : T'.hollow (dead w) = false) (l : ℚ) :
    NormSplitSUA (interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (PayA w T' u)
      (fun v c => HeadG v false c.1) l := normSplitSUA_exh <| by
  rintro ⟨σ, ℓ⟩
  unfold PayA PayR
  iintro ⟨⟨#Hw, HP⟩, HS⟩
  ihave Hs := splitHSU hT l σ ℓ $$ [HS]
  · isplitl []; iexact Hw; iexact HS
  iexists (σ, ℓ)
  isplitl []
  · iapply (sameUR_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  icases Hs with (⟨%hg, HS⟩ | ⟨%t, %q, #Hd, HC⟩)
  · ileft
    isplitl []
    · iapply (now_mono (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) (ν := (· = w))
        (μ := fun v => HeadG v false σ) fun _ e => e ▸ hg); iexact Hw
    isplitl [HP]
    · isplitl []; iexact Hw; iexact HP
    iexact HS
  iright; iexists t, q
  isplitl []; iexact Hd
  iapply (exhSU_mono (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) (A := AnsRUH w T' l σ ℓ))
  isplitl [HC]; iexact HC
  iintro (⟨%σ', -, HO, HS, HS'⟩ | ⟨#HI, ⟨%L₀, HN⟩, HTr⟩)
  · unfold AnsSUA
    iexists (σ', ℓ)
    iframe HS HS'
    isplitl []; iexact Hw
    icases HP with (⟨%Zs, %Ds, %hle, HE, HNl⟩ | HInc)
    · ileft; iexists Zs, Ds
      isplit; ipureintro; exact hle
      isplitl [HE]; iexact HE
      iapply (nle_trans (GF := GF) (c'' := ((σ', ℓ) : LCode Loc K B)) (c' := (σ, ℓ)))
      isplitl [HO]; iexact HO; iexact HNl
    · iright; iexact HInc
  · unfold AnsSUA
    iexists ((.none L₀, ℓ) : LCode Loc K B)
    icases HP with (HP | ⟨#HInc, HTr'⟩)
    · ihave #HInc := (incon_of_incL (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (T' := T') (σ := σ) (ℓ := ℓ) (u := u))
        $$ [Hw HI HP]
      · isplitl []; iexact Hw; isplitl []; iexact HI; iexact HP
      isplitl []
      · iapply (incon_sameU (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HInc
      isplitl [HTr]
      · isplitl []; iexact Hw; iright; isplitl []; iexact HInc; itrivial
      · iexact HN
    · isplitl []
      · iapply (incon_sameU (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact HInc
      isplitl [HTr HTr']
      · isplitl []; iexact Hw; iright; isplitl []; iexact HInc; itrivial
      · iexact HN

end BorrowCheck.BL.RawI
