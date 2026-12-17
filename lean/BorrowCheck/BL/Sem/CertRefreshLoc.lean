module

public import BorrowCheck.BL.Sem.CertRLoc
public import BorrowCheck.BL.Sem.ErLeRLoc

@[expose] public noncomputable section

/-! L4, located: (REFRESH) and (REF-BOUND) of the new reader (`complete-proof-final.md` §1.8), over any instance
    of the indexed interface. A capability of the current epoch re-validates a `CertAt⁺` at its own index; the
    capability is returned unchanged. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode)
open Islands2 (Codes)

section Gen

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C] [IslandsIdxTok0 GF C]

theorem now_exists2_pure {α β : Type} {P : α → β → Prop} {φ : α → β → World → Prop} :
    now (fun w => ∃ a b, P a b ∧ φ a b w) ⊢@{tProp GF C} ∃ a b, ⌜P a b⌝ ∧ now (φ a b) :=
  (now_exists (ν := fun a w => ∃ b, P a b ∧ φ a b w)).1.trans <| exists_mono fun _ =>
    (now_exists (ν := fun b w => P _ b ∧ φ _ b w)).1.trans <| exists_mono fun _ => now_pure_l

theorem now_exists1_pure {α : Type} {P : α → Prop} {φ : α → World → Prop} :
    now (fun w => ∃ a, P a ∧ φ a w) ⊢@{tProp GF C} ∃ a, ⌜P a⌝ ∧ now (φ a) :=
  (now_exists (ν := fun a w => P a ∧ φ a w)).1.trans <| exists_mono fun _ => now_pure_l

theorem aliveD_alive {u : Finset Atom} {a : Atom} (h : a ∈ u) : aliveD u ⊢@{tProp GF C} alive a :=
  now_mono fun _ h' => h' a h

end Gen

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

/-- The pure core of (REFRESH): I-9's facts and the certificate's `Reads⁺`, over the merged log. -/
theorem refresh_pure {w : World} {Zs Zs' : SLog Loc K B} {Ds Ds' : List Atom} {q c Q C' : LCode Loc K B}
    {d₀ : Finset Atom} {r : Share CAtom K B} {ℓ : Loc}
    (hfun : ∀ t c₁ c₂, finOf (Zs ++ Zs') t c₁ → finOf (Zs ++ Zs') t c₂ → c₁ = c₂)
    (hd : ∀ a ∈ d₀, a ∉ Ds ++ Ds') (hR : ReadsP (finOf Zs) (· ∈ Ds) q d₀ (r, ℓ))
    (hQ : IdxCodes.unfSC w (finOf Zs') (· ∈ Ds') q Q) (hC : IdxCodes.unfSC w (finOf Zs') (· ∈ Ds') c C')
    (hreq : IdxCodes.reqE Q C') :
    ∃ r' r₁, (ReadsP (finOf (Zs ++ Zs')) (· ∈ Ds ++ Ds') c d₀ (r', ℓ) ∧ r₁.er = r'.er) ∧
      ∀ v, w ≤ v → ResC v (finOf (Zs ++ Zs')) (· ∈ Ds ++ Ds') (r, ℓ) r₁ := by
  have hL : ∀ t c, finOf Zs t c → finOf (Zs ++ Zs') t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hL' : ∀ t c, finOf Zs' t c → finOf (Zs ++ Zs') t c := fun t c h => by rw [finOf_app]; exact .inr h
  obtain ⟨hlQ, hQC, -⟩ := hQ
  obtain ⟨hlC, hCC, -⟩ := hC
  obtain ⟨hl, he⟩ := hreq
  have hR' := ReadsP.mono hL (fun _ h => List.mem_append_left _ h) hd hR
  have hQ' := hQC.mono le_rfl hL' (fun _ h => List.mem_append_right Ds h)
  have hC' := (hCC.mono le_rfl hL' (fun _ h => List.mem_append_right Ds h)).res
  obtain ⟨r', r₁, h₁, h₂, h₃⟩ := ReadsP.refresh hfun (hlQ.symm.trans (hl.trans hlC)) hQ' hC' he hR'
  exact ⟨r', r₁, ⟨h₁, h₃⟩, fun v hv => h₂.mono hv (fun _ _ h => h) (fun _ h => h)⟩

/-- The pure core of (REF-BOUND): UP with `keep`, O2, (COMM), (E1). -/
theorem bound_pure {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {r r' r₁ : Share CAtom K B} {ℓ : Loc} (hD : ∀ a, D a → a ∈ w.dead)
    (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) (h₁ : ResC w L D (r, ℓ) r₁) (he : r₁.er = r'.er) :
    ∃ R, Res L D (r', ℓ) R ∧ ∀ v, w ≤ v → v ⊩ R ≤ʳ r := by
  obtain ⟨R', hR', hle⟩ := ResC.up hD hfun h₁ (ResF.keep (q := (r, ℓ)))
  obtain ⟨R, hR, e⟩ := ResF.comm he hR'
  exact ⟨R, hR, fun v hv => leR_trans (leR_of_er_eq e.symm) (leR_mono (leHf_leR hle) hv)⟩

end Pure

section Iris

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc]
  [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- **(REFRESH)**: `CurCap n K → K ∗ aliveD u ∗ CertAt⁺ u ℓ r ⊢ upd (K ∗ ∃ r' r₁ L D, ⌜r₁.er = r'.er⌝ ∧
    (CertAt⁺ₙ u ℓ r' ∗ evLog L D ∗ fact (ResC · L D (r, ℓ) r₁)))`; no order between `r₁` and `r`. -/
theorem refresh {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [SeatReads GF (LCode Loc K B) Loc interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    [IslandsIdx GF (LCode Loc K B) interp] [IslandsFin GF (LCode Loc K B) interp]
    {n : Nat} {Kc : Cp GF (LCode Loc K B) interp} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B}
    (hK : CurCap n Kc) :
    Kc.tok ∗ aliveD u ∗ CertAtR (interp := interp) u ℓ r ⊢
      upd (interp := interp) iprop(Kc.tok ∗ ∃ (r' r₁ : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom),
        ⌜r₁.er = r'.er⌝ ∧ (CertAtRN (interp := interp) n u ℓ r' ∗ evLog (GF := GF) Zs Ds ∗
          fact (fun w => ResC w (finOf Zs) (· ∈ Ds) (r, ℓ) r₁))) := by
  unfold CertAtR CertAtRN CertAtG
  iintro ⟨HK, #Ha, %r₀, %m, %q, %f, %Zs, %Ds, %d₀, %⟨-, hR⟩, #Hr, #Hc, #Hl⟩
  ihave #Hv := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ihave #Hal := (aliveD_alive (GF := GF) (C := LCode Loc K B) (Finset.mem_insert_self r₀.atom d₀)) $$ Hv
  imod (IslandsIdx.fz_cur (interp := interp) (n := n) (m := m) (K := Kc) (r := r₀) (q := q) (f := f) hK.1
    (by rw [hK.2]; exact List.not_mem_nil)) $$ [HK Hal Hr]
    with ⟨HK, %c, %f', %Zs', %Ds', %Q, %C', %hreq, #Hr', #Hl', #Hf⟩
  · isplitl [HK]; iexact HK; isplitl []; iexact Hal; iexact Hr
  ihave #Hll := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl']
  · isplitl []; iexact Hl; iexact Hl'
  imod (evLog_fun (interp := interp)) $$ Hll with #Hfun
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (ν := fun _ => ∀ t c₁ c₂, finOf (Zs ++ Zs') t c₁ → finOf (Zs ++ Zs') t c₂ → c₁ = c₂) fun _ h => h) $$ Hfun
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hll
  ihave %hd := (alive_not_dead (GF := GF) (C := LCode Loc K B)) $$ [Hv Hn]
  · isplitl []; iexact Hv; iexact Hn
  imodintro
  ihave Hw := (fact_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)) $$ Hf
  ihave Hx := (now_mono (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (μ := fun w => ∃ r' r₁, (ReadsP (finOf (Zs ++ Zs')) (· ∈ Ds ++ Ds') c d₀ (r', ℓ) ∧ r₁.er = r'.er) ∧
      ∀ v, w ≤ v → ResC v (finOf (Zs ++ Zs')) (· ∈ Ds ++ Ds') (r, ℓ) r₁)
    fun _ h => refresh_pure hfun (fun a ha => hd a (Finset.mem_insert_of_mem ha)) hR h.1 h.2 hreq) $$ Hw
  ihave Hx' := (now_exists2_pure (GF := GF) (C := LCode Loc K B)) $$ Hx
  icases Hx' with ⟨%r', %r₁, %⟨hR', he⟩, Hx⟩
  ihave Hfa := (fact_of_now (GF := GF) (C := LCode Loc K B)) $$ Hx
  isplitl [HK]
  · iexact HK
  iexists r', r₁, Zs ++ Zs', Ds ++ Ds'
  isplit
  · ipureintro; exact he
  isplitl []
  · iexists r₀, n, c, f', Zs ++ Zs', Ds ++ Ds', d₀
    isplit
    · ipureintro; exact ⟨fun _ h => (Option.some.inj h).symm ▸ rfl, hR'⟩
    · isplitl []; iexact Hr'; isplitl []; iexact Hc; iexact Hll
  isplitl []
  · iexact Hll
  · iexact Hfa

/-- While `u` lives, `ρ` is below `U` for readers. -/
def lerR (u : Finset Atom) (ρ U : Share CAtom K B) : T := fact fun w => (∀ b ∈ u, b ∉ w.dead) → w ⊩ ρ ≤ʳ U

/-- The share over `CertAtG true n?`: `shrDR none` is the switched share, `shrDR (some n)` the paper's `shrDₙ`. -/
def shrDR {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] (n? : Option Nat) (U : Share CAtom K B) (u : Finset Atom)
    (ℓ : Loc) : T :=
  iprop(∃ r, CertAtG (interp := interp) true n? u ℓ r ∗ lerR (GF := GF) (Loc := Loc) u r U)

instance lerR_persistent {u : Finset Atom} {ρ U : Share CAtom K B} :
    Persistent (lerR (GF := GF) (Loc := Loc) u ρ U) := by unfold lerR; infer_instance

instance lerR_affine {u : Finset Atom} {ρ U : Share CAtom K B} :
    Affine (lerR (GF := GF) (Loc := Loc) u ρ U) := by unfold lerR; infer_instance

instance shrDR_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp] {n? : Option Nat} {U : Share CAtom K B} {u : Finset Atom} {ℓ : Loc} :
    Persistent (shrDR (interp := interp) n? U u ℓ) := by unfold shrDR; infer_instance

theorem lerR_trans {u : Finset Atom} {R r U : Share CAtom K B} :
    fact (fun v => v ⊩ R ≤ʳ r) ∗ lerR (GF := GF) (Loc := Loc) u r U ⊢ lerR u R U := by
  unfold lerR
  exact fact_sep'.trans (fact_mono fun _ h hu => leR_trans h.1 (h.2 hu))

/-- (REF-BOUND): `CurCap n K → K ∗ aliveD u ∗ shrDR none U u ℓ ⊢ upd (K ∗ shrDR (some n) U u ℓ)`. -/
theorem ref_bound {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [SeatReads GF (LCode Loc K B) Loc interp] [IslandsIdxTok GF (LCode Loc K B) interp]
    [IslandsIdx GF (LCode Loc K B) interp] [IslandsFin GF (LCode Loc K B) interp]
    {n : Nat} {Kc : Cp GF (LCode Loc K B) interp} {U : Share CAtom K B} {u : Finset Atom} {ℓ : Loc}
    (hK : CurCap n Kc) :
    Kc.tok ∗ aliveD u ∗ shrDR (interp := interp) none U u ℓ ⊢
      upd (interp := interp) iprop(Kc.tok ∗ shrDR (interp := interp) (some n) U u ℓ) := by
  unfold shrDR
  iintro ⟨HK, #Ha, %r, #Hc, #Hle⟩
  imod (refresh (interp := interp) (r := r) hK) $$ [HK Ha Hc]
    with ⟨HK, %r', %r₁, %Zs, %Ds, %he, #Hc', #Hl, #Hf⟩
  · isplitl [HK]; iexact HK; isplitl []; iexact Ha; iexact Hc
  imod (evLog_fun (interp := interp)) $$ Hl with #Hfun
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (ν := fun _ => ∀ t c₁ c₂, finOf Zs t c₁ → finOf Zs t c₂ → c₁ = c₂) fun _ h => h) $$ Hfun
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl
  ihave Hw0 := (fact_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)) $$ Hf
  ihave Hw := (log_now_sep_now (GF := GF) (C := LCode Loc K B)) $$ [Hn Hw0]
  · isplitl []; iexact Hn; iexact Hw0
  ihave Hx := (now_mono (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (μ := fun w => ∃ R, Res (finOf Zs) (· ∈ Ds) (r', ℓ) R ∧ ∀ v, w ≤ v → v ⊩ R ≤ʳ r)
    fun _ h => bound_pure h.1 hfun h.2 he) $$ Hw
  ihave Hx' := (now_exists1_pure (GF := GF) (C := LCode Loc K B)) $$ Hx
  icases Hx' with ⟨%R, %hRes, Hx⟩
  ihave Hfa := (fact_of_now (GF := GF) (C := LCode Loc K B)) $$ Hx
  ihave Hle' := (lerR_trans (GF := GF) (Loc := Loc) (u := u) (R := R) (r := r) (U := U)) $$ [Hfa Hle]
  · isplitl [Hfa]; iexact Hfa; iexact Hle
  ihave Hc'' := (cert_res (interp := interp) (n? := some n) hRes) $$ [Ha Hl Hc']
  · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  imodintro
  isplitl [HK]
  · iexact HK
  iexists R
  isplitl [Hc'']
  · iexact Hc''
  · iexact Hle'

end Iris

end BorrowCheck.BL.ResCore
