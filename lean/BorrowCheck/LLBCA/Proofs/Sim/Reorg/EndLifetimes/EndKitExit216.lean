module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InsertBotBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LandingFwd224
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HideShrHeads356

/-!
# The End kit across the live steps of the exit pass (round m216A)

`Env.ExitLiveStepCarryE_m115I` (the step contract of the End exit's pass) returns
`Env.EndKit_m196C D Δ Γ Ω → Env.EndKit_m196C D Δ Γ Ω'` since round m216A, so that the kit is read
from the rows `Env.SimKitOpen.bridge` / `fksVA` once, at the START of the exit pass
(`end_pins_exit_carry_of`), instead of at its end. `Env.exitLiveStepCarryE_all` proves the new
conclusion step kind by step kind with the lemmas below. A half of the kit that is not yet proved
across a step kind is a NAMED residue: it is read at that step's target from the rows
(`Env.SimInvariantPending.endKit_bridge_m200B`), inside the existing rows' use; no new row.
Round m224B: landing and promise at LOWER, ActLOWER, DEMOTE and WRAP-V, the kill-step half and
F‴ₕ at LOWER and WRAP-V are proved (`Reorg/LandingFwd224.lean`); left: F‴ₕ at NORM, ActNORM,
ActLOWER and at an activated WRAP in the current frame (no crossing clause there).
Round m233A (round C5 of `reports/bc3-wI-m230.md`): those four are proved — the step relations
record, in the current frame, (CF) (`Env.CrossNonSubj_m230I`: the borrows crossed above the written
node are no subjects of the hidden gate; the WRAP: or the kept form), and
`Env.FksViewHidUnprot_m112D.wrapBackCF_m230I` / `…sameFoldCF_m230I` give F‴ₕ. **No step kind of the
exit pass reads the rows any more**; the rows are read once, at the pass's start.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A read in the content of a container read at `Q`. -/
theorem EnvRead.inContent_m216A {Ω : Env} {i : Nat} {root K c x : Value} {Q S : PathElems}
    {e₀ : PathElem} (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hc : K.childAt e₀ = some c) (h : EnvRead Ω ⟨i, Q ++ e₀ :: S⟩ x) : Read c S x := by
  cases h with
  | base hl' hr =>
      cases Option.some.inj (hl'.symm.trans hl)
      obtain ⟨m, hm, hmS⟩ := Read.split hr
      cases Read.det hm hK
      obtain ⟨c₁, hc₁, hS⟩ := Read.cons_iff.mp hmS
      rw [hc] at hc₁
      cases hc₁
      exact hS

/-- **A crossed borrow of a write in the content of a container** (`K`, typed: its BC view does not
    read its content) keeps its BC view, or lies in the content, above the written node. -/
theorem EnvWrite.crossedInContent_m216A {Ω Ω₁ : Env} {i : Nat} {root K new : Value}
    {Q P : PathElems} {e₀ : PathElem} (hw : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new Ω₁)
    (hl : Ω.lookup i = some root) (hK : Read root Q K) (hct : K.IsContentContainer)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w₀ w : Value} {S : PathElems}
    (hq₁ : EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (h₀ : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀))
    (hπ : (⟨i, Q ++ e₀ :: P⟩ : Path) = q ++ (.deref :: S)) :
    w.toBC = w₀.toBC ∨ ∃ S', q = ⟨i, Q ++ e₀ :: S'⟩ ∧ P = S' ++ .deref :: S := by
  obtain ⟨p, Q'⟩ := q
  have hπp : i = p := congrArg Path.pos hπ
  have hπ' : Q ++ e₀ :: P = Q' ++ .deref :: S := congrArg Path.projs hπ
  subst hπp
  by_cases hkept : ∃ w₁, EnvRead Ω ⟨i, Q'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₁) ∧ w.toBC = w₁.toBC
  · obtain ⟨w₁, h₁, he⟩ := hkept
    cases EnvRead.det h₀ h₁
    exact .inl he
  · rcases EnvWrite.mutBorrow_notKept_cases hw hl rfl hK hct hq₁ hkept with
      ⟨S'', hq, -⟩ | ⟨-, -, S₀, S', -, -, hqS⟩
    · exfalso
      have h1 : Q' = (Q ++ e₀ :: P) ++ S'' := congrArg Path.projs hq
      have h2 := congrArg List.length h1
      have h3 := congrArg List.length hπ'
      simp only [List.length_append, List.length_cons] at h2 h3
      omega
    · change Q' = Q ++ e₀ :: S' at hqS
      subst hqS
      refine .inr ⟨S', rfl, ?_⟩
      simpa using hπ'

/-- **`Env.CurHiddenPinned2V` across a single-binding write**, reducing to borrows at or below the
    written position (borrows elsewhere or strictly above the write are preserved unconditionally
    by `Write.read_back_nonext` and `Write.head_cons`). -/
theorem Env.CurHiddenPinned2V.writeOfSub_m216A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {x : String} {root out old nt : Value} {W : PathElems}
    (h : Env.CurHiddenPinned2V Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root W old) (hw : Write root W nt out)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hsub : ∀ (U : PathElems) (ℓ : LoanId) (α₀ b : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nt U (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) →
      out.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) (W ++ U) →
      ¬ Ω.OutsideCurFrame ⟨i, W ++ U⟩ →
      b ∈ Ω.hidden → b ∈ Env.prot Γ Ω) :
    Env.CurHiddenPinned2V Γ (Ω.update i out) := by
  have hprot : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : ∀ b, (Ω.update i out).chain b = Ω.chain b := fun b =>
    Env.chain_congr_perm (fun a => by rw [hhid]) hanc b
  have hlen := Env.curFrame_bindings_length_update Ω i out
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro ⟨p, S⟩ ℓ α₀ b τ0 τp w hrd hcur hpin hb
  rw [hprot]
  rw [hhid] at hb
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨p, S⟩ := by
    intro ho
    apply hcur
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hlen]
  obtain ⟨x', root', hget', hal⟩ := hpin
  rw [hch b] at hal
  by_cases hpi : p = i
  · subst hpi
    have hget_i : (Ω.update p out).bindings[p]? = some (.named x, out) := by
      rw [hbind, List.getElem?_set_self hlt]
    change (Ω.update p out).bindings[p]? = some (.named x', root') at hget'
    rw [hget_i] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    have hlook_i : (Ω.update p out).lookup p = some out := by simp [Env.lookup, hget_i]
    have hrd' : Read out S (.mutBorrow ℓ α₀ (some b) τ0 τp w) := by
      cases hrd with
      | base hl' hr' =>
          rw [hlook_i] at hl'
          cases hl'
          exact hr'
    by_cases hS : ∀ U, S ≠ W ++ U
    · obtain ⟨r, hr₀, hrel⟩ := hw.read_back_nonext hr hS hrd'
      obtain ⟨w₀, hr₀'⟩ : ∃ w₀, Read root S (.mutBorrow ℓ α₀ (some b) τ0 τp w₀) := by
        rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
        · exact ⟨w, hr₀⟩
        · cases T with
          | nil => exact (hS [] (by simpa using hWT.symm)).elim
          | cons e₁ T' =>
              obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
              exact ⟨w₀, hr₀⟩
      have hal₀ : root.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) S := by
        intro P₁ e₁ P₂ y₁ hP₁ hy hbl
        have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ =>
          hS (U₁ ++ e₁ :: P₂) (by rw [hP₁, hU₁, List.append_assoc])
        obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
        refine hal P₁ e₁ P₂ y' hP₁ hy' ?_
        rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
        · exact hbl
        · cases T' with
          | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
          | cons e₂ T'' => exact ((Write.head_cons hwT).1 _).mpr hbl
      exact h ⟨p, S⟩ ℓ α₀ b τ0 τp w₀ (.base (by simp [Env.lookup, hget]) hr₀') hcur₀
        ⟨x, root, hget, hal₀⟩ hb
    · push Not at hS
      obtain ⟨U, rfl⟩ := hS
      obtain ⟨m, hm, hmU⟩ := hrd'.split
      cases Read.det hm hw.readback
      exact hsub U ℓ α₀ b τ0 τp w hmU hal hcur₀ hb
  · have hget_ne : (Ω.update i out).bindings[p]? = Ω.bindings[p]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hpi)]
    have hget₀ : Ω.bindings[p]? = some (.named x', root') := hget_ne.symm.trans hget'
    have hrd₀ : EnvRead Ω ⟨p, S⟩ (.mutBorrow ℓ α₀ (some b) τ0 τp w) := by
      cases hrd with
      | base hl' hr' =>
          rw [Env.lookup_update_ne (Ne.symm hpi)] at hl'
          exact .base hl' hr'
    exact h ⟨p, S⟩ ℓ α₀ b τ0 τp w hrd₀ hcur₀ ⟨x', root', hget₀, hal⟩ hb

/-- **`Env.CurHiddenPinned2V` across a same-children node rewrite** that is not a live mutable
    borrow and never weakens `PinBlocks`. Covers all non-ActMAT cascade steps. -/
theorem Env.CurHiddenPinned2V.sameChild_m216A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {x : String} {root out old nt : Value} {W : PathElems}
    (h : Env.CurHiddenPinned2V Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root W old) (hw : Write root W nt out)
    (hc : ∀ e, nt.childAt e = old.childAt e)
    (hpb : ∀ H, old.PinBlocks H → nt.PinBlocks H)
    (hnew : ∀ ℓ α₀ a τ0 τp w, nt ≠ .mutBorrow ℓ α₀ (some a) τ0 τp w)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ (Ω.update i out) := by
  refine h.writeOfSub_m216A hget hr hw hhid hanc fun U ℓ α₀ b τ0 τp w hmU hal hcur hb => ?_
  cases U with
  | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hnew _ _ _ _ _ _)
  | cons e U' =>
      obtain ⟨c, hce, hcU⟩ := Read.cons_iff.mp hmU
      have hr₀ : Read root (W ++ e :: U') (.mutBorrow ℓ α₀ (some b) τ0 τp w) :=
        hr.append (Read.cons_iff.mpr ⟨c, (hc e).symm.trans hce, hcU⟩)
      have hal₀ : root.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) (W ++ e :: U') := by
        intro P₁ e₁ P₂ y₁ hP₁ hy hbl
        rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
        · cases R with
          | nil =>
              rw [List.append_nil] at hR
              subst hR
              cases Read.det hy hr
              exact hal P₁ e U' nt rfl hw.readback (hpb _ hbl)
          | cons e₂ R' =>
              subst hR
              simp only [List.cons_append, List.cons.injEq] at hR'
              obtain ⟨rfl, -⟩ := hR'
              obtain ⟨m, hm, hmR⟩ := hy.split
              cases Read.det hm hr
              obtain ⟨c₁, hc₁, hR₁⟩ := Read.cons_iff.mp hmR
              have hy' : Read out (W ++ e :: R') y₁ :=
                hw.readback.append (Read.cons_iff.mpr ⟨c₁, (hc e).trans hc₁, hR₁⟩)
              exact hal (W ++ e :: R') e₁ P₂ y₁ hP₁ hy' hbl
        · cases R with
          | nil =>
              rw [List.append_nil] at hR
              subst hR
              cases Read.det hy hr
              exact hal W e U' nt rfl hw.readback (hpb _ hbl)
          | cons e₂ R' =>
              have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ => by
                have h1 := congrArg List.length hU₁
                have h2 := congrArg List.length hR
                simp only [List.length_append, List.length_cons] at h1 h2
                omega
              obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
              refine hal P₁ e₁ P₂ y' hP₁ hy' ?_
              rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
              · exact hbl
              · cases T' with
                | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
                | cons e₃ T'' => exact ((Write.head_cons hwT).1 _).mpr hbl
      exact h ⟨i, W ++ e :: U'⟩ ℓ α₀ b τ0 τp w (.base (by simp [Env.lookup, hget]) hr₀) hcur
        ⟨x, root, hget, hal₀⟩ hb

/-- **`Env.CurHiddenPinned2V` across inserting a shared loan wrapper** (`ActMAT`). -/
theorem Env.CurHiddenPinned2V.insertShrLoan_m475B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {x : String} {root out c : Value} {W : PathElems} {ℓs : LoanId} {ρ : Option Lifetime}
    (h : Env.CurHiddenPinned2V Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root W c) (hw : Write root W (.shrLoan true ℓs ρ c) out)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.CurHiddenPinned2V Γ (Ω.update i out) := by
  refine h.writeOfSub_m216A hget hr hw hhid hanc fun U ℓ α₀ b τ0 τp w hmU hal hcur hb => ?_
  cases U with
  | nil => cases Read.det (.base rfl rfl) hmU
  | cons e U' =>
      obtain ⟨d, hde, hdU⟩ := Read.cons_iff.mp hmU
      cases e with
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hde
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hde
          subst hde
          have hr₀ : Read root (W ++ U') (.mutBorrow ℓ α₀ (some b) τ0 τp w) := hr.append hdU
          have hal₀ : root.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) (W ++ U') := by
            intro P₁ e₁ P₂ y₁ hP₁ hy hbl
            rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
            · subst hR
              obtain ⟨m, hm, hmR⟩ := hy.split
              cases Read.det hm hr
              exact hal (W ++ .loan :: R) e₁ P₂ y₁ (by simp [hR'])
                (hw.readback.append (Read.cons_iff.mpr ⟨c, rfl, hmR⟩)) hbl
            · cases R with
              | nil =>
                  rw [List.append_nil] at hR
                  subst hR
                  cases Read.det hy hr
                  exact hal (W ++ [.loan]) e₁ P₂ c (by simp [hR'])
                    (hw.readback.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)) hbl
              | cons e₂ R' =>
                  have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ => by
                    have h1 := congrArg List.length hU₁
                    have h2 := congrArg List.length hR
                    simp only [List.length_append, List.length_cons] at h1 h2
                    omega
                  obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
                  refine hal P₁ e₂ (R' ++ .loan :: U') y' (by rw [hR]; simp) hy' ?_
                  rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
                  · exact hbl
                  · cases T' with
                    | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
                    | cons e₃ T'' => exact ((Write.head_cons hwT).1 _).mpr hbl
          exact h ⟨i, W ++ U'⟩ ℓ α₀ b τ0 τp w (.base (by simp [Env.lookup, hget]) hr₀) hcur
            ⟨x, root, hget, hal₀⟩ hb

/-- **F‴ₕ across a wrap at `π` whose crossed borrows are non-subjects** (round m233A, ported from m230I's kernel-checked
    `Tests/M230IQCurCScratch.lean`; the current-frame twin
    of the second conjunct of `Env.endKS_wrapBack_m216A`: the crossing transfer is replaced by
    (CF), `Env.CrossNonSubj_m230I`). -/
theorem Env.FksViewHidUnprot_m112D.wrapBackCF_m230I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {new : Value} {e₁ : PathElem}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hw : EnvWrite Ω π new Ω₁)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = π ++ (e₁ :: T') ∧
        EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding (π ++ T') a → Ω₁.InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ new w')))
    (hCF : Env.CrossNonSubj_m230I Γ Ω π) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ := by
  have hu : Ω₁.upConstraints = Ω.upConstraints := by obtain ⟨-, -, rfl⟩ := hw; rfl
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω := Env.hctx_congr (fun x => by rw [hhid]) hanc hu
  have hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω₁ α₀ := fun α₀ η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc α₀]
  intro q ℓ α₀ a τ0 τp w hr _ hne hcase
  rw [hctx]
  rcases hback q ℓ α₀ (some a) τ0 τp w hr with ⟨T', rfl, h₀, hIFH⟩ |
    ⟨hnb, w₀, h₀, rfl | ⟨P₂, hπ, hW⟩⟩
  · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath (π ++ T') := fun hv =>
        h3' (And.left ((hV _ ℓ α₀ a τ0 τp w h₀ hv).2 h2'))
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inl ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch α₀) (fun β h => hIFH β h) hc)⟩)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath (π ++ T') := fun hv => (hV _ ℓ α₀ a τ0 τp w h₀ hv).1 h2'
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch a) (fun β h => hIFH β h) hc)⟩)
  · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => h3' (And.left ((hV _ ℓ α₀ a τ0 τp w h₀ hv).2 h2'))
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inl ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch α₀)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => (hV _ ℓ α₀ a τ0 τp w h₀ hv).1 h2'
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch a)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)
  · exfalso
    rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hi := (hCF q (.deref :: P₂) ℓ α₀ (some a) τ0 τp w₀ hπ (by simp) h₀).1
        (List.mem_toFinset.mp h2') h3'
      exact h5 (Env.InsideFoldedHidingChain.transport (hch α₀)
        (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h) hi)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hi := (hCF q (.deref :: P₂) ℓ α₀ (some a) τ0 τp w₀ hπ (by simp) h₀).2
        a rfl (List.mem_toFinset.mp h2') h3'
      exact h5 (Env.InsideFoldedHidingChain.transport (hch a)
        (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h) hi)

/-- (round m468A: the `Value.SameFoldK_m468A` form of `sameFoldCF_m230I`) **F‴ₕ across a write of a node with the same fold data whose crossed borrows are
    non-subjects** (NORM, ActNORM, ActLOWER, LOWER, DEMOTE in the current frame: the twin of the
    second conjunct of `Env.endKS_K_m468A` with (CF) in place of the crossing transfer). -/
theorem Env.FksViewHidUnprot_m112D.sameFoldCF_K_m468A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hCF : Env.CrossNonSubj_m230I Γ Ω π) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ := by
  have hu : Ω₁.upConstraints = Ω.upConstraints := by obtain ⟨-, -, rfl⟩ := hw; rfl
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω := Env.hctx_congr (fun x => by rw [hhid]) hanc hu
  have hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  intro q ℓ α₀ a τ0 τp w hq _ hne hcase
  have hifhc : ∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y := fun y =>
    Env.InsideFoldedHidingChain.transport
      (fun η hη => by rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc y])
      (hw.insideFoldedHiding_fwd_K_m468A hr hs q)
  rw [hctx]
  rcases hw.mutBorrow_cases_K_m468A hr hs hq with he | h₀ | ⟨w₀, S, h₀, hπ, hW⟩
  · exact absurd he (hnew _ _ _ _ _ _)
  · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => h3' (And.left ((hV _ ℓ α₀ a τ0 τp w h₀ hv).2 h2'))
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inl ⟨h2', h3', fun hc => h5 (hifhc α₀ hc)⟩)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => (hV _ ℓ α₀ a τ0 τp w h₀ hv).1 h2'
      exact hfv _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inr ⟨h2', h3', fun hc => h5 (hifhc a hc)⟩)
  · exfalso
    rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      exact h5 (hifhc α₀ ((hCF q (.deref :: S) ℓ α₀ (some a) τ0 τp w₀ hπ (by simp) h₀).1
        (List.mem_toFinset.mp h2') h3'))
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      exact h5 (hifhc a ((hCF q (.deref :: S) ℓ α₀ (some a) τ0 τp w₀ hπ (by simp) h₀).2
        a rfl (List.mem_toFinset.mp h2') h3'))


/-- **F‴ₕ across a write of a node with the same fold data whose crossed borrows are
    non-subjects** (NORM, ActNORM, ActLOWER, LOWER, DEMOTE in the current frame: the twin of the
    second conjunct of `Env.endKS_sameFold_m216A` with (CF) in place of the crossing transfer). -/
theorem Env.FksViewHidUnprot_m112D.sameFoldCF_m230I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hCF : Env.CrossNonSubj_m230I Γ Ω π) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ :=
  Env.FksViewHidUnprot_m112D.sameFoldCF_K_m468A hfv hV hr hw hs.toK_m468A hhid hanc hnew hCF

/-- **The End kit across the terminal `⊥`-WRAP** (`Env.ExitWrapStep`). Landing and promise:
    proved (`Env.landingOuter_botWrap_m196C`). Kill-step half (KS-a, KS-b): proved
    (`Env.endKS_wrapBack_m216A` on `EnvWrite.insertBot_back`): a crossed borrow above the content
    container keeps its BC view (`EnvWrite.crossedInContent_m216A`), inside it the field arm crosses
    no mutable borrow (F-N) and the activated arm in an outer frame records the kept form
    (`Env.ActCrossKeptT_m131A.transfer_m213A`). F‴ₕ: proved for the field arm and for an activated
    arm in an outer frame; for an activated arm in the current frame since round m233A: the step
    records the kept form or (CF) there (`Env.ActCrossKC_m233A`), and (CF) gives F‴ₕ
    (`Env.FksViewHidUnprot_m112D.wrapBackCF_m230I`). No row is read (the former residue read row
    `fksVA` at the target, through a hypothesis `hinv'` now removed). -/
theorem Env.EndKit_m196C.exitWrap_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hw : Env.ExitWrapStep D Δ Γ Ω Ω') :
    Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -, -⟩ := hw.facts hcore hpre
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hV := hcore.visNS_m216A
  /- the write and the crossing facts of either arm -/
  obtain ⟨i, root, out, Q, K, K', e₀, P, c, c', old, τ_b, hl, hK, hwKr, hct, hc, hc', hrc, hwK₁,
      rfl, hcr⟩ : ∃ (i : Nat) (root out : Value) (Q : PathElems) (K K' : Value) (e₀ : PathElem)
      (P : PathElems) (c c' old : Value) (τ_b : BC.Ty),
      Ω.lookup i = some root ∧ Read root Q K ∧ Write root Q K' out ∧ K.IsContentContainer ∧
      K.childAt e₀ = some c ∧ K'.childAt e₀ = some c' ∧ Read c P old ∧
      Write K (e₀ :: P) (.bot (some old) τ_b) K' ∧ Ω' = Ω.update i out ∧
      ((∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        Env.ActCrossKC_m233A D Δ Γ Ω i c c' P ⟨i, Q ++ e₀ :: P⟩) := by
    rcases hw with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -,
        hrc, hwP, -, -, -, -, -, -, -, -, -, hkept, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -, hrK,
        hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hnc, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, hcur, -, hrK,
        hwK, -, ⟨-, hrc, hwP, -⟩, -, -, hcf, rfl⟩
    · obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      have hc' : (u.actSet c').childAt .loan = some c' := by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.childAt]
        | activatedResLoan => simp [Value.actSet, Value.childAt]
        | _ => simp [Value.actStored] at hs
      obtain ⟨-, -, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
      exact ⟨i, root, out, Q, u, u.actSet c', .loan, P, c, c', n, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, hctK, hc, hc', hrc, hwu, rfl, .inr hkept⟩
    · have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      exact ⟨i, root, out, Q, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ,
        .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ, .field k, P, vs[k], f', c, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hk], by simp [Value.childAt, hk], hrc,
        .fieldAdt rfl hget' rfl rfl hwP, rfl,
        .inl fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP => hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP⟩
    · /- round m247A: the current-frame crossing arm records (CF), the second half of
         `Env.ActCrossKC_m233A` (its outer half is vacuous) -/
      have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      exact ⟨i, root, out, Q, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ,
        .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ, .field k, P, vs[k], f', c, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hk], by simp [Value.childAt, hk], hrc,
        .fieldAdt rfl hget' rfl rfl hwP, rfl, .inr ⟨fun h => absurd h hcur, fun _ => .inr hcf⟩⟩
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwKr
  have hrAll : Read root (Q ++ e₀ :: P) old := hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩)
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ (.bot (some old) τ_b) (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwKr) rfl
  have hland := Env.landingOuter_botWrap_m196C hk.loansLandedOuter hk.promiseLandedOuter hr hww
    (fun a => by rw [hhid]) hanc'
  /- the crossing transfer, in a class of borrows where the activated arm's clause applies -/
  have hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      ⟨i, Q ++ e₀ :: P⟩ = q ++ (.deref :: S) →
      ((∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hcl b ht
    rcases hww.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
    · unfold HasType at ht ⊢
      rw [he]
      exact ht
    · have hr₀ : Read c S' (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) :=
        EnvRead.inContent_m216A hl hK hc h₀
      have hr₁ : Read c' S' (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
        EnvRead.inContent_m216A hl₁ hK' hc' hq
      rcases hcl with hnc | hkt
      · exact absurd hr₀ (hnc S' S ℓ α₀ (some a) τ0 τp w₀ hP)
      · exact hkt.transfer_m213A hP hr₀ hr₁ b ht
  have hpos : ∀ (q : Path) (S : PathElems), (⟨i, Q ++ e₀ :: P⟩ : Path) = q ++ (.deref :: S) →
      q.pos = i := fun q S h => (congrArg Path.pos h).symm
  have hs := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hV hww hhid hanc'
    (fun q ℓ α₀ α τ0 τp w' hq => (Call.EnvWrite.insertBot_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ ⟨ho, _⟩ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ
      (hcr.imp id fun h => h.1 (by
        unfold Env.OutsideCurFrame at ho
        rw [hpos q S hπ] at ho
        exact ho)))
  refine ⟨hland.1, hland.2, hs.1, ?_, hk.curHiddenPinned2V.writeBlocker hww
    (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
    (fun a => by rw [hhid]) hanc'⟩
  by_cases hfr : Ω.curFrame.bindings.length ≤ i
  · exact hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ _ =>
      hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ (hcr.imp id fun h => h.1 hfr)
  · rcases hcr with hnc | hkc
    · exact hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ _ =>
        hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ (.inl hnc)
    rcases hkc.2 hfr with hkt | hcf
    · exact hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ _ _ =>
        hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ (.inr hkt)
    · /- round m233A: an activated WRAP in the current frame records (CF): its crossed borrows
         are no subjects of the hidden gate -/
      exact hk.fksViewHidUnprot.wrapBackCF_m230I hV hww hhid hanc'
        (fun q ℓ α₀ α τ0 τp w' hq => (Call.EnvWrite.insertBot_back hr hww hq).imp
          (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id) hcf

/-- (round m468A: the `Value.SameFoldK_m468A` form of `endKS_inContent_m216A`) **The kill-step half across a rewrite of one node in a container's content** (the cascade:
    LOWER, NORM, ActLOWER, DEMOTE in a folded value's field, ActNORM in an activated node's
    content): a node with the same fold data, no live mutable borrow, written at `P` below the
    container `K` read at `Q`. KS-a / KS-b from the crossing transfer in an outer frame
    (`hclKS`); F‴ₕ given the crossing transfer in any frame (the hypothesis of the second
    conjunct). -/
theorem Env.endKS_inContent_K_m468A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root out K K' c c' old new : Value} {Q P : PathElems} {e₀ : PathElem}
    (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω) (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hwK : Write root Q K' out) (hct : K.IsContentContainer) (hc : K.childAt e₀ = some c)
    (hc' : K'.childAt e₀ = some c') (hrc : Read c P old) (hwK₁ : Write K (e₀ :: P) new K')
    (hs : old.SameFoldK_m468A new) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hclKS : Ω.curFrame.bindings.length ≤ i →
      ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.SimKitKS D Δ Γ [] (Ω.update i out) ∧
      ((∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out)) := by
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwK
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old :=
    .base hl (hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwK) rfl
  /- a crossed borrow keeps its BC view or is in the content, where the clause applies -/
  have hcross : ∀ (G : Prop), (G → ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
      ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        ⟨i, Q ++ e₀ :: P⟩ = q ++ (.deref :: S) → Write w₀ S new w → (q.pos = i → G) →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro G hcl q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW hG b ht
    rcases hw.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
    · unfold HasType at ht ⊢
      rw [he]
      exact ht
    · exact hcl (hG rfl) S' S ℓ α₀ a τ0 τp w₀ w hP (EnvRead.inContent_m216A hl hK hc h₀)
        (EnvRead.inContent_m216A hl₁ hK' hc' hq) hW b ht
  have hss := Env.endKS_K_m468A hks hfv hV hr hw hs hhid hanc hnew
    fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ =>
      hcross _ hclKS q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW fun hp => by
        unfold Env.OutsideCurFrame at ho
        rw [hp] at ho
        exact ho
  exact ⟨hss.1, fun hF => hss.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ =>
    hcross True (fun _ => hF) q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW fun _ => trivial⟩

/-- **The kill-step half across a rewrite of one node in a container's content** (the cascade:
    LOWER, NORM, ActLOWER, DEMOTE in a folded value's field, ActNORM in an activated node's
    content): a node with the same fold data, no live mutable borrow, written at `P` below the
    container `K` read at `Q`. KS-a / KS-b from the crossing transfer in an outer frame
    (`hclKS`); F‴ₕ given the crossing transfer in any frame (the hypothesis of the second
    conjunct). -/
theorem Env.endKS_inContent_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root out K K' c c' old new : Value} {Q P : PathElems} {e₀ : PathElem}
    (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω) (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hwK : Write root Q K' out) (hct : K.IsContentContainer) (hc : K.childAt e₀ = some c)
    (hc' : K'.childAt e₀ = some c') (hrc : Read c P old) (hwK₁ : Write K (e₀ :: P) new K')
    (hs : old.SameFold new) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hclKS : Ω.curFrame.bindings.length ≤ i →
      ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.SimKitKS D Δ Γ [] (Ω.update i out) ∧
      ((∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out)) :=
  Env.endKS_inContent_K_m468A hks hfv hV hl hK hwK hct hc hc' hrc hwK₁ hs.toK_m468A hhid hanc hnew hclKS

/-- A dead lifetime and `∅` compare both ways, in every variance (the converse of
    `BC.LftComp.of_deadToEmpty`; round m224B). -/
theorem BC.LftComp.of_emptyToDead_m224B {Θ : BC.LftCtx} (p : BC.Variance) {a a' : Option Lifetime}
    (h : a' = a ∨ (BC.LftDead Θ a ∧ a' = none)) : BC.LftComp Θ p a' a := by
  rcases h with rfl | ⟨hd, rfl⟩
  · cases p with
    | covariant => exact .reflOld rfl
    | contravariant => exact .reflOld rfl
    | invariant => exact ⟨.reflOld rfl, .reflOld rfl⟩
  · cases p with
    | covariant => exact .deadLe hd
    | contravariant => exact .deadLe (.emptyDead rfl)
    | invariant => exact ⟨.deadLe (.emptyDead rfl), .deadLe hd⟩

/-- **LOWER's written fold is BC-below the old one in every context killing more** (round m224B):
    the lowered header lifetimes are dead, hence still dead after any kill, and a dead lifetime and
    `∅` compare both ways (`BC.LftComp.of_emptyToDead_m224B`). -/
theorem Value.lowerHeader_subtype_back_m224B {Δ : TyVarCtx} {Θ : BC.LftCtx} {T₁ : String}
    {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ : List BC.Ty}
    {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl}
    (hT : D.HasTypeDecl T₁ T_d₁) (hlen : αs₁.length = αs'₁.length)
    (hcomp : ∀ j (hj : j < αs₁.length), αs'₁[j]'(hlen ▸ hj) = αs₁[j] ∨
      (BC.LftDead Θ αs₁[j] ∧ αs'₁[j]'(hlen ▸ hj) = none)) (b : Option Lifetime)
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC (Θ.killOpt b) Α
      (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).toBC := by
  have hH : BC.Subtype D Δ.toBC (Θ.killOpt b) Α (.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs₁)
      (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) := by
    refine .adtOld rfl rfl hT hlen.symm (fun j hj => ?_) rfl fun _ _ => BC.SubtypeMV.refl_self
    rcases hcomp j (hlen ▸ hj) with he | ⟨hd, he⟩
    · exact BC.LftComp.of_emptyToDead_m224B _ (.inl he)
    · exact BC.LftComp.of_emptyToDead_m224B _ (.inr ⟨hd.kill_mono b, he⟩)
  simpa only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-- **`loans_landed` (stored clause) across a current-frame update** (round m350B; moved above
    `Env.EndKit_m196C.cascadeStep_m216A` in round m446B): the stored
    clause reads the bindings outside the current frame, which an update of a current-frame binding
    keeps; the hiding chains are kept with the hidden lifetimes and the anchors. -/
theorem Env.LoansLandedOuter.updateCur_m350B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new : Value} (h : Env.LoansLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlen := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P' α₀ hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hlen ▸ hle
  have hji : j ≠ i := by omega
  rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  exact (h j x' r P' α₀ hb hlP hle₀ (hc.imp (hH α₀).mp id)).of_chain_kst (hC α₀)

/-- **`promise_landed` (stored clause) across a current-frame update** (round m350B; the twin of
    `Env.LoansLandedOuter.updateCur_m350B`). -/
theorem Env.PromiseLandedOuter.updateCur_m350B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new : Value} (h : Env.PromiseLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlen := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hlen ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hlen ▸ hle
  have hji : j ≠ i := by omega
  rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX
    (ha.imp (hH _).mp id)).of_chain (hC a)

/-- (round m475B) **The borrows of the target of an ActMAT**, in the form the End kit's and the
    gated forms' back-transports read (the twin of `EnvWrite.slrBack_m453B`). -/
theorem EnvWrite.matBack_m475B {E E' : Env} {π : Path} {ℓ : LoanId} {ρ : Option Lifetime}
    {c : Value} (hin : c.MatInert_m475B) (hr : EnvRead E π c)
    (hw : EnvWrite E π (.shrLoan true ℓ ρ c) E') :
    ∀ (q : Path) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p' : BC.Ty)
      (w' : Value), EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w') →
      (∃ T', q = π ++ (PathElem.loan :: T') ∧
        EnvRead E (π ++ T') (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w') ∧
        (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
        ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
          Write w P₂ (.shrLoan true ℓ ρ c) w')) := by
  intro q ℓ' α₀ α τ_p_0 τ_p' w' hq
  rcases EnvWrite.insertMat_back_m475B hr hw hq with ⟨R', rfl, hx₀⟩ | h
  · exact .inl ⟨R', rfl, hx₀, fun β hβ => EnvWrite.insideFoldedHiding_insertMat_m475B hin hr hw hβ⟩
  · exact .inr h

/-- **The End kit across one step of the live cascade.** Per step kind (round m216A):
    - DEMOTE: KS-a, KS-b and F‴ₕ proved (the relation's crossing transfer holds in every context
      and frame);
    - NORM (outer: no crossing in the field), ActNORM (outer: the kept form), ActLOWER (outer: the
      transfer in every context): KS-a, KS-b proved; F‴ₕ proved since round m233A: in an outer
      frame by the same crossing transfer, in the current frame by the step's (CF) clause
      (`Env.CrossNonSubj_m230I`, `Env.FksViewHidUnprot_m112D.sameFoldCF_m230I`);
    - LOWER: KS-a, KS-b and F‴ₕ proved since round m224B, any frame (a borrow crossed above the
      lowered fold changes its content's BC view by the header lowering, which is BC-below the
      old view in every killed context: the lowered lifetimes are dead, and a dead lifetime and
      `∅` compare both ways, `Value.lowerHeader_subtype_back_m224B`, `Write.subtype_back_le`);
    - landing and promise: proved at NORM and ActNORM (`Env.LoansLandedOuter.update_same_m98I`,
      `Env.PromiseLandedOuter.update_same_m203A`: a same-shape rewrite lowering a view to `∅`);
      since round m224B also at LOWER and ActLOWER (`Env.landingPair_fwd_m224B` with the
      skeleton transport `Value.HeadFwd_m224B.of_skel`: an anchor's type changes up to its
      `⊥`-skeleton) and at DEMOTE (`Env.LoansLandedOuter.updateCutAt_m224B`,
      `Env.PromiseLandedOuter.updateCutAt_m224B`: the demoted loan cuts the spines below it and
      is a soft subject landed in place, as the hard subject it was); since round m446B at NRAISE
      and SYNC-A by the current-frame transport (`Env.LoansLandedOuter.updateCur_m350B`,
      `Env.PromiseLandedOuter.updateCur_m350B`), with no skeleton clause (NRAISE-B / SYNC-B).
    No half reads the rows since round m233A (the former residue reader
    `Env.SimInvariantCore.endKitBridge_m216A` and the hypothesis `hcore'` are deleted). -/
theorem Env.EndKit_m196C.cascadeStep_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hst : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    Env.EndKit_m196C D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -⟩ := Env.ExitCascadeStep.facts hcore hpre hst
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hV := hcore.visNS_m216A
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hst
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A, ActLOWER-BA: SYNC-A's container (current frame) with ActLOWER-B's node -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, hrK, hwK, hs,
        hc, -, hrc, hwP, hr, hw, hwu, hcur, hcf, rfl⟩ := hAB.pos
      obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      have hc' : (u.actSet c').childAt .loan = some c' := by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.childAt]
        | activatedResLoan => simp [Value.actSet, Value.childAt]
        | _ => simp [Value.actStored] at hs
      have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
        (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
        (Value.SameFold.arbStored_m512A a τ_p β τ_f τ'_p τ'_f c₁) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
      have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
      refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
        hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
        hk.curHiddenPinned2V.sameChild_m216A hget hr hw
          (Value.SameFold.arbStored_m512A a τ_p β τ_f τ'_p τ'_f c₁).child
          (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
          (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
      have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (.base hl₀ hr) (.base hl₀ hw rfl)
        (Value.SameFold.arbStored_m512A a τ_p β τ_f τ'_p τ'_f c₁) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) hcf
    /- round m512A: ActLOWER-B (fold field, current frame) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, hcur, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, hcf, rfl⟩ := hAB
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS
      hk.fksViewHidUnprot hV (by simp [Env.lookup, hget]) hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hr := hrK.append (.fieldAdt rfl hget' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (π := ⟨i, Q ++ .field k :: P⟩) (.base hl₀ hr)
      (.base hl₀ hw rfl) (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  rotate_right 1
  · /- round m483A, ActNRAISE: SYNC-A's container (current frame) with NRAISE's node, as SYNC-A -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, hrK, hwK,
      hs, hc, -, hrc, hwP, hr, hw, hwu, hcur, hcf, rfl⟩ := hAR.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _).child
        (fun _ h => by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (.base hl₀ hr) (.base hl₀ hw rfl)
      (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  rotate_right 2
  · /- round m475B, ActMAT: a current-frame insertion below a visible activated reserved loan, as
       SLR-DEMOTE's (`Env.EndKit_m196C.exitSlr_m453B`) -/
    obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, -, -, -, -, -, -, hin, hrAll, hwAll, hcf,
      rfl⟩ := hAM.pos_m475B
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    have hr : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
    have hww : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) (Ω.update i out) :=
      .base hl hwAll rfl
    have hback := EnvWrite.matBack_m475B hin hr hww
    have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hV hww hhid hanc' hback
      (fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b' ht => by
        exfalso
        unfold Env.OutsideCurFrame at ho
        rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
        omega)
    exact ⟨hk.loansLandedOuter.updateCur_m350B hget hi hHid hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hi hHid hanc', hks.1,
      hk.fksViewHidUnprot.wrapBackCF_m230I hV hww hhid hanc' hback hcf,
      hk.curHiddenPinned2V.insertShrLoan_m475B hget hrAll hwAll hhid hanc'⟩
  rotate_right 1
  · /- round m468A, NUNFOLD: as NRAISE, the node keeping the children and hiding nothing
       (`Value.sameFoldK_unfold_m468A`) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, hcur, hcf, rfl⟩ := hNU
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_K_m468A (e₀ := .field k) (c' := f') hk.simKitKS
      hk.fksViewHidUnprot hV (by simp [Env.lookup, hget]) hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hr := hrK.append (.fieldAdt rfl hget' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw Value.sameFoldK_unfold_m468A.child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_K_m468A hV (π := ⟨i, Q ++ .field k :: P⟩) (.base hl₀ hr)
      (.base hl₀ hw rfl) Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  · /- round m477A, ActNUNFOLD: SYNC-A's container (current frame) with NUNFOLD's node -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, hd, τs, vs, φ, hget, hrK, hwK, hs,
      hc, -, hrc, hwP, hr, hw, hwu, -, -, hcur, hcf, rfl⟩ := hAU.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    have hss := Env.endKS_inContent_K_m468A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw Value.sameFoldK_unfold_m468A.child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_K_m468A hV (π := ⟨i, Q ++ .loan :: S⟩) (.base hl₀ hr)
      (.base hl₀ hw rfl) Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  rotate_right 4
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hcur, hcf,
      rfl⟩ := hNR
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS
      hk.fksViewHidUnprot hV (by simp [Env.lookup, hget]) hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hr := hrK.append (.fieldAdt rfl hget' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
    /- landing and promise (round m446B, NRAISE-B; m442C's `nraiseNoErase_m442C`): the stored
       clauses read the OUTER bindings only, and NRAISE writes a current-frame one -/
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _).child
        (fun _ h => by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (π := ⟨i, Q ++ .field k :: P⟩) (.base hl₀ hr)
      (.base hl₀ hw rfl) (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  · /- ActDEMOTE (round m339A): the holder chain crosses no mutable borrow, so the kill-step half
       and F‴ₕ owe no crossing; landing and promise as DEMOTE's (the de-reserved loan cuts the
       spines below it) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hAD
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨hr, hw, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hnc : ∀ (S' S : PathElems) (ℓ' : LoanId) (α₀' a' : Lifetime) (τ0 τp : BC.Ty)
        (w₀ : Value), P = S' ++ .deref :: S →
        ¬ Read c S' (.mutBorrow ℓ' α₀' (some a') τ0 τp w₀) := fun S' S ℓ' α₀' a' τ0 τp w₀ hPe hr₀ =>
      hP.noMbAbove hPe (List.cons_ne_nil _ _) hr₀ ℓ' α₀' (some a') τ0 τp w₀ rfl
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S ℓ' α₀' a' τ0 τp w₀ _ hPe hr₀ _ _ => absurd hr₀ (hnc S' S ℓ' α₀' a' τ0 τp w₀ hPe)
    have hxH : ¬ (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).HoldsLiveRes := by
      simp [Value.HoldsLiveRes]
    have hxS : ∀ e Y,
        ¬ (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).FoldedSpineAlong (e :: Y) :=
      fun e Y h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at h
    have hxl : ∀ a, (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).LandSubjectAt [] a →
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).LandSubjectAt [] a := fun a h => by
      rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hs
      · cases he
      · cases he
      · cases he
      · exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, .inl hs.symm⟩)
    have hK : Value.HeadKeptTuD true (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) :=
      fun _ _ => hxH
    exact ⟨hk.loansLandedOuter.updateCutAt_m224B hget hr hw hxS hxl hK hxH
        (fun a => by rw [hhid]) hanc',
      hk.promiseLandedOuter.updateCutAt_m224B hget hr hw hxS hxl hK hxH
        (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hhid]) hanc', hss.1,
      hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ _ hPe hr₀ _ _ => absurd hr₀ (hnc S' S ℓ' α₀' a' τ0 τp w₀ hPe),
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).child
        (fun _ _ => trivial) (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
  · /- ActHIDE (round m356B; ActHIDE-X since round m416A): a crossed mutable borrow keeps every
       typing of its content (`Write.hideCross_m408C`), which is the crossing form the kill-step
       half and F‴ₕ ask; landing and promise by the same-shape transport (a shared loan is no
       landing subject) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, hwfK, -,
      hrc, hwP, -, -, -, rfl⟩ := hAH
    have hD : D.WellFormed := by
      have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
        simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
      exact hwfL.declsWf
    have hwc : c.WeakWellFormed D Δ := (Value.actStored_wellFormed hs hc hwfK).weak hD
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨hr, hw, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hcr : ∀ (S' S₂ : PathElems) (ℓ' : LoanId) (α₀' a' : Lifetime) (τ0 τp : BC.Ty)
        (w₀ w' : Value), S = S' ++ .deref :: S₂ →
        Read c S' (.mutBorrow ℓ' α₀' (some a') τ0 τp w₀) →
        Write w₀ S₂ (.shrLoan false ℓ γ w) w' →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τp →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w' τp := by
      intro S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ hW b ht
      subst hPe
      exact Write.hideCross_m408C hrc hr₀ hW hwc _ ht
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.hide_m356B ℓ γ w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ _ hW b ht =>
        hcr S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ hW b ht
    have hnL : ∀ a, ¬ (Value.shrLoan false ℓ γ w).HardLoanAt [] a := fun a hl =>
      Value.not_hardLoanAt_tuD (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) a hl
    exact ⟨Env.LoansLandedOuter.update_same_m98I hk.loansLandedOuter hget hw hr
        Value.walkHeadEq_shrHide_m356B Value.anchorHeadEq_shrLoan_m356B
        Value.walkHeadEq_shrUnhide_m356B Value.anchorHeadEq_shrLoan_m356B
        (fun a hl => absurd hl (hnL a)) (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc',
      Env.PromiseLandedOuter.update_same_m203A hk.promiseLandedOuter hget hw hr
        Value.walkHeadEq_shrHide_m356B Value.anchorHeadEq_shrLoan_m356B
        Value.walkHeadEq_shrUnhide_m356B Value.anchorHeadEq_shrLoan_m356B
        (fun _ _ _ _ _ _ he => by cases he)
        (fun a hl => absurd hl (hnL a)) (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc', hss.1,
      hss.2 fun S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ _ hW b ht =>
        hcr S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ hW b ht,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw (Value.SameFold.hide_m356B ℓ γ w).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
  · /- SYNC-A (round m424A): current frame, so the kill-step half owes no crossing (its outer
       clause is vacuous) and F‴ₕ is the step's (CF) clause; landing and promise (round m446B,
       SYNC-B; m442C's `syncANoErase_m442C`) by the current-frame transport: the stored clauses
       read the OUTER bindings only -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hrK, hwK, hs,
      hc, -, hrc, hwP, hr, hw, hwu, hcur, hcf, rfl⟩ := hSA.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c₁) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    refine ⟨hk.loansLandedOuter.updateCur_m350B hget hcur hH hanc',
      hk.promiseLandedOuter.updateCur_m350B hget hcur hH hanc', hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c₁).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (.base hl₀ hr) (.base hl₀ hw rfl)
      (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c₁) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) hcf
  · /- LOWER: landing and promise by the skeleton transport (round m224B); the kill-step half
       and F‴ₕ stay the residue -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, hT₁, hcomp, -, -, -, -,
      rfl⟩ := hL
    have hget'' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hr := hrK.append (.fieldAdt rfl hget'' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget'' rfl rfl hwP) hwK
    obtain ⟨hH, hH', hA, hnL⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    have hl := Env.landingPair_fwd_m224B hk.loansLandedOuter hk.promiseLandedOuter hget hw hr hH
      hH' (.of_skel hH hA) hnL (fun _ h => by simp [Value.SoftNode] at h)
      (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hhid]) hanc'
    /- the kill-step half and F‴ₕ (round m224B): a crossed borrow's content is BC-below the old
       one in every killed context (`Value.lowerHeader_subtype_back_m224B`,
       `Write.subtype_back_le`), any frame -/
    have htr : ∀ (S' S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ w : Value), P = S' ++ .deref :: S →
        Read vs[k] S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read f' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        Write w₀ S (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
      intro S' S ℓ α₀ a τ0 τp w₀ w hP hr₀ _ hW b ht
      have hrS : Read w₀ S (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
        rw [hP] at hrc
        obtain ⟨m, hm, hmS⟩ := Read.split hrc
        obtain rfl := Read.det hm hr₀
        obtain ⟨c₁, hc₁, hrc₁⟩ := Read.cons_iff.mp hmS
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact hrc₁
      unfold HasType at ht ⊢
      have hvw₀ : w₀.VariantsWf D Δ.toBC :=
        (((((hcore.core.wellFormedAndLive.toWellFormed.variantsWf.root
          (show Ω.lookup i = some root by simp [Env.lookup, hget])).read hrK).child (e := .field k)
          (by simp [Value.childAt, hk'])).read hr₀).child (e := .deref) rfl)
      exact BC.Subtype.trans (Write.subtype_back_le hW hrS
        (Value.lowerHeader_subtype_back_m224B hT₁ hlen₁ hcomp b) hvw₀ ∅) ht
    have hget'' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS
      hk.fksViewHidUnprot hV (by simp [Env.lookup, hget]) hrK hwK
      (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget'' rfl rfl hwP)
      (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun _ => htr
    exact ⟨hl.1, hl.2, hss.1, hss.2 htr,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _).child
        (fun _ h => by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hN
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP) (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid
      hanc' (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ _ hP hr₀ _ _ =>
        absurd hr₀ ((hout.1 ho).1 S' S ℓ' α₀' (some a') τ0 τp w₀ hP)
    have hmbL : ∀ {W : PathElems}, Write root W
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out → Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.LoansLandedOuter D Γ (Ω.update i out) ∧ Env.PromiseLandedOuter D Γ (Ω.update i out) :=
      fun hwA hrA => ⟨Env.LoansLandedOuter.update_same_m98I hk.loansLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc',
        Env.PromiseLandedOuter.update_same_m203A hk.promiseLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨α, rfl, .inr rfl⟩)
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc'⟩
    have hrA := hrK.append (.fieldAdt rfl hget' rfl hrc)
    have hwA := Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
    have hl := hmbL hwA hrA
    refine ⟨hl.1, hl.2, hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hrA hwA
        (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    /- F‴ₕ (round m233A): outer, no crossing in the field; current frame, (CF) -/
    by_cases hfr : Ω.curFrame.bindings.length ≤ i
    · exact hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ _ hP hr₀ _ _ =>
        absurd hr₀ ((hout.1 hfr).1 S' S ℓ' α₀' (some a') τ0 τp w₀ hP)
    · have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
      have hrE : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        .base hl₀ (hrK.append (.fieldAdt rfl hget' rfl hrc))
      have hwE : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
          (Ω.update i out) :=
        .base hl₀ (Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK) rfl
      exact hk.fksViewHidUnprot.sameFoldCF_m230I hV hrE hwE
        (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) (hout.2 hfr)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hA
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hss := Env.endKS_inContent_m216A (e₀ := .loan) hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK hctK hc hc' hrc hwu
      (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ hr₁ _ =>
        (hout.1 ho).2.2.2.transfer_m213A hP hr₀ hr₁
    have hmbL : ∀ {W : PathElems}, Write root W
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out → Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.LoansLandedOuter D Γ (Ω.update i out) ∧ Env.PromiseLandedOuter D Γ (Ω.update i out) :=
      fun hwA hrA => ⟨Env.LoansLandedOuter.update_same_m98I hk.loansLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc',
        Env.PromiseLandedOuter.update_same_m203A hk.promiseLandedOuter hget hwA hrA
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨α, rfl, .inr rfl⟩)
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hhid]) hanc'⟩
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl := hmbL hwAll hrAll
    refine ⟨hl.1, hl.2, hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hrAll hwAll
        (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    /- F‴ₕ (round m233A): outer, the kept form; current frame, (CF) -/
    by_cases hfr : Ω.curFrame.bindings.length ≤ i
    · exact hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ hr₁ _ =>
        (hout.1 hfr).2.2.2.transfer_m213A hP hr₀ hr₁
    · have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hk.fksViewHidUnprot.sameFoldCF_m230I hV (.base hl₀ hrAll) (.base hl₀ hwAll rfl)
        (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) (hout.2 hfr)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, hout⟩, -, rfl⟩ := hAL
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP) (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c) hhid
      hanc' (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        (hout.1 ho).1 S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
    /- landing and promise by the skeleton transport (round m224B) -/
    have hget'' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hr := hrK.append (.fieldAdt rfl hget'' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget'' rfl rfl hwP) hwK
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, hH', hA, hnL⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    have hl := Env.landingPair_fwd_m224B hk.loansLandedOuter hk.promiseLandedOuter hget hw hr hH
      hH' (.of_skel hH hA) hnL (fun _ h => by simp [Value.SoftNode] at h)
      (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hhid]) hanc'
    refine ⟨hl.1, hl.2, hss.1, ?_,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c).child
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩
    /- F‴ₕ (round m233A): outer, the transfer in every context; current frame, (CF) -/
    by_cases hfr : Ω.curFrame.bindings.length ≤ i
    · exact hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        (hout.1 hfr).1 S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
    · have hl₀ : Ω.lookup i = some root := by simp [Env.lookup, hget]
      have hrE : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.activatedResLoan a τ_p τ_c β τ_f c) :=
        .base hl₀ hr
      have hwE : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.activatedResLoan a τ_p τ_c β τ'_f c)
          (Ω.update i out) :=
        .base hl₀ hw rfl
      exact hk.fksViewHidUnprot.sameFoldCF_m230I hV hrE hwE
        (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) (hout.2 hfr)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, hcr, -, -, -, -, rfl⟩ := hDm
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hss := Env.endKS_inContent_m216A (e₀ := .field k) (c' := f') hk.simKitKS hk.fksViewHidUnprot hV
      (by simp [Env.lookup, hget]) hrK hwK (by simp [Value.IsContentContainer])
      (by simp [Value.childAt, hk']) (by simp [Value.childAt, hk']) hrc
      (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        hcr S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
    /- landing and promise (round m224B): the demoted loan cuts every spine below it, and is a
       soft subject of `α₀` landed in place, as the hard subject of `α₀` it was -/
    have hget'' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    have hr := hrK.append (.fieldAdt rfl hget'' rfl hrc)
    have hw := Write.append hrK (.fieldAdt rfl hget'' rfl rfl hwP) hwK
    have hxH : ¬ (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).HoldsLiveRes := by
      simp [Value.HoldsLiveRes]
    have hxS : ∀ e Y,
        ¬ (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).FoldedSpineAlong (e :: Y) :=
      fun e Y h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at h
    have hxl : ∀ a, (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).LandSubjectAt [] a →
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f).LandSubjectAt [] a := fun a h => by
      rcases Value.LandSubjectAt.nil_cases h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, he⟩ | hs
      · cases he
      · cases he
      · cases he
      · exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_f, .base rfl rfl, .inl hs.symm⟩)
    have hK : Value.HeadKeptTuD true (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) :=
      fun _ _ => hxH
    exact ⟨hk.loansLandedOuter.updateCutAt_m224B hget hr hw hxS hxl hK hxH
        (fun a => by rw [hhid]) hanc',
      hk.promiseLandedOuter.updateCutAt_m224B hget hr hw hxS hxl hK hxH
        (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hhid]) hanc', hss.1,
      hss.2 fun S' S ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        hcr S' S ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht,
      hk.curHiddenPinned2V.sameChild_m216A hget hr hw
        (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f).child
        (fun _ _ => trivial) (fun _ _ _ _ _ _ he => by cases he) hhid hanc'⟩

/-- **The End kit across the live cascade** (any chain of `Env.ExitCascadeStep`): step by step,
    `Env.EndKit_m196C.cascadeStep_m216A` (its residues read at that step's target). -/
theorem Env.EndKit_m196C.exitCascade_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Env.EndKit_m196C D Δ Γ Ω₁ := by
  induction hch with
  | refl => exact hk
  | tail hch' hs ih =>
      obtain ⟨-, hcm, hpm⟩ := Env.exitCascade_pos hch' hcore hpre
      exact ih.cascadeStep_m216A hcm hpm hs

/-- A landing subject at a virtual mutable loan is of the loan's initial lifetime (round m350B). -/
theorem Value.LandSubjectAt.vml_m350B {root n : Value} {W : PathElems} {ρ ρ' : Lifetime}
    {τ : BC.Ty} {l : List BC.Ty} {a : Lifetime} (h : root.LandSubjectAt W a)
    (hr : Read root W (.virtualMutLoan ρ ρ' n τ l)) : a = ρ := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr'⟩ | ⟨α, v, τ_f, τs, hr'⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr', -⟩) | hs
  · cases Read.det hr hr'
  · have he := Read.det hr hr'
    simp only [Value.virtualMutLoan.injEq] at he
    exact he.1.symm
  · cases Read.det hr hr'
  · obtain ⟨m, hm, hsn⟩ := Value.softLoanAt_iff.mp hs
    cases Read.det hr hm
    simp [Value.SoftNode] at hsn

/-- No folded spine passes a virtual mutable loan (round m350B). -/
theorem Value.not_foldedSpine_below_vml_m350B {root n : Value} {W T : PathElems} {e : PathElem}
    {ρ ρ' : Lifetime} {τ : BC.Ty} {l : List BC.Ty}
    (hr : Read root W (.virtualMutLoan ρ ρ' n τ l)) : ¬ root.FoldedSpineAlong (W ++ e :: T) :=
  fun h => by
    have h' := Value.FoldedSpineAlong.suffix_m68D h hr
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h'

/-- **`loans_landed` (stored clause) across a VML insertion whose initial lifetime is frozen and
    not hidden** (round m350B, the outer fold-field WRAP-V): a subject strictly below the VML is off
    every folded spine; the VML itself is a subject of `ρ` only, which the stored clause does not ask
    (`ρ` frozen, not hidden); the others are the old binding's (`Value.LandedAt.writeNH_m13`). -/
theorem Env.LoansLandedOuter.updateVml_m350B {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new n : Value} {W : PathElems} {ρ : Lifetime} {τ_N : BC.Ty}
    (h : Env.LoansLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrd : Read root W n) (hwr : Write root W (.virtualMutLoan ρ ρ n τ_N []) new)
    (hρf : ρ ∈ Γ.frozen) (hρh : ρ ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P' α₀ hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := hc.imp (hH α₀).mp id
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : W <+: P'
    · obtain ⟨T, rfl⟩ := hQP
      cases T with
      | nil =>
          rw [List.append_nil] at hlP
          obtain rfl := hlP.vml_m350B hwr.readback
          exfalso
          rcases hc₀ with hh | hf
          · exact hρh hh
          · exact hf hρf
      | cons e T => exact .inl (Value.not_foldedSpine_below_vml_m350B hwr.readback)
    · have hl₀ : root.LandSubjectAt P' α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
      exact ((h j x' root P' α₀ hget hl₀ hle₀ hc₀).writeNH_m13 hwr hrd hQP
        (by simp [Value.HoldsLiveRes])).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P' α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`promise_landed` (stored clause) across a VML insertion whose initial lifetime is frozen and
    not hidden** (round m350B; the VML twin of `Env.PromiseLandedOuter.updateInAct_m224B`): a borrow
    at or below the VML is off every folded spine (not exposed); for a borrow above it, a subject at
    the VML is of `ρ` (not asked), one strictly below it is off every folded spine of the content,
    any other is the old content's (`Value.PromiseLanded.writeContentNH_m13`); a borrow off the
    path is the old one. -/
theorem Env.PromiseLandedOuter.updateVml_m350B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root new n : Value} {W : PathElems} {ρ : Lifetime} {τ_N : BC.Ty}
    (h : Env.PromiseLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root W n) (hw : Write root W (.virtualMutLoan ρ ρ n τ_N []) new)
    (hρf : ρ ∈ Γ.frozen) (hρh : ρ ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  have hxH : ¬ (Value.virtualMutLoan ρ ρ n τ_N []).HoldsLiveRes := by simp [Value.HoldsLiveRes]
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := ha.imp (hH _).mp id
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  have hneW : S ≠ W := fun hSW => by
    subst hSW
    cases Read.det hw.readback hrS
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨T, rfl⟩ := hWS
    cases T with
    | nil => exact hneW (List.append_nil W)
    | cons e T => exact Value.not_foldedSpine_below_vml_m350B hw.readback hexp.1
  by_cases hSW : S <+: W
  · obtain ⟨Y, rfl⟩ := hSW
    cases Y with
    | nil => exact absurd (List.append_nil S).symm hneW
    | cons e Z =>
      obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
      obtain rfl := Read.det hw₂.readback hrS
      obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
      obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
      obtain rfl := Read.det hn₂ hr₁
      obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z) ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS'' : ¬ (S ++ .deref :: Z) <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hexp₀ : root.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_tuD hw hQS'' fun hx => absurd hx hxH),
          fun harl => hexp.2.2 (harl.write_tuD hw hQS'')⟩
      by_cases hZX : Z <+: X
      · obtain ⟨T, rfl⟩ := hZX
        cases T with
        | nil =>
            rw [List.append_nil] at hlX
            obtain rfl := hlX.vml_m350B hwZ.readback
            exfalso
            rcases ha₀ with hh | hf
            · exact hρh hh
            · exact hf hρf
        | cons e T => exact .inr (.inl (Value.not_foldedSpine_below_vml_m350B hwZ.readback))
      · have hl₀ : w₀.LandSubjectAt X a :=
          Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
        have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hle₀ hsub₀ hexp₀ hl₀ ha₀
        refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_).of_chain
          (hC a)
        intro hp'
        exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · have hoff : ∀ Y, ¬ W <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hWS h'
      · exact hSW h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hWS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSW
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hWS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hWS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hWS)⟩
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hle₀ hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-- **The End kit across a current-frame VML insertion with (CF) at its position** (round m350B;
    the activated arm of WRAP-V with its (CF) alternative, and its fold-field arm): the kill-step
    half by `Env.endKS_wrapBack_m216A` (its gate reads outer crossed borrows only, and every borrow
    crossed by the write is in the binding `i` of the current frame), F‴ₕ by
    `Env.FksViewHidUnprot_m112D.wrapBackCF_m230I`; landing and promise are given. -/
theorem Env.EndKit_m196C.vmlCurCF_m350B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {W : PathElems} {n out : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hcur : i < Ω.curFrame.bindings.length)
    (hr : EnvRead Ω ⟨i, W⟩ n)
    (hww : EnvWrite Ω ⟨i, W⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out))
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc' : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)
    (hll : Env.LoansLandedOuter D Γ (Ω.update i out))
    (hpl : Env.PromiseLandedOuter D Γ (Ω.update i out)) :
    Env.EndKit_m196C D Δ Γ (Ω.update i out) := by
  have hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = (⟨i, W⟩ : Path) ++ (PathElem.loan :: T') ∧
        EnvRead Ω ((⟨i, W⟩ : Path) ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding ((⟨i, W⟩ : Path) ++ T') a →
          (Ω.update i out).InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, W⟩ : Path) ++ (e :: S)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, (⟨i, W⟩ : Path) = q ++ (PathElem.deref :: P₂) ∧
          Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w')) :=
    fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertVml_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id
  have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hww hhid
    hanc' hback
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b ht => by
      exfalso
      unfold Env.OutsideCurFrame at ho
      rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
      omega)
  exact ⟨hll, hpl, hks.1,
    hk.fksViewHidUnprot.wrapBackCF_m230I hcore.visNS_m216A hww hhid hanc' hback hcf,
    hk.curHiddenPinned2V.writeBlocker hww (fun _ => by simp [Value.PinBlocks])
      (fun _ _ _ _ _ _ he => by cases he) (fun a => by rw [hhid]) hanc'⟩

/-- **The End kit across WRAP-V** (`Env.ExitWrapVStep`; round m224B, replacing round m216A's
    residue `exitWrapV_m216A`, which read all four halves at the target from the rows). Landing and
    promise: the `VML` is written inside the content of an activated node, so every subject at or
    below it is in activated content (`Env.LoansLandedOuter.updateInAct_m224B`,
    `Env.PromiseLandedOuter.updateInAct_m224B`). Kill-step half and F‴ₕ:
    `Env.endKS_wrapBack_m216A` on `EnvWrite.insertVml_back` (the borrows of `n` move one `loan`
    down); a crossed borrow above the activated node keeps its BC view
    (`EnvWrite.crossedInContent_m216A`), one inside the content is no FKS subject (so none of
    F‴ₕ's gate) and, in an outer frame, transfers its typing to every context below `Γ^Ω`
    (`Env.WrapVCrossOk`, `Value.CrossTransfer`), in particular to every killed one. No row.
    Round m350B: the activated arm's (CF) alternative (current frame) and the fold-field arm in the
    current frame by `Env.EndKit_m196C.vmlCurCF_m350B`, the field arm's landing and promise there by
    the current-frame update (`Env.LoansLandedOuter.updateCur_m350B`,
    `Env.PromiseLandedOuter.updateCur_m350B`: the stored clauses read the outer frames only); in an
    outer frame by the VML twins of `updateInAct_m224B` (`Env.LoansLandedOuter.updateVml_m350B`,
    `Env.PromiseLandedOuter.updateVml_m350B`: below the VML nothing is on a folded spine, and the VML
    itself is a subject of its frozen, unhidden `ρ` only), the crossed borrows keeping their BC view
    (`Env.VmlCrossKept_m350B`). -/
theorem Env.EndKit_m196C.exitWrapV_m224B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') : Env.EndKit_m196C D Δ Γ Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases h with h | h
  swap
  · /- round m350B: the fold-field arm -/
    obtain ⟨i, x, root, out, W, N, ρ, τ_N, hfr, hget, hrAll, hwAll, rfl⟩ := h.envWrite
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    have hr : EnvRead Ω ⟨i, W⟩ N := .base hl hrAll
    have hww : EnvWrite Ω ⟨i, W⟩ (.virtualMutLoan ρ ρ N τ_N []) (Ω.update i out) :=
      .base hl hwAll rfl
    rcases hfr with ⟨hcur, hcf⟩ | ⟨-, hρf, hρh, hck⟩
    · /- current frame, (CF) -/
      exact hk.vmlCurCF_m350B hcore hcur hr hww hhid hanc' hcf
        (hk.loansLandedOuter.updateCur_m350B hget hcur hHid hanc')
        (hk.promiseLandedOuter.updateCur_m350B hget hcur hHid hanc')
    · /- outer frame: `ρ` frozen and not hidden (landing and promise), every crossed borrow keeps
         its content's BC view (the kill-step half and F‴ₕ) -/
      have hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w' : Value),
          EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
          (∃ T', q = (⟨i, W⟩ : Path) ++ (PathElem.loan :: T') ∧
            EnvRead Ω ((⟨i, W⟩ : Path) ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
            (∀ a, Ω.InsideFoldedHiding ((⟨i, W⟩ : Path) ++ T') a →
              (Ω.update i out).InsideFoldedHiding q a)) ∨
          ((∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, W⟩ : Path) ++ (e :: S)) ∧
            ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
            (w' = w ∨ ∃ P₂, (⟨i, W⟩ : Path) = q ++ (PathElem.deref :: P₂) ∧
              Write w P₂ (.virtualMutLoan ρ ρ N τ_N []) w')) :=
        fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertVml_back hr hww hq).imp
          (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id
      have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hww
        hhid hanc' hback
        (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ b ht => by
          unfold HasType at ht ⊢
          rw [hck q S ℓ α₀ (some a) τ0 τp w₀ w h₀ hπ hW]
          exact ht)
      exact ⟨hk.loansLandedOuter.updateVml_m350B hget hrAll hwAll hρf hρh hHid hanc',
        hk.promiseLandedOuter.updateVml_m350B hget hrAll hwAll hρf hρh hHid hanc', hks.1,
        hks.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ b ht => by
          unfold HasType at ht ⊢
          rw [hck q S ℓ α₀ (some a) τ0 τp w₀ w h₀ hπ hW]
          exact ht,
        hk.curHiddenPinned2V.writeBlocker hww (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he) hHid hanc'⟩
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, hspV, hrK, hwK, hs, hc, -, hPsp,
    hrc, hwP, -, -, -, -, -, -, -, -, htup, rfl⟩ := h
  obtain ⟨hcrs, -, -, -⟩ := htup
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hact := Value.IsActNode_m224B.of_actStored hs
  have hxH : ¬ (Value.virtualMutLoan ρ ρ n τ_N []).HoldsLiveRes := by simp [Value.HoldsLiveRes]
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hr : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out) :=
    .base hl hwAll rfl
  rcases hcrs with hcrs | ⟨hcur, hcf⟩
  swap
  · /- round m350B: (CF) in the current frame -/
    exact hk.vmlCurCF_m350B hcore hcur hr hww hhid hanc' hcf
      (hk.loansLandedOuter.updateInAct_m224B hget hrK hact hrAll hwAll hxH hHid hanc')
      (hk.promiseLandedOuter.updateInAct_m224B hget hrK hact hrAll hwAll hxH hHid hanc')
  /- a crossed borrow keeps its BC view, or lies in the content, where `Env.WrapVCrossOk`
     applies -/
  have hcls : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      (⟨i, Q ++ .loan :: P⟩ : Path) = q ++ (.deref :: S) →
      Write w₀ S (.virtualMutLoan ρ ρ n τ_N []) w →
      w.toBC = w₀.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀ ∧
        (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w₀ w τ_p)) := by
    intro q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW
    rcases hww.crossedInContent_m216A hl hrK hctK hq h₀ hπ with he | ⟨S', rfl, hP⟩
    · exact .inl he
    · have hr₀ : Read c S' (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) :=
        EnvRead.inContent_m216A hl hrK hc h₀
      obtain ⟨hns, hct⟩ := hcrs S' (.deref :: S) hP (List.cons_ne_nil _ _) ℓ α₀ (some a) τ0 τp w₀
        hr₀
      exact .inr ⟨hns, hct.imp id fun hT => hT S w hP hW⟩
  have hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead (Ω.update i out) q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = (⟨i, Q ++ .loan :: P⟩ : Path) ++ (PathElem.loan :: T') ∧
        EnvRead Ω ((⟨i, Q ++ .loan :: P⟩ : Path) ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding ((⟨i, Q ++ .loan :: P⟩ : Path) ++ T') a →
          (Ω.update i out).InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, Q ++ .loan :: P⟩ : Path) ++ (e :: S)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, (⟨i, Q ++ .loan :: P⟩ : Path) = q ++ (PathElem.deref :: P₂) ∧
          Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w')) :=
    fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertVml_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id
  have hks := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hww hhid
    hanc' hback
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b ht => by
      rcases hcls q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW with he | ⟨-, hcur | hT⟩
      · unfold HasType at ht ⊢
        rw [he]
        exact ht
      · exact absurd ho hcur
      · exact hT _ (BC.Ctx.Le.kill_self _ b) ht)
  refine ⟨hk.loansLandedOuter.updateInAct_m224B hget hrK hact hrAll hwAll hxH hHid hanc',
    hk.promiseLandedOuter.updateInAct_m224B hget hrK hact hrAll hwAll hxH hHid hanc', hks.1, ?_,
    hk.curHiddenPinned2V.writeBlocker hww (fun _ => by simp [Value.PinBlocks])
      (fun _ _ _ _ _ _ he => by cases he) hHid hanc'⟩
  have hctx : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hHid hanc'
  have hprot : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc'
  have hch : ∀ y, ∀ η ∈ Env.chain Ω y, η ∈ Env.chain (Ω.update i out) y := fun y η hη => by
    rwa [Env.chain_congr_perm hHid hanc' y]
  have hpaAll : root.PinAlong (Q ++ .loan :: P) := by
    have hfs : root.FoldedSpineAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hspV.1, by
        cases u with
        | activatedResBorrow =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Value.LoanSpineAlong.foldedSpine P hPsp
        | activatedResLoan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Value.LoanSpineAlong.foldedSpine P hPsp
        | _ => simp [Value.actStored] at hs⟩
    exact Value.FoldedSpineAlong.pinAlong _ hfs
  have hV := hcore.visNS_m216A
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
  intro q ℓ α₀ a τ0 τp w hq _ hne hcase
  rw [hctx]
  rcases hback q ℓ α₀ (some a) τ0 τp w hq with ⟨T', rfl, h₀, hIFH⟩ |
    ⟨hnb, w₀, h₀, rfl | ⟨P₂, hπ, hW⟩⟩
  · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath ((⟨i, Q ++ .loan :: P⟩ : Path) ++ T') := fun hv =>
        h3' (And.left ((hV _ ℓ α₀ a τ0 τp w h₀ hv).2 h2'))
      exact hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inl ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch α₀) (fun β h => hIFH β h) hc)⟩)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath ((⟨i, Q ++ .loan :: P⟩ : Path) ++ T') := fun hv =>
        (hV _ ℓ α₀ a τ0 τp w h₀ hv).1 h2'
      exact hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch a) (fun β h => hIFH β h) hc)⟩)
  · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
    · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => h3' (And.left ((hV _ ℓ α₀ a τ0 τp w h₀ hv).2 h2'))
      exact hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inl ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch α₀)
          (fun β h => (hww.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)
    · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
      have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
      have hnv : ¬ Ω.VisiblePath q := fun hv => (hV _ ℓ α₀ a τ0 τp w h₀ hv).1 h2'
      exact hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
        h5 (Env.InsideFoldedHidingChain.transport (hch a)
          (fun β h => (hww.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)
  · have htr : ∀ (ht : HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w₀ τp),
        (w.toBC = w₀.toBC ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w₀ w τp) →
        HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τp := fun ht hok => by
      rcases hok with he | hT
      · unfold HasType at ht ⊢
        rw [he]
        exact ht
      · exact hT _ (BC.Ctx.Le.kill_self _ (some a)) ht
    rcases hcls q ℓ α₀ a τ0 τp w₀ w P₂ hq h₀ hπ hW with he | ⟨hns, hcur | hT⟩
    · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
      · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        have hnv : ¬ Ω.VisiblePath q := fun hv =>
          h3' (And.left ((hV _ ℓ α₀ a τ0 τp w₀ h₀ hv).2 h2'))
        exact htr (hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w₀ h₀ hnv hne (.inl ⟨h2', h3', fun hc =>
          h5 (Env.InsideFoldedHidingChain.transport (hch α₀)
            (fun β h => (hww.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)) (.inl he)
      · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        have hnv : ¬ Ω.VisiblePath q := fun hv => (hV _ ℓ α₀ a τ0 τp w₀ h₀ hv).1 h2'
        exact htr (hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w₀ h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
          h5 (Env.InsideFoldedHidingChain.transport (hch a)
            (fun β h => (hww.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)) (.inl he)
    · exfalso
      rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
      · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        exact absurd (.inl (Finset.mem_sdiff.mpr ⟨h2', h3'⟩)) hns
      · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        obtain ⟨qp, qs⟩ := q
        have hpos : i = qp := congrArg Path.pos hπ
        have hprj : Q ++ .loan :: P = qs ++ (.deref :: P₂) := congrArg Path.projs hπ
        subst hpos
        have hrq : Read root qs (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) := by
          cases h₀ with
          | base hl' hr' =>
              rw [hl] at hl'
              cases hl'
              exact hr'
        have hpaq : root.PinAlong qs := Value.PinAlong.prefix (hprj ▸ hpaAll)
        rcases Env.pinAlong_pinnable_or_ifhc_m230I hwfL.toWellFormed (q := ⟨i, qs⟩) hget hrq hpaq
            a with hal | hi
        · exact h3' (hk.curHiddenPinned2V ⟨i, qs⟩ ℓ α₀ a τ0 τp w₀ h₀ hcur ⟨x, root, hget, hal⟩
            (List.mem_toFinset.mp h2'))
        · exact h5 (Env.InsideFoldedHidingChain.transport (hch a)
            (fun β h => (hww.insideFoldedHiding_iff ⟨i, qs⟩ hnb).mpr h) hi)
    · rcases hcase with ⟨h2, h3, h5⟩ | ⟨h2, h3, h5⟩
      · have h2' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : α₀ ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        exact absurd (.inl (Finset.mem_sdiff.mpr ⟨h2', h3'⟩)) hns
      · have h2' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h2
        have h3' : a ∉ Env.prot Γ Ω := by rwa [hprot] at h3
        have hnv : ¬ Ω.VisiblePath q := fun hv => (hV _ ℓ α₀ a τ0 τp w₀ h₀ hv).1 h2'
        exact htr (hk.fksViewHidUnprot _ ℓ α₀ a τ0 τp w₀ h₀ hnv hne (.inr ⟨h2', h3', fun hc =>
          h5 (Env.InsideFoldedHidingChain.transport (hch a)
            (fun β h => (hww.insideFoldedHiding_iff q hnb).mpr h) hc)⟩)) (.inr hT)

/-- The write of a W-DR step: a dead wrap of the node it reads. -/
theorem Env.ExitWrapDRStep.deadWrite_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧ d.DeadWrapOf n := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -,
        hrM, hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
        -, -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact ⟨⟨i, Q ++ .loan :: P⟩, n, d, .base hl hrAll, .base hl hwAll rfl, hdw⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) m :=
      .fieldAdt rfl hget' rfl hrM
    exact ⟨⟨i, Q ++ .field k :: P⟩, m, d, .base hl (hrK.append hrK₁),
      .base hl (Write.append hrK hwK₁ hwK) rfl, hdw⟩

/-- **The End kit across a gated W-DR** (`Env.ExitWrapDRStepG`), all four halves, no row:
    landing and promise by `Env.landingOuter_deadWrap_m196C`; the kill-step half and F‴ₕ by
    `Env.endKS_wrapBack_m216A` on `EnvWrite.insertDW_back`, a crossed borrow whose BC view changed
    keeping its typings in every killed context by the step's gate (`Env.ExitWrapDRGate`,
    `Env.DrCrossGoodAt_wdr.hasType`). Round m243A (CUR-5): a current-frame step without the gate
    carries (CF) at its position (`Env.ExitWrapDRCurW_m243A`): the KS gates are outer, F‴ₕ by
    `Env.FksViewHidUnprot_m112D.wrapBackCF_m230I`. -/
theorem Env.EndKit_m196C.exitWrapDR_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hwd : Env.ExitWrapDRStepG D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.EndKit_m196C D Δ Γ Ω' := by
  have hD : D.WellFormed := hcore.core.wellFormedAndLive.declsWf
  rcases hwd.2 with hg | ⟨π, n, d, hr, hw, hdw, -, -, hcur, hcf⟩
  swap
  · /- round m243A (CUR-5): a current-frame W-DR with (CF) at its position: the KS gates are
       outer (vacuous at a crossed borrow of the current frame), F‴ₕ by
       `Env.FksViewHidUnprot_m112D.wrapBackCF_m230I` -/
    have hl := Env.landingOuter_deadWrap_m196C hdw hk.loansLandedOuter hk.promiseLandedOuter hr hw
      (fun a => by rw [hhid]) (fun p => by rw [hanc])
    have hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w' : Value), EnvRead Ω' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
        (∃ T', q = π ++ (PathElem.bot :: T') ∧
          EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
          (∀ a, Ω.InsideFoldedHiding (π ++ T') a → Ω'.InsideFoldedHiding q a)) ∨
        ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
          ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ d w')) :=
      fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertDW_back hdw hr hw hq).imp
        (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id
    have hs := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hw hhid
      (fun p => by rw [hanc]) hback
      (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ => by
        have hp : π.pos = q.pos := by rw [hπ]; rfl
        refine absurd ?_ hcur
        unfold Env.OutsideCurFrame at ho ⊢
        rwa [hp])
    exact ⟨hl.1, hl.2, hs.1, hk.fksViewHidUnprot.wrapBackCF_m230I hcore.visNS_m216A hw hhid
      (fun p => by rw [hanc]) hback hcf,
      hk.curHiddenPinned2V.writeBlocker hw
        (fun _ => by
          rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · trivial
          · trivial)
        (fun _ _ _ _ _ _ he => by
          rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases he
          · cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hanc])⟩
  obtain ⟨π, n, d, hr, hw, hdw⟩ := hwd.1.deadWrite_m216A
  have hl := Env.landingOuter_deadWrap_m196C hdw hk.loansLandedOuter hk.promiseLandedOuter hr hw
    (fun a => by rw [hhid]) (fun p => by rw [hanc])
  have hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω' q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S d w →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
    intro q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW b ht
    by_cases hkept : ∃ w₁, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₁) ∧ w.toBC = w₁.toBC
    · obtain ⟨w₁, h₁, he⟩ := hkept
      obtain ⟨p, Q⟩ := q
      cases EnvRead.det h₀ h₁
      unfold HasType at ht ⊢
      rw [he]
      exact ht
    · exact (hg π n d hr hw hdw q ℓ α₀ (some a) τ0 τp w w₀ S hq h₀ hπ hW hkept b ht).hasType hD
  have hs := Env.endKS_wrapBack_m216A hk.simKitKS hk.fksViewHidUnprot hcore.visNS_m216A hw hhid
    (fun p => by rw [hanc])
    (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertDW_back hdw hr hw hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    (fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW)
  exact ⟨hl.1, hl.2, hs.1,
    hs.2 fun q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW _ => hcross q ℓ α₀ a τ0 τp w₀ w S hq h₀ hπ hW,
    hk.curHiddenPinned2V.writeBlocker hw
      (fun _ => by
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · trivial
        · trivial)
      (fun _ _ _ _ _ _ he => by
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases he
        · cases he)
      (fun a => by rw [hhid]) (fun p => by rw [hanc])⟩

end BorrowCheck.LLBCA

end
