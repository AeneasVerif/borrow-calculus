module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrCarry453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRaise282

/-!
# SLR-DEMOTE as a move of the fold pass (round m453B, R4)

`reports/bc3-wB-m453.md`; R4 of `reports/bc3-wI-m448.md` (crate RLS-P of `reports/bc3-wC-m450.md`:
RLS with an unprotected `fold rr with 'j`, which makes `M` a fold-PASS subject; the pass residue
`fold_pass_residual_open_m398A` was reached there with no move). The pass twin of the End exit's
SLR-DEMOTE (`Env.exitLiveWalk_foldSlr_m453B`): a current-frame rewrite of a folded field
(`Env.foldFieldRewrite_reorg_at_m109C` with the SLR-DEMOTE leaf), whose full `sim_inv` is the
current-frame retarget (`Env.RetargetFacts.simInvariantCur_m144A`), F‴ₕ by the back-transport of
the borrows (`Env.endKS_wrapBack_m216A`; no mutable borrow is crossed in the field above the
reservation, so a crossed borrow lies above the fold and keeps its content's BC view). It lowers
`rlTrueCount`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m453B, R4): **an SLR-DEMOTE candidate of the fold pass** at the subject's
    path `π_b`: inside the field `k` of a folded value read at `Q`, the path crosses at the loan
    spine `R₁` a live reservation whose current holds the rest; no mutable borrow is crossed in the
    field strictly above the reservation; the data of `Env.slrData_m453B` (a valid `γ`, covered
    hides, the hidden current forgettable inside and BC-below the promise at `∅`, the re-check of the
    new field). -/
def Env.PassSlrCand_m453B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length) (R₁ R₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime)
    (a : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (b₀ : Lifetime)
    (b : Option Lifetime) (τ_f : BC.Ty) (τs_f : List BC.Ty) (γ : Option Lifetime) (v'_c : Value),
    π_b.projs = Q ++ .field k :: (R₁ ++ .loan :: R₂) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false R₁ ∧
    (∀ (R S : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ0 τ : BC.Ty)
      (w : Value), R₁ = R ++ .deref :: S → ¬ Read vs[k] R (.mutBorrow ℓ' α₀' α' τ0 τ w)) ∧
    Read vs[k] R₁ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    BC.LftValid (Env.hctx Γ Ω) γ ∧
    Value.HidesCov_m453B (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R₁)))
      v_c v'_c ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p ∧
    ∀ (ℓn : LoanId) (f' : Value),
      Write vs[k] R₁ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **A borrow crossed by a write in a folded field, with no borrow crossed inside the field, lies
    above the fold**: its content keeps its BC view (`Write.toBC_through_deep`). -/
theorem Value.crossFold_toBC_m453B {root w₀ w nt : Value} {Q R₁ q P₂ : PathElems} {k : Nat}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Value}
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ)) (hf : vs[k]? = some f)
    (hnm : ∀ (R S : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ0 τ : BC.Ty) (w : Value), R₁ = R ++ .deref :: S → ¬ Read f R (.mutBorrow ℓ' α₀' α' τ0 τ w))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hq : Read root q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀))
    (hπ : Q ++ .field k :: R₁ = q ++ .deref :: P₂) (hw : Write w₀ P₂ nt w) :
    w.toBC = w₀.toBC := by
  rcases List.append_eq_append_iff.mp hπ with ⟨a', rfl, hfa⟩ | ⟨c', rfl, hdc⟩
  · cases a' with
    | nil => simp at hfa
    | cons e₁ R =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hR⟩ := hfa
        exfalso
        obtain ⟨m, hm, hmR⟩ := Read.split hq
        obtain rfl := Read.det hm hrK
        obtain ⟨c₁, hc₁, hR'⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, hf, Option.some.injEq] at hc₁
        subst hc₁
        exact hnm R P₂ ℓ α₀ α τ_p_0 τ_p w₀ hR hR'
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hrK
        cases Read.det hrK hq
    | cons e₁ C =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmC⟩ := Read.split hrK
        obtain rfl := Read.det hm hq
        obtain ⟨d, hd', hdC⟩ := Read.cons_iff.mp hmC
        simp only [Value.childAt, Option.some.injEq] at hd'
        subst hd'
        exact Write.toBC_through_deep hw hdC (by simp [Value.IsContentContainer])

/-- **SLR-DEMOTE is a move of the fold pass** (round m453B, R4; the pass twin of
    `Env.exitLiveWalk_foldSlr_m453B`, as `fold_pass_wrapV` is for WRAP-V-F): a current-frame
    Reorg-Subtype keeping full `sim_inv` (`Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by the
    back-transport of the borrows), the visible dead pins (the write is invisible), the caller-frame
    facts (the variable payloads below the new node are the reservation's), the carry (the outer
    frames are kept); it lowers `rlTrueCount`. -/
theorem fold_pass_slrCand_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (hcand : Env.PassSlrCand_m453B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R₁, R₂, ℓ, a₀, a, τ_p, v_c, vis, b₀, b, τ_f,
    τs_f, γ, v'_c, hπ, hrK, hP, hnm, hrN, hγ, hhs, hfg, hsub, hre⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hpa' : root.PinAlong (Q ++ .field k :: (R₁ ++ .loan :: R₂)) := hπ ▸ hpa
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix hpa'
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  obtain ⟨ℓn, f', out, hwK, hwfK, hwP, hfr, hfr', hhs', hsc, hseq', hvis, hX, hXal, hanc, hre'⟩ :=
    Env.slrData_m453B hwf hk hget hQs hrK hP hrN hγ hhs hfg hsub hre
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancE⟩ := Env.foldFieldRewrite_reorg_at_m109C hwf hhw
    hinv.borrowDepAcyclic hinv.closedCycles hk hget hQs hrK hwK hwfK hP hrN hwP
    (Subtype.slrDemote_m453B hfr hfr' hsc hseq' hfg hsub hvis) hX hXal hanc hre'
  set i := π_b.pos
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: R₁) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hwAll : Write root (Q ++ .field k :: R₁)
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hEr : EnvRead Ω ⟨i, Q ++ .field k :: R₁⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: R₁⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hPf := Value.LoanSpineAlong.foldedSpine R₁ hP
  have hvar : PathElem.var ∉ Q ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQs.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr' ⊢
    exact .inr (hhs'.resKept r hr')
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- F‴ₕ at the target: the back-transport of the borrows; a crossed borrow lies above the fold -/
  have hk₀ := hinv.endKit_m196C
  have hancI : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hancE]
  have hcrossV : ∀ (q : Path) (ℓ' : LoanId) (α₀ a' : Lifetime) (τ0 τp : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead (Ω.update i out) q (.mutBorrow ℓ' α₀ (some a') τ0 τp w) →
      EnvRead Ω q (.mutBorrow ℓ' α₀ (some a') τ0 τp w₀) →
      (⟨i, Q ++ .field k :: R₁⟩ : Path) = q ++ (.deref :: S) →
      Write w₀ S (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) w →
      w.toBC = w₀.toBC := by
    intro q ℓ' α₀ a' τ0 τp w₀ w S _ h₀ hπq hW
    have hpos : q.pos = i := (congrArg Path.pos hπq).symm
    have hproj : Q ++ .field k :: R₁ = q.projs ++ .deref :: S := congrArg Path.projs hπq
    have hq : Read root q.projs (.mutBorrow ℓ' α₀ (some a') τ0 τp w₀) := by
      cases h₀ with
      | base hl' hr' =>
          rw [hpos, hl] at hl'
          cases hl'
          exact hr'
    exact Value.crossFold_toBC_m453B hrK hget' hnm hq hproj hW
  have hks := Env.endKS_wrapBack_m216A hk₀.simKitKS hk₀.fksViewHidUnprot hinv.toCore.visNS_m216A
    hew hhid hancI (EnvWrite.slrBack_m453B hhs' hEr hew)
    (fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπq hW _ b' ht => by
      unfold HasType at ht ⊢
      rw [hcrossV q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπq hW]
      exact ht)
  have hfva := hks.2 fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπq hW _ b' ht => by
    unfold HasType at ht ⊢
    rw [hcrossV q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπq hW]
    exact ht
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V :=
        (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
          Env.CurHiddenPinned2V Γ₀ Ω).writeOfSub_m216A hget hrAll hwAll hhid hancI
          fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ => by
            exfalso
            cases U with
            | nil => cases Read.det (.base rfl rfl) hmU
            | cons e U' =>
                obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
                cases e with
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
                | loan =>
                    simp only [Value.childAt, Option.some.injEq] at hd
                    subst hd
                    cases U' with
                    | nil => cases Read.det (.base rfl rfl) hdU
                    | cons e' U'' =>
                        exact hal ((Q ++ .field k :: R₁) ++ [.loan]) e' U''
                          (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) (by simp)
                          (hwAll.readback.append (Read.cons_iff.mpr
                            ⟨.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f, rfl,
                              .base rfl rfl⟩)) (by simp [Value.PinBlocks]))
  have hnvW : ¬ (Ω.update i out).VisiblePath ⟨i, Q ++ .field k :: R₁⟩ := by
    rintro ⟨x', v, hv, hvis'⟩
    change (Ω.update i out).bindings[i]? = _ at hv
    rw [Env.bindings_update Ω i out hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    change out.VisibleAlong (Q ++ .field k :: R₁) at hvis'
    have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      hwK.readback
    have hu := ((Read.visibleAlong_append hrK' _).mp hvis').2
    simp [Value.VisibleAlong] at hu
  have hdvp' := hdvp.write_notVisible_m282B hew hnvW (fun _ _ _ _ _ he => by cases he)
  have hfrm : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      fun R name w hx => by
        rcases Value.slr_read_back_m453B hhs' hx with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
        · cases he
        · cases he
        · obtain rfl := hhy.eq_of_target fun c hc => hc.not_var
          exact ⟨_, hy⟩
  have hrl : (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
    have hcnt := hhs'.rlTrueCount_eq
    have h₁ := Write.rlTrueCount_add hwP hrN
    have h₂ := Write.rlTrueCount_add hwK hrK
    have h₃ := Values.rlTrueCount_set (x := f') hget'
    simp only [Value.rlTrueCount] at h₁ h₂
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm⟩
  exact ⟨_, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hrl⟩

end BorrowCheck.LLBCA

end
