module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF521b
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509c

/-! # The fold pass under R10.3: index-free moves carry R10.3 or have an alternative (round m521B)

Proof-only (`reports/bc3-wB-m521.md`, m517I's I-4). A current-frame fold-field move that writes an
index-free, non-loan node (`⊥ τ_b`; a mutable borrow type with a dead region: NORM's `&∅ mut`,
DEAD-RIGHT-F's view) at a loan path of the field, whose new field re-checks at the fold's value
index: under R10.3 the new field is typed at `∅` (`BC.SubtypeTF.ffCarry_m521B`), or the `∅` typing
of the old field judges strictly above the node by a live RightForget (WRAP-V-F at `∅`,
`Env.altFieldDesc_m509B`) or Dead-Right at a mutable borrow (DEAD-RIGHT-F at `∅`,
`Env.altDescLeaf_m509B`): an R10.3-keeping alternative (`Env.PassAltFF_m503A`). -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- (round m521B) `Env.altFieldDesc_m509B` with the pass's subject anywhere below the node path `W`
    (an `SLPathFP`) of the rewrite: WRAP-V-F at a RightForget of the `∅` descent at a prefix of `W`'s
    image is an R10.3-keeping alternative. Same proof. -/
theorem Env.altFieldDescW_m521B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {W S : PathElems} {W' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsW : vs[k].SLPathFP W W') (hrM : Read vs[k] (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ W ++ S) (hvR : vs[k].NoVmlAlong (W ++ S)) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : W' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := Value.SLPathFP.split_fwv hsW hPe hst
  rw [List.append_assoc] at hrM hbR hvR
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  cases BC.Ty.LoanAtFP.det_fwv hst (hs₁.read_toBC hrN)
  have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
  obtain ⟨out, hst', hff⟩ := Env.FoldWrapVStepM.of_selfTypedFF_m509B (Mb := Value.HoldsOpenMb) hwf
    hhw hcur hget hQ hrK hk hs₁.loanSpine hrN hρl hfg
    (fun T_d' hT' hk'' f' hwv => by
      cases hT.unique hT'
      exact (hrb _ _ (hs₁.write_toBC hrN hwv) hleaf).toSubtype.of_empty_alpha)
    (fun T_d' hT' hk'' f' hwv => by
      cases hT.unique hT'
      exact (hrb _ _ (hs₁.write_toBC hrN hwv) hleaf).toSubtype)
    ⟨R₂ ++ S, ℓ, α₀, α, τ_p_0, τ_p, w, hR₂, fun hb => hbR (List.mem_append_right _ hb),
      hvR.drop hrN⟩
  exact ⟨_, hff, .inr hst'⟩

/-- **An index-free fold-field rewrite under R10.3** (round m521B): the new field is typed at `∅`,
    or an R10.3-keeping alternative exists. The rewritten node is at the loan path `W` of the field
    (`Value.SLPathFP`, image `W'`); the pass's subject `M` is below it (at `W ++ S`). -/
theorem Env.ffIdxFree_m521B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {W S : PathElems} {W' : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsW : vs[k].SLPathFP W W') (hrM : Read vs[k] (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ W ++ S) (hvR : vs[k].NoVmlAlong (W ++ S))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {N u σ' : BC.Ty} (hrep : BC.Ty.LoanReplaceFP vs[k].toBC W' N u σ')
    (hWN : BC.Ty.LoanAtFP vs[k].toBC W' N)
    (hwu : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC →
      u.WellFormed D Δ.toBC) (hcu : BC.Compat D N u) (hu : u.NoLoanHead_m521B)
    (hidx : u.WellFormed D Δ.toBC →
      (∀ Γ'' Β Β' y, BC.Ctx.Le (Env.hctx Γ Ω) Γ'' → BC.SubtypeTF D Δ.toBC Γ'' Β u y →
        BC.SubtypeTF D Δ.toBC Γ'' Β' u y) ∧
      (∀ Γ'' Β Β' b, BC.Ctx.Le (Env.hctx Γ Ω) Γ'' → BC.Forgettable D Δ.toBC Γ'' Β b u →
        BC.Forgettable D Δ.toBC Γ'' Β' b u))
    {Αv : BC.LftSet}
    (hv : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αv σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∨
      Env.PassAltFF_m503A D Δ Γ Ω := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hTF := (hff.fieldTy_m503A hget hrK hT hk hk').toTransFree hD hfwf
  have hwu' := hwu hτkwf
  have hwσ' := (BC.Ty.LoanReplaceFP.wf_m348A hrep hfwf hwu' hcu).1
  obtain ⟨hfree, hfu⟩ := hidx hwu'
  rcases BC.SubtypeTF.ffCarry_m521B hD hWN hfwf hwσ' hτkwf hrep hu hfree hfu hTF
      (hv.toTransFree hD hwσ') with
    h0 | ⟨P₁, P₂, u₁, ρ, τ', Α', hPe, hlt₁, hρ, hkill, hfg, hr₁⟩ |
      ⟨P₁, P₂, a, p, c, β, τ'_p, τ'_c, Α', hPe, hP₂, hlt₁, hd, hfg, hcp, ht₁, hr₁⟩
  · exact .inl h0
  · -- a live RightForget above the node: WRAP-V-F at `∅`
    exact .inr (Env.altFieldDescW_m521B hwf hhw hcur hget hQ₀ hrK hk hsW hrM hbR hvR hT hk' hPe
      hlt₁ hρ hkill hfg hr₁)
  · -- Dead-Right at a mutable borrow above the node: DEAD-RIGHT-F at `∅`
    obtain ⟨R₁, R₂, ℓ₁, α₀₁, a₁, τp0₁, τp₁, w₁, rfl, hs₁, hrN₁, he₁⟩ :=
      hsW.mutAt_m509B hPe hP₂ hlt₁
    simp only [Value.toBC] at he₁
    rw [← he₁] at hr₁ hfg hcp
    exact .inr (Env.altDescLeaf_m509B hwf hhw hcur hget hQ₀ hrK hk hs₁ hrN₁ hT hk' ht₁ hr₁ hd hfg
      hcp)

/-- A loan spine crossing no node with a hard initial lifetime strictly above its end is a path
    through structural heads and fake / shared loans (`Value.SLPathFP`), in a value whose sets of
    variants are guarded (merge m639: the step into a set of variants needs its actual constructor
    to have an entry). -/
theorem Value.LoanSpineAlong.slPath_m521B : ∀ (P : PathElems) {v : Value},
    v.LoanSpineAlong false P → (∀ P' S y, P = P' ++ S → S ≠ [] → Read v P' y → y.hardInitLfts = ∅) →
    v.VariantsGuarded_m637 → ∃ P', v.SLPathFP P P'
  | [], _, _, _, _ => ⟨[], .nil⟩
  | e :: P, v, h, hh, hg => by
      have hh' : ∀ {c : Value}, v.childAt e = some c →
          ∀ P' S y, P = P' ++ S → S ≠ [] → Read c P' y → y.hardInitLfts = ∅ :=
        fun hc P' S y hPS hS hy => hh (e :: P') S y (by rw [hPS]; rfl) hS
          (Read.cons_iff.mpr ⟨_, hc, hy⟩)
      have hroot : v.hardInitLfts = ∅ := hh [] (e :: P) v rfl (List.cons_ne_nil _ _) (.base rfl rfl)
      have hg' : ∀ {c : Value}, v.childAt e = some c → c.VariantsGuarded_m637 :=
        fun hc => hg.child_m638 hc
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hP⟩ := h
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P hP
                (hh' (by simp [Value.childAt, hc]))
                (hg' (by simp [Value.childAt, hc]))
              exact ⟨_, .tuple hc hs⟩
          | _ => exact h.elim
      | box c =>
          cases e with
          | deref =>
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P h
                (hh' (by simp [Value.childAt]))
                (hg' (by simp [Value.childAt]))
              exact ⟨_, .box hs⟩
          | _ => exact h.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
          cases e with
          | deref =>
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P h
                (hh' (by simp [Value.childAt]))
                (hg' (by simp [Value.childAt]))
              exact ⟨_, .mutBorrow hs⟩
          | _ => exact h.elim
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hP⟩ := h
                  obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P hP
                    (hh' (by simp [Value.childAt, hc]))
                    (hg' (by simp [Value.childAt, hc]))
                  exact ⟨_, .adt hc hs⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | fakeMutLoan α c =>
          cases e with
          | loan =>
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P h
                (hh' (by simp [Value.childAt]))
                (hg' (by simp [Value.childAt]))
              exact ⟨_, .fakeMutLoan hs⟩
          | _ => exact h.elim
      | shrLoan b ℓ α c =>
          cases e with
          | loan =>
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P h
                (hh' (by simp [Value.childAt]))
                (hg' (by simp [Value.childAt]))
              cases b with
              | true => exact ⟨_, .shrLoanVis hs⟩
              | false => exact ⟨_, .shrLoanHid hs⟩
          | _ => exact h.elim
      | resLoan res _ α₀ _ _ _ _ β₀ _ _ _ =>
          simp only [Value.hardInitLfts] at hroot
          cases res with
          | true => simp at hroot
          | false => simp at hroot
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hP⟩ := h
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P hP
                (hh' (by simp [Value.childAt, hc]))
                (hg' (by simp [Value.childAt, hc]))
              exact ⟨_, .variants (hg [] T n τs vs V (.base rfl rfl)) hc hs⟩
          | _ => exact h.elim
      | ifThenElse s b c τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              obtain ⟨P', hs⟩ := Value.LoanSpineAlong.slPath_m521B P h
                (hh' (by simp [Value.childAt]))
                (hg' (by simp [Value.childAt]))
              cases b with
              | true => exact ⟨_, .iteT hs⟩
              | false => exact ⟨_, .iteF hs⟩
          | _ => exact h.elim
      | activatedResBorrow =>
          cases e with
          | loan => exact absurd h.1 (by decide)
          | _ => exact h.elim
      | activatedResLoan =>
          cases e with
          | loan => exact absurd h.1 (by decide)
          | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- **R10.3 across a located fold-field write along a loan spine of any kind** (round m521B; the
    `act` twin of `Env.stepFF_of_write_m493B` + `Env.FoldFieldFF_m490B.ff`): the node `N` at the loan
    spine `R` (activated contents allowed) of the field `k` is replaced by `u` keeping R10.3, the new
    field is typed at `∅`, and the step keeps `Γ^Ω`. -/
theorem Env.ffOfWrite_m521B {Ω Ω' : Env} {i : Nat} {b : Binder} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {act : Bool} {R : PathElems} {N u out : Value}
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong act R) (hrN : Read vs[k] R N)
    (hw : Write root (Q₀ ++ .field k :: R) u out) (hΩ' : Ω' = Ω.update i out)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hu : N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω))
    (hre0 : ∀ f', Write vs[k] R u f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) ∅ f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨f', hwP⟩ := read_write_exists hrN u
  obtain ⟨out', hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hw' : Write root (Q₀ ++ .field k :: R) u out' :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  cases Write.det hw hw'
  subst hΩ'
  have hK := hff.read_m487A hget hrK
  have hvk : vs[k].FFAR D Δ (Env.hctx Γ Ω) := (Value.FFAR_iff_children.mp hK).2 (.field k) vs[k]
    (by simp [Value.childAt, List.getElem?_eq_getElem hk])
  exact hff.update_same_m487A hget hW ((hff.root_m487A hget).writeField hrK hwK hk
    (hvk.write_loanSpine_m490B hP hrN hwP hu) fun T_d hT hk' => hre0 f' hwP T_d hT hk')

end BorrowCheck.LLBCA

end
