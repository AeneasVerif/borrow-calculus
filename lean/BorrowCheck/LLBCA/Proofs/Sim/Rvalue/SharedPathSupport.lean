module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- An existing exact-image path witness with its BC path existentially hidden. -/
def Value.ImageSupportedPath (v : Value) (P : PathElems) : Prop :=
  ∃ Pi, v.RealizesPath Pi P

theorem Value.ImageSupportedPath.tail {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.ImageSupportedPath (e :: P)) (hc : v.childAt e = some c) :
    c.ImageSupportedPath P := by
  obtain ⟨Pi, h⟩ := h
  cases h with
  | hidden hv hp hi =>
      cases hp
      subst hv
      simp only [Value.childAt, Option.some.injEq] at hc
      subst c
      exact ⟨_, hi⟩
  | nil hp hq => cases hq
  | step hg hp hchild hq hi hs =>
      cases hq
      have he := Option.some.inj (hc.symm.trans hchild)
      subst c
      exact ⟨_, hi⟩

theorem Value.ImageSupportedPath.imageStep {v : Value} {e : PathElem} {P : PathElems}
    (h : v.ImageSupportedPath (e :: P))
    (hg : ∀ ℓ α c, v ≠ .shrLoan false ℓ α c) : v.ImagePathStep e := by
  obtain ⟨Pi, h⟩ := h
  cases h with
  | hidden hv hp hi => exact (hg _ _ _ hv).elim
  | nil hp hq => cases hq
  | step hg hp hc hq hi hs =>
      cases hq
      exact hs

theorem Value.HiddenPeel.closedCycles {v w : Value} {P : PathElems}
    (h : v.HiddenPeel P w) (hc : v.ClosedCycles) : w.ClosedCycles := by
  induction h with
  | done hg hp hw => subst hw; exact hc
  | loan hv hp hi ih =>
      subst hv
      exact ih (hc.child (e := .loan) trivial rfl)

private theorem dead_not_nonempty {Γ : BC.LftCtx} {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (hl : BC.LftLiveOpt Γ α) : False := by
  cases hd with
  | emptyDead hempty₀ =>
      subst hempty₀
      exact hl
  | dead hdeq hn =>
      cases hdeq
      exact hn hl

theorem Value.ReservedImage.not_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {α : Option Lifetime} {p c : BC.Ty}
    (h : v.ReservedImage (.mutBorrow α p c)) (hw : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) (hc : v.ClosedCycles) : False := by
  cases v with
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hal.2.2.1).elim
          | true => simp [Value.ReservedImage, Value.toBC] at h
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResLoan vis =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hal.2.1
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResBorrow => exact hc.cyclicResBorrow_elim
  | resBorrow res =>
      cases res with
      | false => exact (hw.2.2.2.1 rfl).not_live hal.2.1
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | activatedResLoan | activatedResBorrow =>
      simp [Value.ReservedImage, Value.toBC] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | box | adt | variants | bot | ifThenElse | fnPtr => simp [Value.ReservedImage] at h

theorem Value.ReservedImage.not_dead_mutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {α : Option Lifetime} {f : BC.Ty}
    (h : v.ReservedImage (.mutLoan α f)) (hw : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) (hd : BC.LftDead Γ α) : False := by
  cases v with
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact (((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hal.2.2.1).elim
          | true =>
              simp only [Value.ReservedImage, Value.toBC, BC.Ty.mutLoan.injEq,
                BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h
              rw [← h.1.1] at hd
              exact (hd.leDead hw.2.1).not_live hal.2.2.1
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResLoan vis =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hal.2.1
      | true =>
          simp only [Value.ReservedImage, Value.toBC, BC.Ty.mutLoan.injEq,
            BC.LftVar.monadLift_eq_ofOpt, ← BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_inj] at h
          rw [← h.1.1] at hd
          exact hd.not_live hal.2.1
  | resBorrow res =>
      cases res with
      | false => simp [Value.ReservedImage, Value.toBC] at h
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
      simp [Value.ReservedImage, Value.toBC] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | box | adt | variants | bot | ifThenElse | fnPtr => simp [Value.ReservedImage] at h

/-- An accessible exact RL image comes from a visible pending RL, not an
activated annotation or an opaque retained future. -/
theorem Value.toBC_liveResLoan_inv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {α β : Option Lifetime}
    {p c f : BC.Ty} (hw : v.WellFormed D Δ Γ Α)
    (hal : v.AllValidLifetimes Γ) (hc : v.ClosedCycles)
    (hg : ∀ ℓ a w, v ≠ .shrLoan false ℓ a w)
    (he : v.toBC = .resLoan α p c β f) (ha : BC.LftLiveOpt Γ α) :
    ∃ a : Lifetime, α = some a ∧ ∃ ℓ a₀ current vis b₀, ∃ b : Lifetime, ∃ f₀ ts,
      v = .resLoan true ℓ a₀ (some a) p current vis b₀ b f₀ ts ∧
      β = some b ∧ current.toBC = c ∧ latestFuture f₀ ts = f := by
  cases v with
  | resLoan res ℓ a₀ a p₀ current vis b₀ b f₀ ts =>
      obtain ⟨b, rfl, hbLive⟩ := LftLe.live_right_coe hw.2.1 b₀ rfl hal.2.2.1
      cases res with
      | false =>
          cases vis with
          | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hbLive).elim
          | true => simp [Value.toBC] at he
      | true =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at he
          obtain ⟨rfl, rfl, hcurrent, hb, hf⟩ := he
          rcases a with _ | a
          · exact ha.elim
          · exact ⟨a, rfl, ℓ, a₀, current, vis, b₀, b, f₀, ts, rfl, hb.symm, hcurrent, hf⟩
  | activatedResLoan a p₀ c₀ b f₀ l =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at he
      exact (dead_not_nonempty (he.1 ▸ hw.1) ha).elim
  | fnPtr f τs τ_fn =>
      simp only [Value.toBC] at he
      exact (Value.WellFormed.visibleFnPtr_foreign_absurd hw (by rw [he]; rfl)).elim
  | mutLoan vis =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.toBC] at he
  | cyclicMutLoan => exact hc.root_not_target.elim
  | cyclicResLoan vis =>
      cases vis with
      | false => exact ((hw.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.toBC] at he
  | shrLoan vis ℓ a w =>
      cases vis with
      | false => exact (hg ℓ a w rfl).elim
      | true => simp [Value.toBC] at he
  | adt T n cons αs τs vs =>
      cases cons with
      | true => simp [Value.toBC] at he
      | false =>
          cases αs with
          | none => simp [Value.toBC] at he
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp [Value.toBC] at he
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC] at he
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC] at he
          | true => simp [Value.toBC] at he
  | ifThenElse s b v τ_i_0 τ =>
      cases b with
      | false | true => simp [Value.toBC] at he
  | resBorrow res =>
      cases res with
      | false => simp [Value.toBC] at he
      | true => simp [Value.toBC] at he
  | var | tuple | box | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrBorrow | deadShrBorrow | bot | activatedResBorrow
  | cyclicResBorrow | variants => simp [Value.toBC] at he

/-- Restricted-capability evaluation stays within a locally cycle-closed
source. Unlike absence of the `cycle` symbol, this excludes whole CRB jumps. -/
theorem PlaceEval.noShrDeref_writeRead
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k out π') (hc : v.ClosedCycles) (hk : k = .noShrDeref) :
    ∃ Q, π' = ⟨π.pos, π.projs ++ Q⟩ ∧ WriteRead v Q out := by
  induction hp with
  | base hP hv =>
      subst hv
      exact ⟨[], by simp, .base rfl rfl⟩
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .ifThenElse) trivial rfl) hk
      exact ⟨.ifThenElse :: Q, by simpa [List.append_assoc] using hq,
        .ifThenElse rfl rfl hr⟩
  | derefBox hv hP hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .deref) trivial rfl) hk
      exact ⟨.deref :: Q, by simpa [List.append_assoc] using hq, .derefBox rfl rfl hr⟩
  | derefMutBorrow hv hP ha hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .deref) trivial rfl) hk
      exact ⟨.deref :: Q, by simpa [List.append_assoc] using hq, .derefMutBorrow rfl rfl hr⟩
  | derefPinnedMutBorrow hv hP ha hi ih =>
      subst hk
      rcases ha with he | ⟨γ, he, -⟩
      · cases he
      · cases he
  | derefMutBorrowDerefCapa hv hP he ha hi ih =>
      subst hk
      cases he
  | derefShrBorrow hv hr ha hi ih =>
      subst hk
      rcases ha with he | ⟨β, he, hl⟩
      · cases he
      · cases he
  | enterVirtualMutLoan hv ha hi ih =>
      subst hk
      rcases ha with he | ⟨β, he⟩
      · cases he
      · cases he
  | enterSharedLoan hv hn hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, by simpa [List.append_assoc] using hq, .shrLoan rfl rfl hr⟩
  | enterFakeMutLoan hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, by simpa [List.append_assoc] using hq, .fakeMutLoan rfl rfl hr⟩
  | enterReservedLoan hv hn hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, by simpa [List.append_assoc] using hq, .resLoan rfl rfl hr⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, by simpa [List.append_assoc] using hq, .activatedResLoan rfl rfl hr⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .loan) trivial rfl) hk
      exact ⟨.loan :: Q, by simpa [List.append_assoc] using hq, .activatedResBorrow rfl rfl hr⟩
  | cyclicMutLoan hv hr hi ih | cyclicResBorrow hv hP ha hr hi ih =>
      subst hv
      exact hc.root_not_target.elim
  | enterVirtualBottom hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, by simpa [List.append_assoc] using hq, .virtualBottom rfl rfl hr⟩
  | enterDeadMutBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, by simpa [List.append_assoc] using hq, .deadMutBorrow rfl rfl hr⟩
  | enterDeadShrBorrow hv hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .bot) trivial rfl) hk
      exact ⟨.bot :: Q, by simpa [List.append_assoc] using hq, .deadShrBorrow rfl rfl hr⟩
  | fieldTuple hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .field _) trivial
        (by simpa only [Value.childAt] using hg)) hk
      exact ⟨.field _ :: Q, by simpa [List.append_assoc] using hq, .fieldTuple rfl hg rfl hr⟩
  | fieldAdt hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .field _) trivial
        (by simpa only [Value.childAt] using hg)) hk
      exact ⟨.field _ :: Q, by simpa [List.append_assoc] using hq, .fieldAdt rfl hg rfl hr⟩
  | fieldVariants hv hg hP hi ih =>
      subst hv
      obtain ⟨Q, hq, hr⟩ := ih (hc.child (e := .field _) trivial
        (by simpa only [Value.childAt] using hg)) hk
      exact ⟨.field _ :: Q, by simpa [List.append_assoc] using hq, .fieldVariants rfl hg rfl hr⟩

end BorrowCheck.LLBCA

end
