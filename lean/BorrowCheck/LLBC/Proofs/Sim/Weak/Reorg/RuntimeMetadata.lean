module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.MetadataEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack

@[expose] public section

namespace BorrowCheck.LLBCA

namespace WeakHeads

/- Pure observations of the existing mutable-link data, not a state invariant.
   Shared loans contribute only their identifier to uniqueness. -/
def loan : Value → Option (Nat × LoanId × BC.Shape × BC.LftSet)
  | .mutLoan _ ℓ _ _ τ _ => some (0, ℓ, τ.shape, ∅)
  | .cyclicMutLoan _ ℓ Α_c _ τ _ => some (1, ℓ, τ.shape, Α_c)
  | .shrLoan _ ℓ _ _ => some (2, ℓ, .lit .bool, ∅)
  | .resLoan _ ℓ _ _ _ _ _ _ _ τ _ => some (3, ℓ, τ.shape, ∅)
  | .cyclicResLoan _ ℓ Α_c _ _ τ _ _ => some (4, ℓ, τ.shape, Α_c)
  | _ => none

def borrow : Value → Option (Nat × LoanId × BC.Shape × BC.LftSet)
  | .mutBorrow ℓ _ _ _ τ _ => some (0, ℓ, τ.shape, ∅)
  | .cyclicMutBorrow ℓ Α_c _ _ _ _ _ v => some (1, ℓ, v.toBC.shape, Α_c)
  | .resBorrow _ ℓ _ _ τ _ _ _ _ _ => some (2, ℓ, τ.shape, ∅)
  | .cyclicResBorrow ℓ Α_c _ _ _ _ τ _ => some (3, ℓ, τ.shape, Α_c)
  | .pinnedMutBorrow ℓ _ _ _ τ _ _ => some (4, ℓ, τ.shape, ∅)
  | _ => none

theorem loan_id (v : Value) : v.loanId = (loan v).map (fun p => p.2.1) := by
  cases v with
  | lit l | var a v | tuple vs | box v | mutLoan vis ℓ α₀ α τ ts
  | mutBorrow ℓ α₀ α τ₀ τ v | deadMutBorrow α tp tc ov | cyclicMutLoan vis ℓ Α_c α τ ts
  | cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc v | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v
  | pinnedMutBorrow
  | shrLoan vis ℓ α v | shrBorrow ℓ α₀ τ₀ α τ | deadShrBorrow α τ ov
  | adt T n cons αs ts vs | bot ov τ | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | ifThenElse | fnPtr | variants => rfl

theorem borrow_id (v : Value) : v.mutBorrowId = (borrow v).map (fun p => p.2.1) := by
  cases v with
  | lit l | var a v | tuple vs | box v | mutLoan vis ℓ α₀ α τ ts
  | mutBorrow ℓ α₀ α τ₀ τ v | deadMutBorrow α tp tc ov | cyclicMutLoan vis ℓ Α_c α τ ts
  | cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc v | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v
  | pinnedMutBorrow
  | shrLoan vis ℓ α v | shrBorrow ℓ α₀ τ₀ α τ | deadShrBorrow α τ ov
  | adt T n cons αs ts vs | bot ov τ | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | ifThenElse | fnPtr | variants => rfl

theorem mutLoan {v : Value} {ℓ : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (h : loan v = some (0, ℓ, s, A)) :
    ∃ vis α₀ α τ ts, v = .mutLoan vis ℓ α₀ α τ ts ∧ τ.shape = s := by
  have hid : v.loanId = some ℓ := by rw [loan_id, h]; rfl
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, A, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩ |
    ⟨res, α₀, α, p, vc, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, A, β₀, β, f, ts, vc, rfl⟩
  · exact ⟨vis, α₀, α, τ, ts, rfl, by simp [loan] at h; exact h.1⟩
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h

theorem cyclicLoan {v : Value} {ℓ : LoanId} {s : BC.Shape} {Α_c : BC.LftSet}
    (h : loan v = some (1, ℓ, s, Α_c)) :
    ∃ vis α τ ts, v = .cyclicMutLoan vis ℓ Α_c α τ ts ∧ τ.shape = s := by
  have hid : v.loanId = some ℓ := by rw [loan_id, h]; rfl
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, A, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩ |
    ⟨res, α₀, α, p, vc, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, A, β₀, β, f, ts, vc, rfl⟩
  · simp [loan] at h
  · simp only [loan, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hs, rfl⟩ := h
    exact ⟨vis, α, τ, ts, rfl, hs⟩
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h

theorem mutBorrow {v : Value} {ℓ : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (h : borrow v = some (0, ℓ, s, A)) :
    ∃ α₀ α τ₀ τ u, v = .mutBorrow ℓ α₀ α τ₀ τ u ∧ τ.shape = s := by
  have hid : v.mutBorrowId = some ℓ := by rw [borrow_id, h]; rfl
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ₀, τ, u, rfl⟩ | ⟨A, α, _, tp, _, tc, u, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨α₀, α, τ₀, τ, u, rfl, by simp [borrow] at h; exact h.1⟩
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h

theorem cyclicBorrow {v : Value} {ℓ : LoanId} {s : BC.Shape} {Α_c : BC.LftSet}
    (h : borrow v = some (1, ℓ, s, Α_c)) :
    ∃ α tp₀ tp tc₀ tc u, v = .cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc u ∧ u.toBC.shape = s := by
  have hid : v.mutBorrowId = some ℓ := by rw [borrow_id, h]; rfl
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ₀, τ, u, rfl⟩ | ⟨A, α, tp₀, tp, tc₀, tc, u, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · simp [borrow] at h
  · simp only [borrow, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hs, rfl⟩ := h
    exact ⟨α, tp₀, tp, tc₀, tc, u, rfl, hs⟩
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h

theorem pinnedBorrow {v : Value} {ℓ : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (h : borrow v = some (4, ℓ, s, A)) :
    ∃ α₀ β_c τ₀ τ τ_c u, v = .pinnedMutBorrow ℓ α₀ β_c τ₀ τ τ_c u ∧ τ.shape = s := by
  have hid : v.mutBorrowId = some ℓ := by rw [borrow_id, h]; rfl
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ₀, τ, u, rfl⟩ | ⟨A, α, _, tp, _, tc, u, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩ |
    ⟨α₀, β_c, τ₀, τ, τ_c, u, rfl⟩
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h
  · exact ⟨α₀, β_c, τ₀, τ, τ_c, u, rfl, by simp [borrow] at h; exact h.1⟩

theorem resLoan {v : Value} {ℓ : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (h : loan v = some (3, ℓ, s, A)) :
    ∃ res a₀ a p c vis b₀ b f ts, v = .resLoan res ℓ a₀ a p c vis b₀ b f ts ∧ f.shape = s := by
  have hid : v.loanId = some ℓ := by rw [loan_id, h]; rfl
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h
  · exact ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl, by simp [loan] at h; exact h.1⟩
  · simp [loan] at h

theorem cyclicResLoan {v : Value} {ℓ : LoanId} {s : BC.Shape} {Α_c : BC.LftSet}
    (h : loan v = some (4, ℓ, s, Α_c)) :
    ∃ vis b₀ b f ts c, v = .cyclicResLoan vis ℓ Α_c b₀ b f ts c ∧ f.shape = s := by
  have hid : v.loanId = some ℓ := by rw [loan_id, h]; rfl
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h
  · simp [loan] at h
  · simp only [loan, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hs, rfl⟩ := h
    exact ⟨vis, b₀, b, f, ts, c, rfl, hs⟩

theorem resBorrow {v : Value} {ℓ : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (h : borrow v = some (2, ℓ, s, A)) :
    ∃ res_b a₀ a p ts b₀ b f₀ f, v = .resBorrow res_b ℓ a₀ a p ts b₀ b f₀ f ∧
      p.shape = s := by
  have hid : v.mutBorrowId = some ℓ := by rw [borrow_id, h]; rfl
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨a₀, a, p₀, p, c, rfl⟩ | ⟨A, a, _, p, _, c, v, rfl⟩ |
    ⟨_, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · simp [borrow] at h
  · simp [borrow] at h
  · exact ⟨_, a₀, a, p, ts, b₀, b, f₀, f, rfl, by simp [borrow] at h; exact h.1⟩
  · simp [borrow] at h
  · simp [borrow] at h

theorem cyclicResBorrow {v : Value} {ℓ : LoanId} {s : BC.Shape} {Α_c : BC.LftSet}
    (h : borrow v = some (3, ℓ, s, Α_c)) :
    ∃ b₀ b f₀ f p ts, v = .cyclicResBorrow ℓ Α_c b₀ b f₀ f p ts ∧ p.shape = s := by
  have hid : v.mutBorrowId = some ℓ := by rw [borrow_id, h]; rfl
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨a₀, a, p₀, p, c, rfl⟩ | ⟨A, a, _, p, _, c, v, rfl⟩ |
    ⟨_, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩
  · simp [borrow] at h
  · simp [borrow] at h
  · simp [borrow] at h
  · simp only [borrow, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hs, rfl⟩ := h
    exact ⟨b₀, b, f₀, f, p, ts, rfl, hs⟩
  · simp [borrow] at h

end WeakHeads

namespace WeakHeads

def reservedLoan (d : ReservedDescriptor) : Option (Nat × LoanId × BC.Shape × BC.LftSet) :=
  match d.family with
  | 0 => some (3, d.loan, d.base.shape, d.cycleSet)
  | 2 => some (4, d.loan, d.base.shape, d.cycleSet)
  | _ => none

def reservedBorrow (d : ReservedDescriptor) : Option (Nat × LoanId × BC.Shape × BC.LftSet) :=
  match d.family with
  | 1 => some (2, d.loan, d.base.shape, d.cycleSet)
  | 3 => some (3, d.loan, d.base.shape, d.cycleSet)
  | _ => none

theorem of_reservedDescriptor {v : Value} {d : ReservedDescriptor}
    (h : v.reservedDescriptor = some d) :
    loan v = reservedLoan d ∧ borrow v = reservedBorrow d := by
  cases v with
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at h
      subst d
      exact ⟨rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | activatedResBorrow | activatedResLoan | box | adt | bot
  | ifThenElse | fnPtr | variants => cases h

theorem reserved_transport {v : Value} {d e : ReservedDescriptor}
    (hv : v.reservedDescriptor = some d)
    (hk : d.stableKey = e.stableKey) (hc : d.cycleSet = e.cycleSet) :
    loan v = reservedLoan e ∧ borrow v = reservedBorrow e := by
  simp only [ReservedDescriptor.stableKey, Prod.mk.injEq] at hk
  obtain ⟨hf, hi, hr, hb⟩ := hk
  have hv' := of_reservedDescriptor hv
  rw [hv'.1, hv'.2]
  simp only [reservedLoan, reservedBorrow, hf, hi, hb, hc, and_self]

end WeakHeads

theorem Env.WeakWellFormed.reserved_heads {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    {π_l π_b : Path} {vl vb : Value} {ℓ : LoanId} {f_l p_b f_b : BC.Ty}
    (hl : EnvRead Ω π_l vl) (hb : EnvRead Ω π_b vb)
    {A A' : BC.LftSet}
    (hloan : WeakHeads.loan vl = some (3, ℓ, f_l.shape, A))
    (hborrow : WeakHeads.borrow vb = some (2, ℓ, p_b.shape, A'))
    (hfl : f_l.WellFormed D Δ.toBC) (hpf : BC.Compat D p_b f_b)
    (hfb : f_b.WellFormed D Δ.toBC) : BC.Compat D f_l f_b := by
  obtain ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl, hf⟩ := WeakHeads.resLoan hloan
  obtain ⟨res_b, a₁, a', p', ts', b₁, b', f₀', f', rfl, hp⟩ := WeakHeads.resBorrow hborrow
  exact BC.Compat.ofShapeRec hfl.toL hfb.toL hfl.closed hfb.closed
    (hf.symm.trans ((hs.rlRbCompat hl hb).toShape.trans
      ((hs.read hb).1.toShape.symm.trans (hp.trans hpf.toShape))))

theorem Env.WeakWellFormed.cyclic_reserved_heads {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hs : Ω.WeakWellFormed D Δ Γ)
    {π_l π_b : Path} {vl vb : Value} {ℓ : LoanId} {f_l f_b p_b : BC.Ty}
    (hl : EnvRead Ω π_l vl) (hb : EnvRead Ω π_b vb)
    {A : BC.LftSet}
    (hloan : WeakHeads.loan vl = some (4, ℓ, f_l.shape, A))
    (hborrow : WeakHeads.borrow vb = some (3, ℓ, p_b.shape, A))
    (hfl : f_l.WellFormed D Δ.toBC) (hfp : BC.Compat D f_b p_b)
    (hfb : f_b.WellFormed D Δ.toBC) : BC.Compat D f_l f_b := by
  obtain ⟨vis, b₀, b, f, ts, c, rfl, hf⟩ := WeakHeads.cyclicResLoan hloan
  obtain ⟨b₁, b', f₀', f', p', ts', rfl, hp⟩ := WeakHeads.cyclicResBorrow hborrow
  exact BC.Compat.ofShapeRec hfl.toL hfb.toL hfl.closed hfb.closed
    (hf.symm.trans ((hs.crlCrbCompat hl hb).toShape.trans
      ((hs.read hb).1.toShape.trans (hp.trans hfp.toShape.symm))))

theorem Env.WeakWellFormed.heads_transport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (hforward : ∀ {π v}, EnvRead Ω π v → ∃ w, EnvRead Ω' π w ∧
      WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w)
    (hback : ∀ {π w}, EnvRead Ω' π w → ∃ v, EnvRead Ω π v ∧
      WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.borrow v = WeakHeads.borrow w) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.loanUnique h₀ h₁
    · simpa only [WeakHeads.loan_id, he₀] using hid
    · simpa only [WeakHeads.loan_id, he₁] using hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.borrowUnique h₀ h₁
    · simpa only [WeakHeads.borrow_id, hb₀] using hid
    · simpa only [WeakHeads.borrow_id, hb₁] using hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan he₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    rcases hbr with hbr | ⟨τ_c, hbr⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro π ℓ β₀ β pin tp vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb₀
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl
    obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloan.symm
    exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
        (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
        (hf.trans (hc.toShape.trans hp))⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan he₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨π_b, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hloan.symm
    exact ⟨π_l, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩

  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

namespace WeakHeads

/-- The borrow heads before and after pinning a mutable borrow: equal, or a mutable borrow
    turned into the pinned borrow of the same loan and promise shape. -/
def PinRel (b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)) : Prop :=
  b = b' ∨ ∃ ℓ s, b = some (0, ℓ, s, ∅) ∧ b' = some (4, ℓ, s, ∅)

theorem PinRel.borrow_map {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (h : PinRel b b') : b.map (fun p => p.2.1) = b'.map (fun p => p.2.1) := by
  rcases h with rfl | ⟨ℓ, s, rfl, rfl⟩ <;> rfl

theorem PinRel.eq_of_left {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hb : ∀ ℓ s, b ≠ some (0, ℓ, s, ∅)) (h : PinRel b b') : b = b' := by
  rcases h with h | ⟨ℓ, s, h, -⟩
  · exact h
  · exact (hb ℓ s h).elim

theorem PinRel.eq_of_right {b b' : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hb : ∀ ℓ s, b' ≠ some (4, ℓ, s, ∅)) (h : PinRel b b') : b = b' := by
  rcases h with h | ⟨ℓ, s, -, h⟩
  · exact h
  · exact (hb ℓ s h).elim

end WeakHeads

theorem Env.WeakWellFormed.heads_transport_pin
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (hforward : ∀ {π v}, EnvRead Ω π v → ∃ w, EnvRead Ω' π w ∧
      WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.PinRel (WeakHeads.borrow v) (WeakHeads.borrow w))
    (hback : ∀ {π w}, EnvRead Ω' π w → ∃ v, EnvRead Ω π v ∧
      WeakHeads.loan v = WeakHeads.loan w ∧ WeakHeads.PinRel (WeakHeads.borrow v) (WeakHeads.borrow w)) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.loanUnique h₀ h₁
    · simpa only [WeakHeads.loan_id, he₀] using hid
    · simpa only [WeakHeads.loan_id, he₁] using hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, hb₁⟩ := hback hr'
    apply hs.borrowUnique h₀ h₁
    · rw [WeakHeads.borrow_id] at hid ⊢; rw [hb₀.borrow_map]; exact hid
    · rw [WeakHeads.borrow_id] at hid' ⊢; rw [hb₁.borrow_map]; exact hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan he₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    rcases hbr with hbr | ⟨τ_c, hbr⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      rcases hb' with hb' | ⟨k, sh, hk, hb'⟩
      · obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
        exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inl hbr',
          BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
            (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
            (hf.symm.trans (hc.toShape.trans hp.symm))⟩
      · simp only [WeakHeads.borrow, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨-, rfl, rfl, -⟩ := hk
        obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'
        exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
          BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
            (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
            (hf.symm.trans (hc.toShape.trans hp.symm))⟩
    · obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
      have hb' := hb'.eq_of_left (by simp [WeakHeads.borrow])
      obtain ⟨δ₀, δ, tp₀', tp', tc', vc', rfl, hp⟩ := WeakHeads.pinnedBorrow hb'.symm
      exact ⟨π_b, δ₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hbr'⟩,
        BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.2.1.toL
          (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.2.1.closed
          (hf.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro π ℓ β₀ β pin tp vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    have hb₀ := hb₀.eq_of_right (by simp [WeakHeads.borrow])
    obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb₀
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl
    obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ := WeakHeads.mutLoan hloan.symm
    exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
        (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
        (hf.trans (hc.toShape.trans hp))⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan he₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hbr', hl', hb'⟩ := hforward hbr
    have hb' := hb'.eq_of_left (by simp [WeakHeads.borrow])
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨π_b, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, he₀, hb₀⟩ := hback hr
    have hb₀ := hb₀.eq_of_right (by simp [WeakHeads.borrow])
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hl', hloan, hborrow⟩ := hforward hl
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hloan.symm
    exact ⟨π_l, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩

  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hm_r := hm_r.eq_of_right (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr
    have hm_r := hm_r.eq_of_right (by simp [WeakHeads.borrow])
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

theorem Write.weak_heads_ancestor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out old new : Value} {P : PathElems}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : Write v P new out) (hr : Read v P old) (hP : P ≠ [])
    (hv : v.WeakWellFormed D Δ) (hc : BC.Compat D old.toBC new.toBC) :
    WeakHeads.loan v = WeakHeads.loan out ∧ WeakHeads.borrow v = WeakHeads.borrow out := by
  cases hw with
  | base he hout => exact (hP he).elim
  | @cyclicMutBorrow v new out vc vc' ℓ Α_c β tp₀ tp tc₀ tc P Q hvEq hpath hout hwrite =>
      subst hvEq; subst hpath; subst hout
      have hcompat := OperandPreservation.write_toBC_compat hwrite (hr.after_child rfl)
        (OperandPreservation.LayoutTree.of_weak hD hΔ hv.2.2.1) hc
      exact ⟨rfl, congrArg (fun s => some (1, ℓ, s, Α_c)) hcompat.toShape⟩
  | var hvEq hpath hout | derefBox hvEq hpath hout | derefMutBorrow hvEq hpath hout
  | pinnedMutBorrow hvEq hpath hout
  | virtualMutLoan hvEq hpath hout | fakeMutLoan hvEq hpath hout
  | shrLoan hvEq hpath hout | bot hvEq hpath hout
  | deadMutBorrow hvEq hpath hout | deadShrBorrow hvEq hpath hout
  | activatedResBorrow hvEq hpath hout | activatedResLoan hvEq hpath hout
  | resLoan hvEq hpath hout | cyclicResLoan hvEq hpath hout
  | ifThenElse hvEq hpath hout =>
      subst hvEq; subst hout
      exact ⟨rfl, rfl⟩
  | fieldTuple hvEq hg hpath hout | fieldAdt hvEq hg hpath hout
  | fieldVariants hvEq hg hpath hout =>
      subst hvEq; subst hout
      exact ⟨rfl, rfl⟩

theorem EnvWrite.read_heads_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : BC.Compat D old.toBC new.toBC)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hheads : WeakHeads.loan old = WeakHeads.loan new ∧
      WeakHeads.borrow old = WeakHeads.borrow new)
    {π : Path} {v : Value} (hv : EnvRead Ω' π v) :
    ∃ u, EnvRead Ω π u ∧
      WeakHeads.loan u = WeakHeads.loan v ∧ WeakHeads.borrow u = WeakHeads.borrow v := by
  rcases hw.read_cases hv with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · exact ⟨v, hold, rfl, rfl⟩
  · cases S with
    | nil =>
        have he := hnew.det (.base rfl rfl)
        subst v
        exact ⟨old, hr.append (.base rfl rfl), hheads⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hnew
        have hold : Read old (e :: S) v :=
          Read.cons_iff.mpr ⟨child, (hchildren e).trans he, hchild⟩
        exact ⟨v, hr.append hold, rfl, rfl⟩
  · have hr' : EnvRead Ω (π ++ S) old := hp ▸ hr
    obtain ⟨u₀, hu₀, hread⟩ := hr'.split
    have he := hu₀.det hu
    subst u₀
    exact ⟨u, hu, hwrite.weak_heads_ancestor hD hΔ hread hS (hu.weak_value hb) hc⟩

/-- `EnvWrite.read_heads_back` up to a reflexive relation between the borrow heads of the
    overwritten and the written value. -/
theorem EnvWrite.read_heads_rel
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {R : Option (Nat × LoanId × BC.Shape × BC.LftSet) →
      Option (Nat × LoanId × BC.Shape × BC.LftSet) → Prop}
    (hR : ∀ b, R b b)
    {p : Path} {old new : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : BC.Compat D old.toBC new.toBC)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hheads : WeakHeads.loan old = WeakHeads.loan new ∧
      R (WeakHeads.borrow old) (WeakHeads.borrow new))
    {π : Path} {v : Value} (hv : EnvRead Ω' π v) :
    ∃ u, EnvRead Ω π u ∧
      WeakHeads.loan u = WeakHeads.loan v ∧ R (WeakHeads.borrow u) (WeakHeads.borrow v) := by
  rcases hw.read_cases hv with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · exact ⟨v, hold, rfl, hR _⟩
  · cases S with
    | nil =>
        have he := hnew.det (.base rfl rfl)
        subst v
        exact ⟨old, hr.append (.base rfl rfl), hheads⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hnew
        have hold : Read old (e :: S) v :=
          Read.cons_iff.mpr ⟨child, (hchildren e).trans he, hchild⟩
        exact ⟨v, hr.append hold, rfl, hR _⟩
  · have hr' : EnvRead Ω (π ++ S) old := hp ▸ hr
    obtain ⟨u₀, hu₀, hread⟩ := hr'.split
    have he := hu₀.det hu
    subst u₀
    obtain ⟨hl, hm⟩ := hwrite.weak_heads_ancestor hD hΔ hread hS (hu.weak_value hb) hc
    exact ⟨u, hu, hl, hm ▸ hR _⟩

private theorem updateElems_self {es : List EnvElem} {i : Nat} {v : Value}
    (hl : (Env.mk es ∅).lookup i = some v) : Env.updateElems es i v = es := by
  induction es generalizing i with
  | nil => simp [Env.lookup, Env.bindings] at hl
  | cons e es ih =>
      cases e with
      | frame =>
          exact congrArg (EnvElem.frame :: ·) (ih hl)
      | binding b w =>
          cases i with
          | zero =>
              simp [Env.lookup, Env.bindings] at hl
              subst v
              rfl
          | succ i =>
              exact congrArg (EnvElem.binding b w :: ·) (ih hl)

theorem Env.update_self {Ω : Env} {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : Ω.update i v = Ω := by
  cases Ω with
  | mk es U => exact congrArg (fun es' => Env.mk es' U) (updateElems_self hl)

theorem EnvWrite.reverse {Ω Ω' : Env} {p : Path} {old new : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old) : EnvWrite Ω' p old Ω := by
  cases hw with
  | @base root out hl hwrite hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hread =>
          have he : root' = root := Option.some.inj (hl'.symm.trans hl)
          subst root'
          exact .base (Env.lookup_update_self hl) (hwrite.replace hread.write_self)
            (Env.update_override.trans (Env.update_self hl)).symm

theorem EnvWrite.weak_runtime_metadata
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hs : Ω.WeakWellFormed D Δ Γ) (hnew : new.WeakWellFormed D Δ)
    (hc : BC.Compat D old.toBC new.toBC)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hheads : WeakHeads.loan old = WeakHeads.loan new ∧
      WeakHeads.borrow old = WeakHeads.borrow new) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnew hr hc
  apply hs.heads_transport hb
  · intro π v hread
    obtain ⟨u, hu, hl, hm⟩ := (hw.reverse hr).read_heads_back hs.declsWf hs.tyVarsWf
      hb hw.readback hc.symm (fun e => (hchildren e).symm) ⟨hheads.1.symm, hheads.2.symm⟩ hread
    exact ⟨u, hu, hl.symm, hm.symm⟩
  · intro π v hread
    exact hw.read_heads_back hs.declsWf hs.tyVarsWf hs.bindingsWf hr hc hchildren hheads hread

private theorem metadata_of_shape
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hs : Ω.WeakWellFormed D Δ Γ) (hnew : new.WeakWellFormed D Δ)
    (hshape : old.toBC.shape = new.toBC.shape)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hheads : WeakHeads.loan old = WeakHeads.loan new ∧
      WeakHeads.borrow old = WeakHeads.borrow new) : Ω'.WeakWellFormed D Δ Γ :=
  hw.weak_runtime_metadata hr hs hnew
    (BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC (hs.read hr).toBC_closed
      hnew.toBC_closed hshape) hchildren hheads

theorem EnvWrite.weak_deadMutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Ty} {ov : Option Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.deadMutBorrow α tp₀ tp tc₀ tc ov))
    (hw : EnvWrite Ω π (.deadMutBorrow none tp₀ tp tc₀ tc ov) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hv := hs.read hr
  have hnew : (Value.deadMutBorrow none tp₀ tp tc₀ tc ov).WeakWellFormed D Δ := by
    cases ov with
    | none => exact hv
    | some v =>
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hct, hww⟩ := hv
        exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇,
          hct.trans (.mutBorrow rfl rfl (.refl) (.refl)), hww⟩
  exact metadata_of_shape hw hr hs hnew
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases ov with
      | none => simp [Value.childAt]
      | some v =>
          cases e with
          | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_deadShrBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {ov : Option Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.deadShrBorrow α τ₀ τ ov))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ ov) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hv := hs.read hr
  have hnew : (Value.deadShrBorrow none τ₀ τ ov).WeakWellFormed D Δ := by
    cases ov with
    | none => exact hv
    | some v =>
        obtain ⟨h₁, h₂, h₃, hct, hww⟩ := hv
        exact ⟨h₁, h₂, h₃, hct.trans (.shrBorrow rfl rfl (.refl)), hww⟩
  exact metadata_of_shape hw hr hs hnew
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases ov with
      | none => simp [Value.childAt]
      | some v =>
          cases e with
          | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_shrBorrow_keep
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
    (by simp [Value.toBC, BC.Ty.shape]) (fun _ => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_shrBorrow_kill
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  have hv := hs.read hr
  metadata_of_shape hw hr hs ⟨hv.2.2, hv.1, hv.2.1⟩
    (by simp [Value.toBC, BC.Ty.shape]) (fun _ => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_shrLoan_end
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.shrLoan vis ℓ α v))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none v) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  apply metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
  · cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | ifThenElse | field i => rfl
  · exact ⟨rfl, rfl⟩

theorem EnvWrite.weak_mutBorrow_keep
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ : BC.Ty} {v : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ₀ τ v))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ₀ τ v) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases e with
      | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_cyclicMutBorrow_keep
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Ty} {v : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc v))
    (hw : EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none tp₀ tp tc₀ tc v) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases e with
      | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_pinnedMutBorrow_reset
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {tp₀ tp tc : BC.Ty} {v : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β tp₀ tp tc v))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none tp₀ tp tc v) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases e with
      | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

theorem EnvWrite.weak_cyclicMutLoan_end
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Ty} {ts : List BC.Ty}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ ts))
    (hw : EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ ts) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  apply metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
  · cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | ifThenElse | field i => rfl
  · exact ⟨rfl, rfl⟩

theorem EnvWrite.weak_fakeMutLoan_end
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α : Option Lifetime} {v : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.fakeMutLoan α v))
    (hw : EnvWrite Ω π (.fakeMutLoan none v) Ω') :
    Ω'.WeakWellFormed D Δ Γ :=
  metadata_of_shape hw hr hs (by simpa only [Value.WeakWellFormed] using hs.read hr)
    (by simp [Value.toBC, BC.Ty.shape]) (by
      intro e
      cases e with
      | var | deref | loan | bot | cycle | ifThenElse | field i => rfl) ⟨rfl, rfl⟩

end BorrowCheck.LLBCA

end
