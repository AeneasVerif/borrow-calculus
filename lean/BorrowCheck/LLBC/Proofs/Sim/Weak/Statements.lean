module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignReloc

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.WeakWellFormed.swap_heads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {a b : Value} (hs : (Env.consAnon a (Env.consAnon b Ω)).WeakWellFormed D Δ Γ) :
    (Env.consAnon b (Env.consAnon a Ω)).WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    exact hs.bindingsWf p (by
      simp only [Env.bindings_consAnon, List.mem_cons]
      rcases hp with hp | hp | hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp))
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨ρ', hR', h'⟩ := envRead_swap_heads hr'
    have he := hs.loanUnique h h' hid hid'
    subst ρ'
    exact headSwapCorr_inj hR'.symm hR.symm
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨ρ', hR', h'⟩ := envRead_swap_heads hr'
    have he := hs.borrowUnique h h' hid hid'
    subst ρ'
    exact headSwapCorr_inj hR'.symm hR.symm
  · intro π vis ℓ α₀ α τ ts hr
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := hs.mlToMb h
    rcases hb with hb | ⟨τ_c, hβ, hb⟩
    · obtain ⟨σ', hS, hb'⟩ := envRead_swap_heads hb
      exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inl hb', ht⟩
    · obtain ⟨σ', hS, hb'⟩ := envRead_swap_heads hb
      exact ⟨σ', β₀, β, tp₀, tp, vc, Or.inr ⟨τ_c, hβ, hb'⟩, ht⟩
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨σ, vis, α₀, α, τ, ts, hl, ht⟩ := hs.mbToMl h
    obtain ⟨σ', hS, hl'⟩ := envRead_swap_heads hl
    exact ⟨σ', vis, α₀, α, τ, ts, hl', ht⟩
  · intro π vis ℓ A α τ ts hr
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := hs.cmlToCmb h
    obtain ⟨σ', hS, hb'⟩ := envRead_swap_heads hb
    exact ⟨σ', β, tp₀, tp, tc₀, tc, vc, hb', ht⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨ρ, hR, h⟩ := envRead_swap_heads hr
    obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := hs.cmbToCml h
    obtain ⟨σ', hS, hl'⟩ := envRead_swap_heads hl
    exact ⟨σ', vis, α, τ, ts, hl', ht⟩

  · intros; rename_i hl hb
    obtain ⟨ρ_l, hrel_l, hl₀⟩ := envRead_swap_heads hl
    obtain ⟨ρ_b, hrel_b, hb₀⟩ := envRead_swap_heads hb
    exact hs.rlRbCompat hl₀ hb₀
  · intros; rename_i hl hb
    obtain ⟨ρ_l, hrel_l, hl₀⟩ := envRead_swap_heads hl
    obtain ⟨ρ_b, hrel_b, hb₀⟩ := envRead_swap_heads hb
    exact hs.crlCrbCompat hl₀ hb₀

theorem Env.WeakWellFormed.restore_move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {w v : Value} {i : Nat} {Pi : PathElems} {τ : BC.Value}
    (hs : (Env.consAnon v Ω').WeakWellFormed D Δ Γ)
    (hlook : Ω.lookup i = some w) (hread : MutRead w Pi v)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) Ω') :
    Ω.WeakWellFormed D Δ Γ := by
  cases hw with
  | @base root out hl hwrite hΩ =>
      have he : root = w := Option.some.inj (hl.symm.trans hlook)
      subst root
      subst Ω'
      have hwriteEnv : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ) (Ω.update i out) :=
        .base hlook hwrite rfl
      have hlookup := hlook
      simp only [Env.lookup] at hlookup
      obtain ⟨⟨b, w₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hlookup
      dsimp at he
      subst w₀
      have hv : v.WeakWellFormed D Δ := hs.bindingsWf (.anon, v) (by simp)
      have htail : ∀ p ∈ (Ω.update i out).bindings, p.2.WeakWellFormed D Δ :=
        fun p hp => hs.bindingsWf p (by
          simp only [Env.bindings_consAnon, List.mem_cons]
          exact Or.inr hp)
      have hout : out.WeakWellFormed D Δ :=
        (EnvRead.base (π := ⟨i, []⟩) (Env.lookup_update_self hlook) (.base rfl rfl)).weak_value htail
      have hreverse : Write out Pi v w := hwrite.replace hread.write_self
      have hreadBot : MutRead out Pi (.bot none τ) := hread.write_new hwrite
      have hcompat : BC.Compat D (Value.bot none τ).toBC v.toBC := by
        simp only [Value.toBC]
        exact .bot rfl hc.symm
      have hwf := hreverse.weakWellFormed hs.declsWf hs.tyVarsWf hout hv hreadBot.toRead hcompat
      refine ⟨hs.declsWf, hs.tyVarsWf, update_forall_restore hget htail hwf,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
        obtain ⟨ρ₀, r'₀, hrel₀, ht₀, hi₀⟩ := reloc_out_loan hlook hread hwriteEnv hid₀ hr₀
        obtain ⟨ρ₁, r'₁, hrel₁, ht₁, hi₁⟩ := reloc_out_loan hlook hread hwriteEnv hid₁ hr₁
        have he := hs.loanUnique ht₀ ht₁ hi₀ hi₁
        subst ρ₁
        exact (hrel₀.source_inj hrel₁).symm
      · intro π₀ π₁ ℓ r₀ r₁ hr₀ hr₁ hid₀ hid₁
        obtain ⟨ρ₀, r'₀, hrel₀, ht₀, hi₀⟩ := reloc_out_borrow hlook hread hwriteEnv hid₀ hr₀
        obtain ⟨ρ₁, r'₁, hrel₁, ht₁, hi₁⟩ := reloc_out_borrow hlook hread hwriteEnv hid₁ hr₁
        have he := hs.borrowUnique ht₀ ht₁ hi₀ hi₁
        subst ρ₁
        exact (hrel₀.source_inj hrel₁).symm
      · intro π_l vis ℓ α₀ α tf ts hl
        obtain ⟨ρ_l, hrel_l, hl'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
        obtain ⟨ρ_b, β₀, β, tp₀, tp, vc', hb', ht⟩ := hs.mlToMb hl'
        rcases hb' with hb' | ⟨τ_c, hβ, hb'⟩
        · obtain ⟨π_b, vc, hrel_b, hb⟩ := reloc_in_mutBorrow hlook hread hwrite hb'
          exact ⟨π_b, β₀, β, tp₀, tp, vc, Or.inl hb, ht⟩
        · obtain ⟨π_b, vc, hrel_b, hb⟩ := reloc_in_pinnedMutBorrow hlook hread hwrite hb'
          exact ⟨π_b, β₀, β, tp₀, tp, vc, Or.inr ⟨τ_c, hβ, hb⟩, ht⟩
      · intro π_b ℓ β₀ β tp₀ tp vc hb
        obtain ⟨ρ_b, vc', hrel_b, hb'⟩ := reloc_out_mutBorrow hlook hread hwriteEnv hb
        obtain ⟨ρ_l, vis, α₀, α, tf, ts, hl', ht⟩ := hs.mbToMl hb'
        obtain ⟨π_l, hrel_l, hl⟩ := reloc_in_simple hlook hread hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl'
        exact ⟨π_l, vis, α₀, α, tf, ts, hl, ht⟩
      · intro π_l vis ℓ A α tf ts hl
        obtain ⟨ρ_l, hrel_l, hl'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
        obtain ⟨ρ_b, β, tp₀, tp, tc₀, tc, vc, hb', ht⟩ := hs.cmlToCmb hl'
        obtain ⟨π_b, hrel_b, hb⟩ := reloc_in_simple hlook hread hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb'
        exact ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩
      · intro π_b ℓ A β tp₀ tp tc₀ tc vc hb
        obtain ⟨ρ_b, hrel_b, hb'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
        obtain ⟨ρ_l, vis, α, tf, ts, hl', ht⟩ := hs.cmbToCml hb'
        obtain ⟨π_l, hrel_l, hl⟩ := reloc_in_simple hlook hread hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl'
        exact ⟨π_l, vis, α, tf, ts, hl, ht⟩

      · intros; rename_i hl hb
        obtain ⟨ρ_l, c', hrel_l, hl'⟩ := reloc_out_resLoan hlook hread hwriteEnv hl
        obtain ⟨ρ_b, hrel_b, hb'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
        exact hs.rlRbCompat hl' hb'
      · intros; rename_i hl hb
        obtain ⟨ρ_l, hrel_l, hl'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
        obtain ⟨ρ_b, hrel_b, hb'⟩ := reloc_out_simple hlook hread hwriteEnv
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
        exact hs.crlCrbCompat hl' hb'

theorem EnvWrite.weak_store {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v old : Value}
    (hs : LLBC.SimInv D Δ Γ (Env.consAnon v Ω)) (hp : Place Γ Ω p .mut old π)
    (hc : Compat D v old) (hw : EnvWrite Ω π v Ω') :
    LLBC.SimInv D Δ Γ (Ω'.pushAnon old) := by
  constructor
  · obtain ⟨Ωhole, herase⟩ := hp.read_at_output.write_exists (new := .bot none old.toBC)
    have hrHeld : EnvRead (Env.consAnon v Ω) ⟨π.pos + 1, π.projs⟩ old :=
      consAnon_envRead_succ.mpr hp.read_at_output
    have hwHeld : EnvWrite (Env.consAnon v Ω) ⟨π.pos + 1, π.projs⟩ (.bot none old.toBC)
        (Env.consAnon v Ωhole) := by
      simpa only [List.length_singleton, Env.consAnonList, Nat.add_comm] using
        herase.consAnonList (held := [v])
    have hmoved := hwHeld.weak_extract hs.1 hrHeld (.refl rfl) (hs.1.read hrHeld).toBCWF
    have hswapped := hmoved.swap_heads
    have hrestore : EnvWrite (Env.consAnon old Ω') ⟨π.pos + 1, π.projs⟩
        (.bot none old.toBC) (Env.consAnon old Ωhole) := by
      simpa only [List.length_singleton, Env.consAnonList, Nat.add_comm] using
        (hw.replace herase).consAnonList (held := [old])
    exact hswapped.restore_read (consAnon_envRead_succ.mpr hw.readback) hc hrestore
  · exact Env.ClosedCycles.store hs.2 hp hw

end BorrowCheck.LLBCA

end
