import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.Sim.Assign
import Mathlib.Order.WellFoundedSet

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem DirectBorrowDep.source_mem {Ω : Env} {ℓ ℓ' : LoanId}
    (h : DirectBorrowDep Ω ℓ ℓ') : ℓ ∈ Ω.loanSet := by
  cases h with
  | mutLoan _ _ hread _ | mutBorrow _ _ hread _ =>
      subst_vars
      exact hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans])

theorem Read.loanSet_subset {v r : Value} {Q : BC.PathElems}
    (h : Read v Q r) : r.loanSet ⊆ v.loanSet := by
  induction h with
  | base hQ hv =>
      subst_vars
      exact Finset.Subset.rfl
  | derefBox hv hQ _ ih =>
      subst_vars
      simpa [Value.loanSet, Value.loans] using ih
  | derefMutBorrow hv hQ _ ih =>
      subst_vars
      intro ℓ hmem
      simp only [Value.loanSet_mutBorrow, Finset.mem_insert]
      exact Or.inr (ih hmem)
  | virtualMutLoan hv hQ _ ih =>
      subst_vars
      simpa using ih
  | bot hv hQ _ ih =>
      subst_vars
      simpa using ih
  | shrLoan hv hQ _ ih =>
      subst_vars
      intro k hmem
      simp only [Value.loanSet_shrLoan, Finset.mem_insert]
      exact Or.inr (ih hmem)
  | fieldFst hv hQ _ ih =>
      subst_vars
      rw [Value.loanSet_pair]
      exact Finset.Subset.trans ih Finset.subset_union_left
  | fieldSnd hv hQ _ ih =>
      subst_vars
      rw [Value.loanSet_pair]
      exact Finset.Subset.trans ih Finset.subset_union_right

def MutRank (Ω : Env) (ℓ : LoanId) (n : Nat) : Prop :=
  ∃ (π : BC.Path) (α : Lifetime) (τ_p : BC.Value) (v : Value),
    EnvRead Ω π (.mutBorrow ℓ α τ_p v) ∧ n = sizeOf v.toBC.shape

theorem MutRank.unique {Ω : Env} {ℓ : LoanId} {n n' : Nat}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : MutRank Ω ℓ n) (h' : MutRank Ω ℓ n') : n = n' := by
  obtain ⟨π, α, τ_p, v, hread, rfl⟩ := h
  obtain ⟨π', α', τ'_p, v', hread', rfl⟩ := h'
  have hπ := hwf.mbUnique hread hread'
  subst π'
  have hv := EnvRead.det hread hread'
  injection hv with _ _ _ ev
  subst ev
  rfl

theorem EnvRead.mutRank {Ω : Env}
    {π : BC.Path} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α τ_p v)) :
    MutRank Ω ℓ (sizeOf v.toBC.shape) :=
  ⟨π, α, τ_p, v, hread, rfl⟩

theorem Value.AssignmentSafe.mutBorrow_shape_lt {Γ : LftCtx} {Ω : Env}
    {v : Value}
    {P : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (_hsafe : v.AssignmentSafe)
    (hr : Read v P (.mutBorrow ℓ α τ_p v_c))
    (hwt : Value.WellFormed Γ Ω v) (hvml : v.VmlTyped Γ Ω) :
    sizeOf v_c.toBC.shape < sizeOf v.toBC.shape := by
  have hle := hr.toBC_shape_size_le hwt hvml
  simp [Value.toBC, BC.Value.shape] at hle
  omega

theorem DirectBorrowDep.rank_le {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    {ℓ ℓ' : LoanId} (hdep : DirectBorrowDep Ω ℓ ℓ')
    {n n' : Nat} (hrank : MutRank Ω ℓ n)
    (hrank' : MutRank Ω ℓ' n') :
    n' ≤ n := by
  cases hdep with
  | @mutBorrow πd Q l l' αd βd τpd τpd' v v'
      hs ht houter hinner =>
      subst_vars
      obtain ⟨π, α₀, τ₀, vc₀, houter₀, hn⟩ := hrank
      obtain ⟨π', α₁, τ₁, vc₁, hinner₀, hn'⟩ := hrank'
      have hπ₀ := hwf.mbUnique houter houter₀
      subst π
      have houtEq := EnvRead.det houter houter₀
      injection houtEq with _ _ _ ev
      subst ev
      have hinnerEnv := houter.append
        (Read.derefMutBorrow rfl rfl hinner)
      have hinnerPath := hwf.mbUnique hinnerEnv hinner₀
      subst π'
      have hinEq := EnvRead.det hinnerEnv hinner₀
      injection hinEq with _ _ _ ev
      subst ev
      have hwt := Value.WellFormed.of_mutBorrow
        (hwf.wellTyped_of_envRead houter)
      have hvmlv : Value.VmlTyped Γ Ω v := by
        intro P α_s γ w τ_s τ_f hr
        exact hvml (houter.append (Read.derefMutBorrow rfl rfl hr))
      have hle := hinner.toBC_shape_size_le hwt hvmlv
      subst n; subst n'
      simp [Value.toBC, BC.Value.shape] at hle
      omega
  | @mutLoan πd Q l l' αd α'_s α' τpd τ'_s τ'_f v
      hs ht houter hinner =>
      subst_vars
      obtain ⟨π, α₀, τ₀, vc₀, houter₀, hn⟩ := hrank
      obtain ⟨π', β, τ_p', vc', hborrow, hn'⟩ := hrank'
      have hπ₀ := hwf.mbUnique houter houter₀
      subst π
      have houtEq := EnvRead.det houter houter₀
      injection houtEq with _ _ _ ev
      subst ev
      have hloan := houter.append (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, β₀, τ_p₀, vc₁, τ_c, hborrow₀, hto_c, hdisj, hrel⟩ :=
        hwf.mlToMb hloan
      have hπ := hwf.mbUnique hborrow₀ hborrow
      subst π'
      have hbEq := EnvRead.det hborrow₀ hborrow
      injection hbEq with _ _ _ ev
      subst ev
      have hwt := Value.WellFormed.of_mutBorrow
        (hwf.wellTyped_of_envRead houter)
      have hvmlv : Value.VmlTyped Γ Ω v := by
        intro P α_s γ w τ_s τ_f hr
        exact hvml (houter.append (Read.derefMutBorrow rfl rfl hr))
      have hle := hinner.toBC_shape_size_le hwt hvmlv
      have hcurEq : vc₁.toBC = τ_c := ToBC.det (ToBC.total vc₁) hto_c
      have hshape_cp : τ_c.shape = τ_p₀.shape :=
        BC.Compat.toShape hrel.2.2.2.1
      have hshape_ps : τ_p₀.shape = _ :=
        BC.Compat.toShape (BC.Subtype.toCompat hrel.1)
      have hshape_sf : _ = _ :=
        BC.Compat.toShape (BC.Subtype.toCompat hrel.2.1)
      subst n; subst n'
      simp [Value.toBC, BC.Value.shape] at hle
      rw [hcurEq, hshape_cp, hshape_ps, hshape_sf]
      exact hle

theorem DirectBorrowDep.source_rank_exists {Ω : Env} {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutRank Ω ℓ n := by
  cases hdep with
  | mutLoan _ _ houter _ | mutBorrow _ _ houter _ =>
      subst_vars
      exact ⟨_, houter.mutRank⟩

theorem DirectBorrowDep.target_rank_exists {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω) {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutRank Ω ℓ' n := by
  cases hdep with
  | mutBorrow _ _ houter hinner =>
      subst_vars
      have hread := houter.append (Read.derefMutBorrow rfl rfl hinner)
      exact ⟨_, hread.mutRank⟩
  | mutLoan _ _ houter hinner =>
      subst_vars
      have hloan := houter.append (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, β, τ_p, vc, τ_c, hborrow, hto, hdisj, hrel⟩ :=
        hwf.mlToMb hloan
      exact ⟨_, hborrow.mutRank⟩

theorem BorrowDep.source_rank_exists {Γ : LftCtx} {Ω : Env}
    (_hwf : Env.WellFormedAndLive Γ Ω) {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutRank Ω ℓ n := by
  induction hdep with
  | single h => exact h.source_rank_exists
  | tail _ _ ih => exact ih

theorem BorrowDep.target_rank_exists {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω) {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutRank Ω ℓ' n := by
  induction hdep with
  | single h => exact h.target_rank_exists hwf
  | tail _ hlast _ => exact hlast.target_rank_exists hwf

theorem BorrowDep.rank_le {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    {ℓ ℓ' : LoanId} (hdep : BorrowDep Ω ℓ ℓ')
    {n n' : Nat} (hrank : MutRank Ω ℓ n)
    (hrank' : MutRank Ω ℓ' n') :
    n' ≤ n := by
  induction hdep generalizing n n' with
  | single h => exact h.rank_le hwf hvml hrank hrank'
  | tail hprefix hedge ih =>
      obtain ⟨m, hrankm⟩ := hedge.source_rank_exists
      exact Nat.le_trans (hedge.rank_le hwf hvml hrankm hrank')
        (ih hrank hrankm)

theorem Env.BorrowAcyclic.of_ranked_edges {Γ : LftCtx} {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hwf : Env.WellFormedAndLive Γ Ω) (hvml : Env.VmlTyped Γ Ω)
    (hranks : ∀ {ℓ ℓ' : LoanId}, DirectBorrowDep Ω' ℓ ℓ' →
      (∃ n, MutRank Ω ℓ n) ∧ ∃ n', MutRank Ω ℓ' n')
    (hedges : ∀ {ℓ ℓ' : LoanId} (_h : DirectBorrowDep Ω' ℓ ℓ')
      {n n' : Nat}, MutRank Ω ℓ n → MutRank Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n) :
    Ω'.BorrowAcyclic := by
  have hsummary : ∀ {ℓ ℓ' : LoanId} (h : BorrowDep Ω' ℓ ℓ')
      {n n' : Nat}, MutRank Ω ℓ n → MutRank Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n := by
    intro ℓ ℓ' h n n' hrank hrank'
    induction h generalizing n n' with
    | single hedge =>
        exact hedges hedge hrank hrank'
    | tail hprefix hedge ih =>
        obtain ⟨⟨m, hrankm⟩, _⟩ := hranks hedge
        rcases ih hrank hrankm with hsource | hlt
        · rcases hedges hedge hrankm hrank' with hsource' | hlt'
          · exact Or.inl (hsource.trans hsource')
          · have hle := hsource.rank_le hwf hvml hrank hrankm
            exact Or.inr (by omega)
        · rcases hedges hedge hrankm hrank' with hsource' | hlt'
          · have hle := hsource'.rank_le hwf hvml hrankm hrank'
            exact Or.inr (by omega)
          · exact Or.inr (by omega)
  have hstart : ∀ {a b : LoanId}, BorrowDep Ω' a b →
      ∃ n, MutRank Ω a n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).1
    | tail _ _ ih => exact ih
  have hend : ∀ {a b : LoanId}, BorrowDep Ω' a b →
      ∃ n, MutRank Ω b n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).2
    | tail _ hedge _ => exact (hranks hedge).2
  intro ℓ hmem hcycle
  obtain ⟨n, hrank⟩ := hstart hcycle
  obtain ⟨n', hrank'⟩ := hend hcycle
  have hnn : n = n' := hrank.unique hwf hrank'
  subst n'
  rcases hsummary hcycle hrank hrank with hsource | hlt
  · obtain ⟨π, α, τ_p, v, hread, hn⟩ := hrank
    exact hacyc ℓ (hread.loanSet_subset (by
      simp [Value.loanSet, Value.loans])) hsource
  · omega

theorem BorrowDep.source_mem {Ω : Env} {ℓ ℓ' : LoanId}
    (h : BorrowDep Ω ℓ ℓ') : ℓ ∈ Ω.loanSet := by
  induction h with
  | single h => exact h.source_mem
  | tail _ _ ih => exact ih

theorem Env.BorrowAcyclic.exists_root {Ω : Env} {S : Finset LoanId}
    (hacyc : Ω.BorrowAcyclic) (hne : S.Nonempty) :
    ∃ ℓ ∈ S, ∀ k ∈ S, ¬ BorrowDep Ω k ℓ := by
  let r : LoanId → LoanId → Prop := BorrowDep Ω
  letI hirr : Std.Irrefl r :=
    ⟨fun ℓ hcycle => hacyc ℓ hcycle.source_mem hcycle⟩
  letI htrans : IsTrans LoanId r :=
    ⟨fun _ _ _ h₀ h₁ => h₀.trans h₁⟩
  letI : IsStrictOrder LoanId r := IsStrictOrder.mk
  have hwfon : (↑S : Set LoanId).WellFoundedOn r :=
    S.finite_toSet.wellFoundedOn
  have hwf : WellFounded
      (fun a b : LoanId => r a b ∧ a ∈ S ∧ b ∈ S) :=
    Set.wellFoundedOn_iff.mp hwfon
  have hne' : (↑S : Set LoanId).Nonempty := by
    simpa using hne
  let ℓ := hwf.min (↑S : Set LoanId) hne'
  have hℓ : ℓ ∈ S := by
    exact hwf.min_mem (↑S : Set LoanId) hne'
  refine ⟨ℓ, hℓ, ?_⟩
  intro k hk hdep
  exact hwf.not_lt_min (↑S : Set LoanId) hk ⟨hdep, hk, hℓ⟩

theorem Env.BorrowAcyclic.exists_leaf {Ω : Env} {S : Finset LoanId}
    (hacyc : Ω.BorrowAcyclic) (hne : S.Nonempty) :
    ∃ ℓ ∈ S, ∀ k ∈ S, ¬ BorrowDep Ω ℓ k := by
  let r : LoanId → LoanId → Prop := fun a b => BorrowDep Ω b a
  letI hirr : Std.Irrefl r :=
    ⟨fun ℓ hcycle => hacyc ℓ hcycle.source_mem hcycle⟩
  letI htrans : IsTrans LoanId r :=
    ⟨fun _ _ _ h₀ h₁ => h₁.trans h₀⟩
  letI : IsStrictOrder LoanId r := IsStrictOrder.mk
  have hwfon : (↑S : Set LoanId).WellFoundedOn r :=
    S.finite_toSet.wellFoundedOn
  have hwf : WellFounded
      (fun a b : LoanId => r a b ∧ a ∈ S ∧ b ∈ S) :=
    Set.wellFoundedOn_iff.mp hwfon
  have hne' : (↑S : Set LoanId).Nonempty := by
    simpa using hne
  let ℓ := hwf.min (↑S : Set LoanId) hne'
  have hℓ : ℓ ∈ S := hwf.min_mem (↑S : Set LoanId) hne'
  refine ⟨ℓ, hℓ, ?_⟩
  intro k hk hdep
  exact hwf.not_lt_min (↑S : Set LoanId) hk ⟨hdep, hk, hℓ⟩

theorem BorrowDep.map_direct {Ω Ω' : Env}
    (hmap : ∀ {ℓ ℓ' : LoanId}, DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    ∀ {ℓ ℓ' : LoanId}, BorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ' := by
  intro ℓ ℓ' h
  induction h with
  | single h => exact hmap h
  | tail _ hlast ih => exact ih.trans (hmap hlast)

theorem Env.BorrowAcyclic.of_direct_origin {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId}, DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  intro ℓ hmem hcycle
  have hcycle' := hcycle.map_direct hmap
  exact hacyc ℓ hcycle'.source_mem hcycle'

theorem Env.BorrowAcyclic.of_mutBorrow_read_origin {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (horigin : ∀ {π : BC.Path} {ℓ : LoanId} {α : Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω' π (.mutBorrow ℓ α τ_p v) →
      ∃ π₀, EnvRead Ω π₀ (.mutBorrow ℓ α τ_p v)) :
    Ω'.BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hs ht hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutLoan hread₀ hinner
  | mutBorrow hs ht hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutBorrow hread₀ hinner

theorem Env.BorrowAcyclic.of_inserted_node {Ω Ω' : Env} {fresh : LoanId}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId},
      ℓ ≠ fresh → ℓ' ≠ fresh →
      DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ')
    (hself : ¬ DirectBorrowDep Ω' fresh fresh)
    (hcontract : ∀ {ℓ ℓ' : LoanId},
      ℓ ≠ fresh → ℓ' ≠ fresh →
      DirectBorrowDep Ω' ℓ fresh →
      DirectBorrowDep Ω' fresh ℓ' →
      BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  have htransport : ∀ {a b : LoanId} (h : BorrowDep Ω' a b),
      (a ≠ fresh → b ≠ fresh → BorrowDep Ω a b) ∧
      (a = fresh → b ≠ fresh →
        ∀ {z : LoanId}, z ≠ fresh →
        DirectBorrowDep Ω' z fresh → BorrowDep Ω z b) := by
    intro a b h
    induction h using Relation.TransGen.head_induction_on with
    | single hedge =>
        constructor
        · intro ha hb
          exact hmap ha hb hedge
        · intro ha hb z hz hzin
          rw [ha] at hedge
          exact hcontract hz hb hzin hedge
    | @head a c hedge htail ih =>
        constructor
        · intro ha hb
          by_cases hc : c = fresh
          · subst c
            exact ih.2 rfl hb ha hedge
          · exact (hmap ha hc hedge).trans (ih.1 hc hb)
        · intro ha hb z hz hzin
          subst a
          by_cases hc : c = fresh
          · subst c
            exact absurd hedge hself
          · exact (hcontract hz hc hzin hedge).trans (ih.1 hc hb)
  intro ℓ hmem hcycle
  by_cases hℓ : ℓ = fresh
  · subst ℓ
    cases hcycle with
    | single hedge => exact hself hedge
    | tail hprefix hlast =>
        rename_i c
        by_cases hc : c = fresh
        · subst c
          exact hself hlast
        · have hrot : BorrowDep Ω' c c :=
            Relation.TransGen.head hlast hprefix
          have hrot' : BorrowDep Ω c c := (htransport hrot).1 hc hc
          exact hacyc c hrot'.source_mem hrot'
  · have hcycle' : BorrowDep Ω ℓ ℓ := (htransport hcycle).1 hℓ hℓ
    exact hacyc ℓ hcycle'.source_mem hcycle'

theorem DirectBorrowDep.consAnon_tail {Ω : Env} {v : Value}
    {ℓ ℓ' : LoanId} (h : DirectBorrowDep Ω ℓ ℓ') :
    DirectBorrowDep (Env.consAnon v Ω) ℓ ℓ' := by
  cases h with
  | mutLoan hs ht hread hinner =>
      exact .mutLoan hs ht ((consAnon_envRead_succ (v := v)).mpr hread) hinner
  | mutBorrow hs ht hread hinner =>
      exact .mutBorrow hs ht ((consAnon_envRead_succ (v := v)).mpr hread) hinner

theorem Env.BorrowAcyclic.tail_consAnon {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) : Ω.BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α τ_p v_c hread
  exact ⟨⟨π.pos + 1, π.projs⟩,
    (consAnon_envRead_succ (v := v)).mpr hread⟩

theorem Env.BorrowAcyclic.box_of_held {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Env.consAnon (.box v) Ω).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α τ_p v_c hread
  obtain ⟨π₀, hπ, hread₀⟩ :=
    boxShift_read_input hread (by intro w h; simp at h)
  exact ⟨π₀, hread₀⟩

theorem Env.BorrowAcyclic.pair_of_stack {Ω : Env} {v₀ v₁ : Value}
    (hacyc : (Env.consAnon v₁ (Env.consAnon v₀ Ω)).BorrowAcyclic) :
    (Env.consAnon (.pair v₀ v₁) Ω).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α τ_p v_c hread
  obtain ⟨π₀, hcorr, hread₀⟩ :=
    envRead_pair_to_stack' hread (by intro h; simp at h)
  exact ⟨π₀, hread₀⟩

theorem Env.BorrowAcyclic.swap_heads {Ω : Env} {v₀ v₁ : Value}
    (hacyc : (Env.consAnon v₀ (Env.consAnon v₁ Ω)).BorrowAcyclic) :
    (Env.consAnon v₁ (Env.consAnon v₀ Ω)).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α τ_p v_c hread
  obtain ⟨π₀, hcorr, hread₀⟩ :=
    envRead_swap_heads (a := v₁) (b := v₀) hread
  exact ⟨π₀, hread₀⟩

theorem Env.BorrowAcyclic.pushAnon_of_consAnon {Ω : Env} {v : Value}
    {τ : BC.Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Ω.pushAnon τ v).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α τ_p v_c hread
  exact ⟨π, hread.pushAnon_to_consAnon⟩

theorem Relocated.source_append {i : Nat} {Pi S : BC.PathElems}
    {σ π σ' : BC.Path}
    (h₀ : Relocated i Pi σ π)
    (h₁ : Relocated i Pi σ' (π ++ S)) :
    σ' = σ ++ S := by
  obtain ⟨p, P⟩ := σ
  obtain ⟨p', P'⟩ := σ'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  · rcases h₁ with hshift | ⟨hp, Q', hP', hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ S = P' at hprojs
      cases hprojs
      rfl
    · have := congrArg BC.Path.pos hzero
      simp at this
  · rcases h₁ with hshift | ⟨rfl, Q', rfl, hzero⟩
    · have := congrArg BC.Path.pos hshift
      simp at this
    · injection hzero with hpos hprojs
      cases hprojs
      congr 1
      simp [List.append_assoc]

theorem Relocated.nested_cases {i : Nat} {Pi S : BC.PathElems}
    {π ρ ρ' : BC.Path}
    (houter : Relocated i Pi π ρ)
    (hinner : Relocated i Pi (π ++ S) ρ') :
    ρ' = ρ ++ S ∨
      (π.pos = i ∧ ∃ Q,
        π.projs ++ S = Pi ++ Q ∧
        ρ = ⟨π.pos + 1, π.projs⟩ ∧ ρ' = ⟨0, Q⟩) ∨
      (π.pos = i ∧ ∃ Q,
        π.projs = Pi ++ Q ∧ ρ = ⟨0, Q⟩ ∧
        ρ' = ⟨π.pos + 1, π.projs ++ S⟩) := by
  rcases houter with hshift | ⟨hpos, Q, hprojs, hhead⟩
  · rcases hinner with hshift' | ⟨hpos', Q, hprojs', hhead'⟩
    · left
      rw [hshift, hshift']
      rfl
    · exact Or.inr (Or.inl ⟨hpos', Q, hprojs', hshift, hhead'⟩)
  · rcases hinner with hshift | ⟨hpos', Q', hprojs', hhead'⟩
    · exact Or.inr (Or.inr ⟨hpos, Q, hprojs, hhead, hshift⟩)
    · left
      subst ρ
      subst ρ'
      have htail : Q' = Q ++ S := by
        change π.projs ++ S = Pi ++ Q' at hprojs'
        rw [hprojs, List.append_assoc] at hprojs'
        exact List.append_cancel_left hprojs'.symm
      subst Q'
      rfl

theorem restore_outer_shape_ge {Ω : Env} {v w w' v_c v_c' : Value}
    {i : Nat} {Pi P S : BC.PathElems} {τ_h τ_p : BC.Value}
    {ℓ : LoanId} {α : Lifetime}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (houter : EnvRead Ω ⟨i, P⟩ (.mutBorrow ℓ α τ_p v_c))
    (houter' : EnvRead (Env.consAnon v (Ω.update i w')) ⟨i + 1, P⟩
      (.mutBorrow ℓ α τ_p v_c'))
    (hunder : Pi <+: P ++ S) :
    sizeOf v.toBC.shape ≤ sizeOf v_c.toBC.shape := by
  have houterPrefix : P <+: Pi := by
    have hP : P <+: P ++ S := ⟨S, rfl⟩
    rcases List.prefix_or_prefix_of_prefix hP hunder with hPPi | hPiP
    · exact hPPi
    · obtain ⟨Q, hP⟩ := hPiP
      rw [← hP] at houter'
      have hbot := Eread_underPi_bot hlook hwrite houter'
      simp at hbot
  obtain ⟨T, hPi⟩ := houterPrefix
  have hT : T ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hPi
    rw [hPi] at houter'
    have hbot := Eread_underPi_bot (Q := []) hlook hwrite (by
      simpa using houter')
    simp at hbot
  cases houter with
  | base hlook' hread_outer =>
      rw [hlook] at hlook'
      injection hlook' with hw
      subst hw
      rw [← hPi] at hread_v
      obtain ⟨mid, hprefix, htail⟩ := hread_v.split
      have hmid := Read.det hprefix.toRead hread_outer
      subst mid
      cases htail with
      | derefMutBorrow he hpath hcur =>
          injection he with _ _ _ ev
          subst ev
          exact hcur.toBC_shape_size_le_noBot (by
            intro hm
            apply hnoBot
            rw [← hPi]
            exact List.mem_append_right _ (by
              rw [hpath]
              exact List.mem_cons_of_mem _ hm))
      | base hpath _ => exact absurd hpath hT
      | _ => simp_all

theorem RelocMB.source_append {i : Nat} {Pi S : BC.PathElems}
    {σ π σ' : BC.Path}
    (h₀ : RelocMB i Pi σ π)
    (h₁ : RelocMB i Pi σ' (π ++ S)) :
    σ' = σ ++ S := by
  obtain ⟨p, P⟩ := σ
  obtain ⟨p', P'⟩ := σ'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  · rcases h₁ with hshift | ⟨hp, Q', hP', hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ S = P' at hprojs
      cases hprojs
      rfl
    · have := congrArg BC.Path.pos hzero
      simp at this
  · rcases h₁ with hshift | ⟨rfl, Q', rfl, hzero⟩
    · have := congrArg BC.Path.pos hshift
      simp at this
    · injection hzero with hpos hprojs
      change (.deref :: Q) ++ S = .deref :: Q' at hprojs
      simp only [List.cons_append, List.cons.injEq] at hprojs
      have hrest : Q ++ S = Q' := hprojs.2
      subst Q'
      congr 1
      simp [List.append_assoc]

theorem Env.BorrowAcyclic.move_relocate {Ω : Env}
    {v w w' : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_v τ_h : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hto : ToBC v τ_v)
    (hshape_v : τ_h.shape = τ_v.shape)
    (hwrite : Write w Pi (.bot none τ_h) w') :
    (Env.consAnon v (Ω.update i w')).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | @mutLoan π Q k k' α α'_s α' τ_p τ'_s τ'_f vc hs ht hread hinner =>
      subst_vars
      obtain ⟨σ, vc₀, hrel, hread₀, hshape⟩ :=
        reloc_in_mutBorrow hlook hread_v hto hshape_v hwrite hread
      have hcomp : EnvRead (Env.consAnon v (Ω.update i w'))
          (π ++ (.deref :: Q)) (.mutLoan k' α'_s α' τ'_s τ'_f) :=
        hread.append (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨σc, hrelc, hcomp₀⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hcomp
      have hσc := hrel.source_append hrelc
      subst σc
      obtain ⟨mid, hprefix, hrest⟩ := hcomp₀.split
      have hmid := EnvRead.det hprefix hread₀
      subst mid
      cases hrest with
      | derefMutBorrow hv hP hr =>
          injection hv with _ _ _ ev
          subst ev
          exact BorrowDep.mutLoan hread₀ hr
      | _ => simp_all
  | @mutBorrow π Q k k' α β τ_p τ'_p vc vc' hs ht hread hinner =>
      subst_vars
      obtain ⟨σ, vc₀, hrel, hread₀, hshape⟩ :=
        reloc_in_mutBorrow hlook hread_v hto hshape_v hwrite hread
      have hcomp : EnvRead (Env.consAnon v (Ω.update i w'))
          (π ++ (.deref :: Q)) (.mutBorrow k' β τ'_p vc') :=
        hread.append (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨σc, vc₁, hrelc, hcomp₀, hshape₁⟩ :=
        reloc_in_mutBorrow hlook hread_v hto hshape_v hwrite hcomp
      have hσc := hrel.source_append hrelc
      subst σc
      obtain ⟨mid, hprefix, hrest⟩ := hcomp₀.split
      have hmid := EnvRead.det hprefix hread₀
      subst mid
      cases hrest with
      | derefMutBorrow hv hP hr =>
          injection hv with _ _ _ ev
          subst ev
          exact BorrowDep.mutBorrow hread₀ hr
      | _ => simp_all

theorem Env.BorrowAcyclic.move_restore {Γ : LftCtx} {Ω Ω' : Env}
    {v w : Value} {i : Nat} {Pi : BC.PathElems} {τ_v τ_h : BC.Value}
    (hacyc : (Env.consAnon v Ω').BorrowAcyclic)
    (hwf : Env.WellFormedAndLive Γ (Env.consAnon v Ω'))
    (hvml : Env.VmlTyped Γ (Env.consAnon v Ω'))
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hto : ToBC v τ_v)
    (hsafe : v.AssignmentSafe)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Ω.BorrowAcyclic := by
  obtain ⟨w', hwrite, rfl⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧ Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook' hwrite hΩ' =>
        obtain rfl : w = _ := Option.some.inj (hlook.symm.trans hlook')
        exact ⟨_, hwrite, hΩ'⟩
  let Ωm := Env.consAnon v (Ω.update i w')
  have hwr' : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) (Ω.update i w') :=
    EnvWrite.base hlook hwrite rfl
  have hwt_v : Value.WellFormed Γ (Env.consAnon v (Ω.update i w')) v :=
    hwf.bindingsWf _ List.mem_cons_self
  have hvml_v : v.VmlTyped Γ (Env.consAnon v (Ω.update i w')) :=
    Env.VmlTyped.value_of_envRead hvml
      (EnvRead.base (π := ⟨0, []⟩) (consAnon_lookup_zero _ _)
        (Read.base rfl rfl))
  apply hacyc.of_ranked_edges hwf hvml
  · intro ℓ ℓ' hdep
    cases hdep with
    | @mutBorrow π Q k k' α β τ_p τ'_p v_c v'_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, τ_m, hrel, houter_m, hto_m, hshape_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            houter (ToBC.total v_c)
        have hcomp : EnvRead Ω (π ++ (.deref :: Q))
            (.mutBorrow k' β τ'_p v'_c) :=
          houter.append (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, τ'_m, hrel', hinner_m, hto'_m, hshape'_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            hcomp (ToBC.total v'_c)
        exact ⟨⟨_, houter_m.mutRank⟩, ⟨_, hinner_m.mutRank⟩⟩
    | @mutLoan π Q k k' α α'_s α' τ_p τ'_s τ'_f v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, τ_m, hrel, houter_m, hto_m, hshape_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            houter (ToBC.total v_c)
        have hcomp : EnvRead Ω (π ++ (.deref :: Q))
            (.mutLoan k' α'_s α' τ'_s τ'_f) :=
          houter.append (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩ hcomp
        obtain ⟨π_b, β, τ'_p, v'_c, τ'_c, hborrow_m, hto'_c,
            hdisj, hrelated⟩ := hwf.mlToMb hloan_m
        exact ⟨⟨_, houter_m.mutRank⟩, ⟨_, hborrow_m.mutRank⟩⟩
  · intro ℓ ℓ' hdep n n' hrank hrank'
    cases hdep with
    | @mutBorrow π Q k k' α β τ_p τ'_p v_c v'_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, τ_m, hrel, houter_m, hto_m, hshape_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            houter (ToBC.total v_c)
        have hn : n = sizeOf v_m.toBC.shape :=
          hrank.unique hwf houter_m.mutRank
        have hcomp : EnvRead Ω (π ++ (.deref :: Q))
            (.mutBorrow k' β τ'_p v'_c) :=
          houter.append (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, τ'_m, hrel', hinner_m, hto'_m, hshape'_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            hcomp (ToBC.total v'_c)
        have hn' : n' = sizeOf v'_m.toBC.shape :=
          hrank'.unique hwf hinner_m.mutRank
        rcases hrel.nested_cases hrel' with hold | hnew | hbad
        · left
          rw [hold] at hinner_m
          obtain ⟨mid, hprefix, hrest⟩ := hinner_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he hpath hinside =>
              injection he with _ _ _ ev
              subst ev
              exact BorrowDep.mutBorrow houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hinner_m
          have hread_inner : Read v R (.mutBorrow k' β τ'_p v'_m) := by
            rw [consAnon_envRead_zero] at hinner_m
            exact hinner_m
          have hlt := hsafe.mutBorrow_shape_lt hread_inner hwt_v hvml_v
          have hle := restore_outer_shape_ge hlook hread_v hwrite hnoBot
            houter houter_m ⟨R, hunder.symm⟩
          have houterShape : v_m.toBC.shape = v_c.toBC.shape := by
            rw [ToBC.det (ToBC.total v_m) hto_m]
            exact hshape_m
          rw [hn, hn', houterShape]
          omega
        · rcases hbad with ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hinner_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hinner_m)
          simp at hbot
    | @mutLoan π Q k k' α α'_s α' τ_p τ'_s τ'_f v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, τ_m, hrel, houter_m, hto_m, hshape_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hto hshape hwr'
            houter (ToBC.total v_c)
        have hn : n = sizeOf v_m.toBC.shape :=
          hrank.unique hwf houter_m.mutRank
        have hcomp : EnvRead Ω (π ++ (.deref :: Q))
            (.mutLoan k' α'_s α' τ'_s τ'_f) :=
          houter.append (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩ hcomp
        obtain ⟨π_b, β, τ'_p, v'_c, τ'_c, hborrow_m, hto'_c,
            hdisj, hrelated⟩ := hwf.mlToMb hloan_m
        have hn' : n' = sizeOf v'_c.toBC.shape :=
          hrank'.unique hwf hborrow_m.mutRank
        rcases hrel.nested_cases hrel' with hold | hnew | hbad
        · left
          rw [hold] at hloan_m
          obtain ⟨mid, hprefix, hrest⟩ := hloan_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he hpath hinside =>
              injection he with _ _ _ ev
              subst ev
              exact BorrowDep.mutLoan houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hloan_m
          have hread_inner : Read v R
              (.mutLoan k' α'_s α' τ'_s τ'_f) := by
            rw [consAnon_envRead_zero] at hloan_m
            exact hloan_m
          have hlt := hsafe.mutLoan_shape_lt hread_inner hwt_v hvml_v
          have hle := restore_outer_shape_ge hlook hread_v hwrite hnoBot
            houter houter_m ⟨R, hunder.symm⟩
          have hcurEq : v'_c.toBC = τ'_c :=
            ToBC.det (ToBC.total v'_c) hto'_c
          have hshape_cp : τ'_c.shape = τ'_p.shape :=
            BC.Compat.toShape hrelated.2.2.2.1
          have hshape_ps : τ'_p.shape = τ'_s.shape :=
            BC.Compat.toShape (BC.Subtype.toCompat hrelated.1)
          have hshape_sf : τ'_s.shape = τ'_f.shape :=
            BC.Compat.toShape (BC.Subtype.toCompat hrelated.2.1)
          have houterShape : v_m.toBC.shape = v_c.toBC.shape := by
            rw [ToBC.det (ToBC.total v_m) hto_m]
            exact hshape_m
          rw [hn, hn', houterShape, hcurEq, hshape_cp, hshape_ps,
            hshape_sf]
          omega
        · rcases hbad with ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hloan_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hloan_m)
          simp at hbot

theorem Env.BorrowAcyclic.update_subtype {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v₀ out : Value}
    (hacyc : Ω.BorrowAcyclic)
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    (Ω.update i out).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | @mutLoan π Q k k' α α'_s α' τ_p τ'_s τ'_f vc hs ht hread hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases hread with
      | base hlook' houter =>
          by_cases hp : pos = i
          · subst pos
            rw [Env.lookup_update_self hlook] at hlook'
            injection hlook' with hout
            subst hout
            obtain ⟨Q₀, β, τ'_p, vc₀, houter₀, hle, hp, hcur⟩ :=
              hsub.mutBorrowOrigin houter
            obtain ⟨Q₁, γ, σ_s, σ_f, hinner₀, hγ, heq, hfuture⟩ :=
              hcur.mutLoanOrigin hinner
            exact BorrowDep.mutLoan
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook houter₀) hinner₀
          · rw [Env.lookup_update_ne (fun h => hp h.symm)] at hlook'
            exact BorrowDep.mutLoan (EnvRead.base hlook' houter) hinner
  | @mutBorrow π Q k k' α β τ_p τ'_p vc vc' hs ht hread hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases hread with
      | base hlook' houter =>
          by_cases hp : pos = i
          · subst pos
            rw [Env.lookup_update_self hlook] at hlook'
            injection hlook' with hout
            subst hout
            obtain ⟨Q₀, γ, σ_p, vc₀, houter₀, hle, hp, hcur⟩ :=
              hsub.mutBorrowOrigin houter
            obtain ⟨Q₁, δ, σ'_p, vc₁, hinner₀, hle₁, hp₁, hcur₁⟩ :=
              hcur.mutBorrowOrigin hinner
            exact BorrowDep.mutBorrow
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook houter₀) hinner₀
          · rw [Env.lookup_update_ne (fun h => hp h.symm)] at hlook'
            exact BorrowDep.mutBorrow (EnvRead.base hlook' houter) hinner

theorem Env.BorrowAcyclic.sharedLoan_write {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : BC.Path} {v_a v_l : Value}
    {ℓ : LoanId} {α : Lifetime}
    (hacyc : Ω.BorrowAcyclic)
    (hpl : Place Γ Ω p .noShrDeref v_a π)
    (hsub : Subtype Γ Ω Ω.loanSet v_a v_l)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : BC.PathElem.bot ∉ π.projs)
    (hwr : EnvWrite Ω π (.shrLoan ℓ α v_l) Ω') :
    Ω'.BorrowAcyclic := by
  cases hpl with
  | @base i v₀ hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread_a⟩ := placeEval_noVirtualRead hpe rfl
      simp only [List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ
          have hroot_sub : Subtype Γ Ω Ω.loanSet v₀ out :=
            hread_a.write_subtype hwrite hsub
              (EnvRead.base (π := ⟨i, []⟩) hlook
                (Read.base rfl rfl)).loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot
          exact hacyc.update_subtype hlook hroot_sub

def Value.NoMutBorrow (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ α τ_p v_c) → False

theorem Value.NoMutBorrow.lit {lv : Literal} :
    (Value.lit lv).NoMutBorrow := by
  intro Q ℓ α τ_p v_c hread
  cases hread <;> simp_all

theorem Value.NoMutBorrow.shrBorrow {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value} :
    (Value.shrBorrow ℓ P α τ).NoMutBorrow := by
  intro Q k β τ_p v_c hread
  cases hread <;> simp_all

theorem Value.NoMutBorrow.pair {v₀ v₁ : Value}
    (h₀ : v₀.NoMutBorrow) (h₁ : v₁.NoMutBorrow) :
    (Value.pair v₀ v₁).NoMutBorrow := by
  intro Q ℓ α τ_p v_c hread
  cases hread with
  | fieldFst hv _ hr =>
      injection hv with e₀ e₁
      subst e₀; subst e₁
      exact h₀ hr
  | fieldSnd hv _ hr =>
      injection hv with e₀ e₁
      subst e₀; subst e₁
      exact h₁ hr
  | _ => simp_all

theorem Value.CopyShape.noMutBorrow {v : Value} (h : v.CopyShape) :
    v.NoMutBorrow := by
  induction h with
  | lit => exact Value.NoMutBorrow.lit
  | shrBorrow => exact Value.NoMutBorrow.shrBorrow
  | pair _ _ ih₀ ih₁ => exact Value.NoMutBorrow.pair ih₀ ih₁

theorem Copy.noMutBorrow {Γ : LftCtx} {Ω : Env} {v v' : Value}
    (h : Copy Γ Ω v v') : v'.NoMutBorrow := by
  induction h with
  | lit hv hv' =>
      subst_vars
      exact Value.NoMutBorrow.lit
  | shrBorrow hv hv' _ _ _ _ =>
      subst_vars
      exact Value.NoMutBorrow.shrBorrow
  | pair hv hv' _ _ ih₀ ih₁ =>
      subst_vars
      exact Value.NoMutBorrow.pair ih₀ ih₁
  | shrLoan hv _ ih =>
      subst_vars
      exact ih
  | virtualMutLoanSkip hv _ ih =>
      subst_vars
      exact ih
  | botSkip hv _ ih =>
      subst_vars
      exact ih

theorem Subtype.noMutBorrow {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Ω Λ v v') (hnv : v.NoMutBorrow) :
    v'.NoMutBorrow := by
  intro Q ℓ α τ_p v_c hread
  obtain ⟨Q₀, β, τ'_p, v'_c, hread₀, hle, hp, hcur⟩ :=
    h.mutBorrowOrigin hread
  exact hnv hread₀
theorem Env.BorrowAcyclic.mutBorrow_relocate {Ω Ω' : Env}
    {v_c w : Value} {i : Nat} {Pi : BC.PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p τ_c : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hfresh : ℓ ∉ Ω.loanSet)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v_c)
    (hto : ToBC v_c τ_c)
    (hshape : (BC.Value.mutLoan α τ_p).shape = τ_c.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω') :
    (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω').BorrowAcyclic := by
  apply hacyc.of_inserted_node (fresh := ℓ)
  · intro k k' hk hk' hdep
    cases hdep with
    | @mutLoan π Q k₀ k₁ δ δ'_s δ' σ_p σ'_s σ'_f vc hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ | ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · exact absurd hk₀ hk
        · have hcomp : EnvRead
              (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω')
              (π ++ (.deref :: Q))
              (.mutLoan k₁ δ'_s δ' σ'_s σ'_f) :=
            houter.append (Read.derefMutBorrow rfl rfl hinner)
          rcases relocMB_in_mutLoan hlook hread_v hwr hcomp with
            ⟨hnewPath, hk₁, _, _, _, _⟩ | ⟨σc, hrelc, hcomp₀⟩
          · exact absurd hk₁ hk'
          · have hσc := hrel.source_append hrelc
            subst σc
            obtain ⟨mid, hprefix, hrest⟩ := hcomp₀.split
            have hmid := EnvRead.det hprefix houter₀
            subst mid
            cases hrest with
            | derefMutBorrow hv hP hr =>
                injection hv with _ _ _ ev
                subst ev
                exact BorrowDep.mutLoan houter₀ hr
            | _ => simp_all
    | @mutBorrow π Q k₀ k₁ δ δ' σ_p σ'_p vc vc' hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ | ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · exact absurd hk₀ hk
        · have hcomp : EnvRead
              (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω')
              (π ++ (.deref :: Q))
              (.mutBorrow k₁ δ' σ'_p vc') :=
            houter.append (Read.derefMutBorrow rfl rfl hinner)
          rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr hcomp with
            ⟨hnewPath, hk₁, _, _, _⟩ |
              ⟨σc, vc₁, hrelc, hcomp₀, hshape₁⟩
          · exact absurd hk₁ hk'
          · have hσc := hrel.source_append hrelc
            subst σc
            obtain ⟨mid, hprefix, hrest⟩ := hcomp₀.split
            have hmid := EnvRead.det hprefix houter₀
            subst mid
            cases hrest with
            | derefMutBorrow hv hP hr =>
                injection hv with _ _ _ ev
                subst ev
                exact BorrowDep.mutBorrow houter₀ hr
            | _ => simp_all
  · intro hself
    cases hself with
    | @mutLoan π Q k₀ k₁ δ δ'_s δ' σ_p σ'_s σ'_f vc hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ | ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · subst vc
          have hmem : k₁ ∈ v_c.loanSet :=
            hinner.loanSet_subset (by
              simp [Value.loanSet, Value.loans])
          exact hfresh ((EnvRead.base (π := ⟨i, Pi⟩)
            hlook hread_v.toRead).loanSet_subset hmem)
        · exact hfresh (houter₀.loanSet_subset (by
            simp [Value.loanSet, Value.loans]))
    | @mutBorrow π Q k₀ k₁ δ δ' σ_p σ'_p vc vc' hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ | ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · subst vc
          have hmem : k₁ ∈ v_c.loanSet :=
            hinner.loanSet_subset (by
              rw [Value.loanSet_mutBorrow]
              exact Finset.mem_insert.mpr (Or.inl rfl))
          exact hfresh ((EnvRead.base (π := ⟨i, Pi⟩)
            hlook hread_v.toRead).loanSet_subset hmem)
        · exact hfresh (houter₀.loanSet_subset (by
            simp [Value.loanSet, Value.loans]))
  · intro k k' hk hk' hin hout
    have houtComp :
        (∃ Q α_s' α' τ_s' τ_f',
          Read v_c Q (.mutLoan k' α_s' α' τ_s' τ_f')) ∨
        (∃ Q β' τ_p' vc',
          Read v_c Q (.mutBorrow k' β' τ_p' vc')) := by
      cases hout with
      | @mutLoan π Q k₀ k₁ δ δ'_s δ' σ_p σ'_s σ'_f vc hs ht houter hinner =>
          subst_vars
          rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
            ⟨hπ, hk₀, hβ, hp, hvc⟩ |
              ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
          · subst vc
            exact Or.inl ⟨Q, δ'_s, δ', σ'_s, σ'_f, hinner⟩
          · exact absurd (houter₀.loanSet_subset (by
              simp [Value.loanSet, Value.loans])) hfresh
      | @mutBorrow π Q k₀ k₁ δ δ' σ_p σ'_p vc vc' hs ht houter hinner =>
          subst_vars
          rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
            ⟨hπ, hk₀, hβ, hp, hvc⟩ |
              ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
          · subst vc
            exact Or.inr ⟨Q, δ', σ'_p, vc', hinner⟩
          · exact absurd (houter₀.loanSet_subset (by
              simp [Value.loanSet, Value.loans])) hfresh
    cases hin with
    | @mutLoan π Q k₀ k₁ δ δ'_s δ' σ_p σ'_s σ'_f vc hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ |
            ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · exact absurd hk₀ hk
        · have hcomp : EnvRead
              (Env.consAnon (.mutBorrow k₁ β τ_p v_c) Ω')
              (π ++ (.deref :: Q))
              (.mutLoan k₁ δ'_s δ' σ'_s σ'_f) :=
            houter.append (Read.derefMutBorrow rfl rfl hinner)
          rcases relocMB_in_mutLoan hlook hread_v hwr hcomp with
            ⟨hnewPath, hk₁, hαs, hα, hτs, hτf⟩ |
              ⟨σc, hrelc, hcomp₀⟩
          · have hdestRel : RelocMB i Pi ⟨i, Pi⟩
                (π ++ (.deref :: Q)) := by
              rw [hnewPath]
              exact Or.inl rfl
            have hdestEq := hrel.source_append hdestRel
            have hdest : EnvRead Ω ⟨i, Pi⟩ v_c :=
              EnvRead.base hlook hread_v.toRead
            rw [hdestEq] at hdest
            obtain ⟨mid, hprefix, hrest⟩ := hdest.split
            have hmid := EnvRead.det hprefix houter₀
            subst mid
            cases hrest with
            | derefMutBorrow hv hP hinside =>
                injection hv with _ _ _ ev
                subst ev
                rcases houtComp with
                  ⟨R, γ_s, γ, ρ_s, ρ_f, houtInner⟩ |
                  ⟨R, γ, ρ_p, vc', houtInner⟩
                · exact BorrowDep.mutLoan houter₀
                    (hinside.append houtInner)
                · exact BorrowDep.mutBorrow houter₀
                    (hinside.append houtInner)
            | _ => simp_all
          · exact absurd (hcomp₀.loanSet_subset (by
              simp [Value.loanSet, Value.loans])) hfresh
    | @mutBorrow π Q k₀ k₁ δ δ' σ_p σ'_p vc vc' hs ht houter hinner =>
        subst_vars
        rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr houter with
          ⟨hπ, hk₀, hβ, hp, hvc⟩ |
            ⟨σ, vc₀, hrel, houter₀, hshape₀⟩
        · exact absurd hk₀ hk
        · have hcomp : EnvRead
              (Env.consAnon (.mutBorrow k₁ β τ_p v_c) Ω')
              (π ++ (.deref :: Q))
              (.mutBorrow k₁ δ' σ'_p vc') :=
            houter.append (Read.derefMutBorrow rfl rfl hinner)
          rcases relocMB_in_mutBorrow hlook hread_v hto hshape hwr hcomp with
            ⟨hnewPath, hk₁, hβ₁, hp₁, hvc₁⟩ |
              ⟨σc, vc₁, hrelc, hcomp₀, hshape₁⟩
          · have hprojs := congrArg BC.Path.projs hnewPath
            simp at hprojs
          · exact absurd (hcomp₀.loanSet_subset (by
              simp [Value.loanSet, Value.loans])) hfresh

theorem Env.BorrowAcyclic.consAnon_noMutBorrow {Ω : Env} {v : Value}
    (hacyc : Ω.BorrowAcyclic) (hnv : v.NoMutBorrow) :
    (Env.consAnon v Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | @mutLoan π Q k k' α α'_s α' τ_p τ'_s τ'_f w hs ht hread hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          exact (hnv hread).elim
      | succ i =>
          rw [consAnon_envRead_succ] at hread
          exact BorrowDep.mutLoan hread hinner
  | @mutBorrow π Q k k' α β τ_p τ'_p w w' hs ht hread hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at hread
          exact (hnv hread).elim
      | succ i =>
          rw [consAnon_envRead_succ] at hread
          exact BorrowDep.mutBorrow hread hinner

theorem opLit_sim_full {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant Γ [] Ω) :
    OpSim Γ Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ := opLit_sim hinv.1
  cases heval with
  | lit hop hv hΩ =>
      refine ⟨Ω', v, EvalOp.lit hop hv hΩ, ⟨hcore, ?_⟩,
        htoEnv, hto⟩
      simpa [Env.consAnonList, hΩ, hv] using
        hinv.2.consAnon_noMutBorrow Value.NoMutBorrow.lit
  | _ => simp_all

theorem opCopy_sim_full {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    OpSim Γ Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opCopy_sim hinv.1 hacc hcp
  cases heval with
  | copy hop hpl hcopy hsub hΩ =>
      refine ⟨Ω', v, EvalOp.copy hop hpl hcopy hsub hΩ,
        ⟨hcore, ?_⟩, htoEnv, hto⟩
      simpa [Env.consAnonList, hΩ] using
        hinv.2.consAnon_noMutBorrow (hsub.noMutBorrow hcopy.noMutBorrow)
  | _ => simp_all

theorem opMove_sim_full {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSim Γ Ω (.move p) τ Ω_r' := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opMove_sim hinv.1 hacc hmv hwr
  cases heval with
  | move hop hpl hmove hto' hcompat hwrite =>
      refine ⟨Ω', v, EvalOp.move hop hpl hmove hto' hcompat hwrite,
        ⟨hcore, ?_⟩, htoEnv, hto⟩
      cases hpl with
      | base hfind hlook hpe =>
          obtain ⟨Pi, hpath, hread_v⟩ := place_mut_read hpe rfl
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          cases hwrite with
          | base hlook_w hwrite_v hΩ =>
              have hroot := Option.some.inj (hlook.symm.trans hlook_w)
              subst hroot
              change (Env.consAnon v Ω').BorrowAcyclic
              rw [hΩ]
              simpa [Env.consAnonList] using
                hinv.2.move_relocate hlook hread_v hto'
                  hcompat.toShape.symm hwrite_v
  | _ => simp_all

theorem opLit_sim_held_full {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant Γ held Ω) :
    ∃ Ω' v,
      EvalOp Γ (Env.consAnonList held Ω) (.lit lv) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant Γ (v :: held) Ω' ∧
      Ω'.toBC = Ω.toBC ∧ ToBC v lv.toType := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opLit_sim_held hinv.1
  cases heval with
  | lit hop hv hΩ =>
      refine ⟨Ω', v, EvalOp.lit hop hv hΩ, ⟨hcore, ?_⟩, htoEnv, hto⟩
      simpa [Env.consAnonList, hΩ, hv] using
        hinv.2.consAnon_noMutBorrow Value.NoMutBorrow.lit
  | _ => simp_all

theorem opCopy_sim_held_full {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.SimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    ∃ Ω' v,
      EvalOp Γ (Env.consAnonList held Ω) (.copy p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant Γ (v :: held) Ω' ∧
      Ω'.toBC = Ω.toBC ∧ ToBC v τ' := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opCopy_sim_held hinv.1 hacc hcp
  cases heval with
  | copy hop hpl hcopy hsub hΩ =>
      refine ⟨Ω', v, EvalOp.copy hop hpl hcopy hsub hΩ,
        ⟨hcore, ?_⟩, htoEnv, hto⟩
      simpa [Env.consAnonList, hΩ] using
        hinv.2.consAnon_noMutBorrow (hsub.noMutBorrow hcopy.noMutBorrow)
  | _ => simp_all

theorem opMove_sim_held_full {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value} {π : BC.Path}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    ∃ Ω' v,
      EvalOp Γ (Env.consAnonList held Ω) (.move p) v
        (Env.consAnonList held Ω') ∧
      Env.SimInvariant Γ (v :: held) Ω' ∧
      Ω'.toBC = Ω_r' ∧ ToBC v τ := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opMove_sim_held hinv.1 hacc hmv hwr
  cases heval with
  | move hop hpl hmove hto' hcompat hwrite =>
      refine ⟨Ω', v, EvalOp.move hop hpl hmove hto' hcompat hwrite,
        ⟨hcore, ?_⟩, htoEnv, hto⟩
      cases hpl with
      | base hfind hlook hpe =>
          obtain ⟨Pi, hpath, hread_v⟩ := place_mut_read hpe rfl
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          cases hwrite with
          | base hlook_w hwrite_v hΩ =>
              have hroot := Option.some.inj (hlook.symm.trans hlook_w)
              subst hroot
              change (Env.consAnon v (Env.consAnonList held Ω')).BorrowAcyclic
              rw [hΩ]
              simpa [Env.consAnonList] using
                hinv.2.move_relocate hlook hread_v hto'
                  hcompat.toShape.symm hwrite_v
  | _ => simp_all

theorem operand_sim_held {Γ : LftCtx} {Ω_r : BC.Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant Γ held Ω → Ω.toBC = Ω_r →
      OpSimHeld Γ held Ω op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmv hwr =>
      intro held Ω hinv hΩ
      subst hop
      rw [← hΩ] at hacc hwr
      exact opMove_sim_held_full hinv hacc hmv hwr
  | copy hop hacc hcp hΩ' =>
      intro held Ω hinv hΩ
      subst hop; subst hΩ'
      rw [← hΩ] at hacc
      simpa [OpSimHeld, hΩ] using opCopy_sim_held_full hinv hacc hcp
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ
      subst hop; subst hτ; subst hΩ'
      simpa [OpSimHeld, hΩ] using opLit_sim_held_full hinv
  | pair hop hτ he₀ he₁ ih₀ ih₁ =>
      intro held Ω hinv hΩ
      subst hop
      obtain ⟨Ω₀, v₀, he₀l, hinv₀, hΩ₀, hto₀⟩ := ih₀ hinv hΩ
      obtain ⟨Ω₁, v₁, he₁l, hinv₁, hΩ₁, hto₁⟩ := ih₁ hinv₀ hΩ₀
      obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
      obtain ⟨hwf₁, hlink₁, hvml₁, hpartial₁, hanon₁⟩ := hcore₁
      refine ⟨Ω₁, .pair v₀ v₁, ?_, ?_, hΩ₁, ?_⟩
      · exact EvalOp.pair rfl rfl he₀l
          (by simpa [Env.consAnonList] using he₁l)
      · refine ⟨⟨?_, ?_, ?_, ?_, hanon₁⟩, ?_⟩
        · simpa [Env.consAnonList] using wf_pair_of_stack hwf₁
        · change Env.VmlLinked Γ
            (Env.consAnon (.pair v₀ v₁) (Env.consAnonList held Ω₁))
          change Env.VmlLinked Γ
            (Env.consAnon v₁
              (Env.consAnon v₀ (Env.consAnonList held Ω₁))) at hlink₁
          exact Env.VmlLinked.pair_of_stack hlink₁
        · change Env.VmlTyped Γ
            (Env.consAnon (.pair v₀ v₁) (Env.consAnonList held Ω₁))
          change Env.VmlTyped Γ
            (Env.consAnon v₁
              (Env.consAnon v₀ (Env.consAnonList held Ω₁))) at hvml₁
          exact Env.VmlTyped.pair_of_stack (Γ := Γ) hvml₁
        · change Env.VirtualBottomPartiallyForgettable Γ
            (Env.consAnon v₁
              (Env.consAnon v₀ (Env.consAnonList held Ω₁))) at hpartial₁
          exact hpartial₁.pair_of_stack
        · change (Env.consAnon (.pair v₀ v₁)
            (Env.consAnonList held Ω₁)).BorrowAcyclic
          change (Env.consAnon v₁
            (Env.consAnon v₀
              (Env.consAnonList held Ω₁))).BorrowAcyclic at hacyc₁
          exact hacyc₁.pair_of_stack
      · subst hτ
        exact ToBC.pair rfl rfl hto₀ hto₁

theorem operand_sim {Γ : LftCtx} {Ω : Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant Γ [] Ω) :
    OpSim Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    operand_sim_held hbc hinv rfl

theorem rvOp_sim_full {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : OpSim Γ Ω o τ Ω_r') :
    RvSim Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, heval, hinv, htoEnv, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl heval, hinv, htoEnv, hto⟩

theorem rvBoolNeg_sim_full {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (ho : BC.EvalOp Γ Ω.toBC o (.lit .bool) Ω_r') :
    RvSim Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ := operand_sim ho hinv
  obtain ⟨lv, hv, hty⟩ := toBC_lit_inv hto
  subst hv
  obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
    cases lv with
    | bool b => exact ⟨b, rfl⟩
    | u32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
  obtain ⟨hcore, hacyc⟩ := hinv'
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  have hwfΩ : Env.WellFormedAndLive Γ Ω' :=
    wf_tail_loanFree hwf (by simp [Value.loans])
  have hlinkΩ : Env.VmlLinked Γ Ω' := by
    change Env.VmlLinked Γ (Env.consAnon (.lit (.bool b)) Ω') at hlink
    exact hlink.tail_consAnon
  have hvmlΩ : Env.VmlTyped Γ Ω' := by
    change Env.VmlTyped Γ (Env.consAnon (.lit (.bool b)) Ω') at hvml
    exact hvml.tail_consAnon (by simp [Value.loans])
  have hacycΩ : Ω'.BorrowAcyclic := by
    change (Env.consAnon (.lit (.bool b)) Ω').BorrowAcyclic at hacyc
    exact hacyc.tail_consAnon
  have hpartialΩ : Env.VirtualBottomPartiallyForgettable Γ Ω' := by
    change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit (.bool b)) Ω') at hpartial
    exact hpartial.tail_consAnon_loanFree (by simp [Value.loans])
  refine ⟨Ω', .lit (.bool (!b)), EvalRv.boolNeg rfl he rfl, ?_, hΩ,
    ToBC.lit rfl rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ rfl (Value.WellFormed.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit (.bool (!b))) Ω')
    exact hlinkΩ.consAnon_lit
  · change Env.VmlTyped Γ (Env.consAnon (.lit (.bool (!b))) Ω')
    exact hvmlΩ.consAnon_lit
  · exact hpartialΩ.consAnon_lit
  · change (Env.consAnon (.lit (.bool (!b))) Ω').BorrowAcyclic
    exact hacycΩ.consAnon_noMutBorrow Value.NoMutBorrow.lit

theorem simInvariant_tail_lit_full {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (h : Env.SimInvariant Γ [.lit lv] Ω) :
    Env.SimInvariant Γ [] Ω :=
  ⟨simInvariant_tail_lit h.1,
    by simpa [Env.consAnonList] using h.2.tail_consAnon⟩

theorem rvU32Add_sim_full {Γ : LftCtx} {Ω : Env} {o₀ o₁ : BC.Operand}
    {Ω_r₀ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (ho₀ : BC.EvalOp Γ Ω.toBC o₀ (.lit .u32) Ω_r₀)
    (ho₁ : BC.EvalOp Γ Ω_r₀ o₁ (.lit .u32) Ω_r') :
    RvSim Γ Ω (.binOp .add o₀ o₁) (.lit .u32) Ω_r' := by
  obtain ⟨Ω₀, v₀, he₀, hinv₀, hΩ₀, hto₀⟩ := operand_sim ho₀ hinv
  obtain ⟨lv₀, hv₀, hty₀⟩ := toBC_lit_inv hto₀
  subst hv₀
  obtain ⟨n, rfl⟩ : ∃ n, lv₀ = .u32 n := by
    cases lv₀ with
    | u32 n => exact ⟨n, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₀
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₀
  have hinv₀' := simInvariant_tail_lit_full hinv₀
  rw [← hΩ₀] at ho₁
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim ho₁ hinv₀'
  obtain ⟨lv₁, hv₁, hty₁⟩ := toBC_lit_inv hto₁
  subst hv₁
  obtain ⟨m, rfl⟩ : ∃ m, lv₁ = .u32 m := by
    cases lv₁ with
    | u32 m => exact ⟨m, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
  obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
  obtain ⟨hwf₁, hlink₁, hvml₁, hpartial₁, hanon₁⟩ := hcore₁
  have hwfΩ₁ : Env.WellFormedAndLive Γ Ω₁ :=
    wf_tail_loanFree hwf₁ (by simp [Value.loans])
  have hlinkΩ₁ : Env.VmlLinked Γ Ω₁ := by
    change Env.VmlLinked Γ (Env.consAnon (.lit (.u32 m)) Ω₁) at hlink₁
    exact hlink₁.tail_consAnon
  have hvmlΩ₁ : Env.VmlTyped Γ Ω₁ := by
    change Env.VmlTyped Γ (Env.consAnon (.lit (.u32 m)) Ω₁) at hvml₁
    exact hvml₁.tail_consAnon (by simp [Value.loans])
  have hacycΩ₁ : Ω₁.BorrowAcyclic := by
    change (Env.consAnon (.lit (.u32 m)) Ω₁).BorrowAcyclic at hacyc₁
    exact hacyc₁.tail_consAnon
  have hpartialΩ₁ : Env.VirtualBottomPartiallyForgettable Γ Ω₁ := by
    change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon (.lit (.u32 m)) Ω₁) at hpartial₁
    exact hpartial₁.tail_consAnon_loanFree (by simp [Value.loans])
  refine ⟨Ω₁, .lit (.u32 (n + m)),
    EvalRv.u32Add rfl he₀ he₁ rfl, ?_, hΩ₁, ToBC.lit rfl rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hanon₁⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ₁ rfl (Value.WellFormed.lit rfl) trivial
  · change Env.VmlLinked Γ (Env.consAnon (.lit (.u32 (n + m))) Ω₁)
    exact hlinkΩ₁.consAnon_lit
  · change Env.VmlTyped Γ (Env.consAnon (.lit (.u32 (n + m))) Ω₁)
    exact hvmlΩ₁.consAnon_lit
  · exact hpartialΩ₁.consAnon_lit
  · change (Env.consAnon (.lit (.u32 (n + m))) Ω₁).BorrowAcyclic
    exact hacycΩ₁.consAnon_noMutBorrow Value.NoMutBorrow.lit

theorem rvNew_sim_full {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (ho : BC.EvalOp Γ Ω.toBC o τ Ω_r') :
    RvSim Γ Ω (.new o) (.box τ) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ := operand_sim ho hinv
  obtain ⟨hcore, hacyc⟩ := hinv'
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl, ?_, hΩ,
    ToBC.box rfl hto rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using wf_consAnon_box hwf
  · change Env.VmlLinked Γ (Env.consAnon (.box v) Ω')
    change Env.VmlLinked Γ (Env.consAnon v Ω') at hlink
    exact hlink.box_of_held
  · change Env.VmlTyped Γ (Env.consAnon (.box v) Ω')
    change Env.VmlTyped Γ (Env.consAnon v Ω') at hvml
    exact hvml.box_of_held
  · change Env.VirtualBottomPartiallyForgettable Γ
      (Env.consAnon v Ω') at hpartial
    exact hpartial.box_of_held
  · change (Env.consAnon (.box v) Ω').BorrowAcyclic
    change (Env.consAnon v Ω').BorrowAcyclic at hacyc
    exact hacyc.box_of_held

theorem rvShrBorrowFresh_sim_full {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {τ_a τ_l τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : BC.LftLive Γ β) (hαβ : BC.LftGe Γ α β)
    (hsub : BC.Subtype Γ τ_a τ_l)
    (hss : BC.SharedSubtype Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan α τ_l) Ω_r') :
    RvSim Γ Ω (.shrBorrow p) (.shrBorrow β τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  change Env.WellFormedAndLive Γ Ω at hwf
  change Env.VmlLinked Γ Ω at hlink
  change Env.VmlTyped Γ Ω at hvml
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_v, hal⟩ :=
    access_toBC_noShrDeref hwf hacc
  obtain ⟨ρ, hread⟩ := hpl.envRead
  have hwt_a := hwf.wellTyped_of_envRead hread
  have hvml_a : Value.VmlTyped Γ Ω v_a :=
    Env.VmlTyped.value_of_envRead (Γ := Γ) hvml hread
  have hlink_a : Value.VmlLinked Γ v_a := by
    intro Q α_s γ w σ_s σ_f hr
    exact hlink (hread.append hr)
  have hmut_a : Value.MutLoanLinked Γ v_a :=
    hwf.mutLoanLinked_of_envRead hread
  have hborrow_a : Value.MutBorrowLinked Γ Ω v_a :=
    hwf.mutBorrowLinked_of_envRead hread
  obtain ⟨v_l, hsub_value, hto_l, hal_value, hwt_l,
      hlink_l, hvml_l, hmut_l⟩ :=
    BC.Subtype.retargetValue hwf.lftWf hsub hwf hread hto_v hal hwt_a
      hlink_a hvml_a hmut_a hborrow_a hread.loanSet_subset hal_l
  have hlinked_a : Value.SharedBorrowLinked Γ Ω v_a :=
    Env.WellFormedAndLive.sharedBorrowLinked_of_envRead hwf hread
  have hlinked_l : Value.SharedBorrowLinked Γ Ω v_l :=
    Subtype.sharedBorrowLinked hsub_value hlinked_a
  have hborrow_l : Value.MutBorrowLinked Γ Ω v_l :=
    hsub_value.mutBorrowLinked hborrow_a
  have hrel_l : SharedSubtypeVT Γ Ω v_l τ_c :=
    (hto_l.sharedSubtype_refl hlinked_l hlink_l hmut_l hborrow_l).trans hss
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet (Ω.loanSet ∪ v_l.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inl (by
      simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_l.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwl⟩ := writeExists_of_place_shared hpl (.shrLoan ℓ α v_l)
  obtain ⟨hwf', hlink', hvml'⟩ :=
    sharedLoan_write_preserves hwf hlink hvml hpl hto_v
      (hwf.lftWf.live_of_ge hβ hαβ) hsub_value hto_l
      hal_value hwt_l hlink_l hvml_l hmut_l hfreshΩ hfreshValue
      hacc.bot_not_mem hwl
  have hacyc' : Ω'.BorrowAcyclic :=
    hacyc.sharedLoan_write hpl hsub_value hfreshΩ hfreshValue
      hacc.bot_not_mem hwl
  have hwfResult :
      Env.WellFormedAndLive Γ (Env.consAnon (.shrBorrow ℓ [] β τ_c) Ω') := by
    have hread_l := hwl.read_written.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
    have hrel_l' : SharedSubtypeVT Γ Ω' v_l τ_c :=
      (hwf'.sharedSubtype_refl hlink' hread_l hto_l).trans hss
    have hcompat_l' :=
      hrel_l'.toCompat_of_invariant hwf' hlink' hvml'
        ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_l
    exact wf_consAnon_freshShrBorrow hwf' hwl hαβ hrel_l' hcompat_l'
      ⟨hβ, hal_c⟩
  refine ⟨Ω', .shrBorrow ℓ [] β τ_c,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ hsub_value hrel_l
      hal_value hal_c hfreshΩ hfreshValue hwl rfl, ?_,
    envWrite_toBC_noShrDeref hpl hacc hwl hwr
      (ToBC.shrLoan rfl hto_l rfl),
    ToBC.shrBorrow rfl rfl⟩
  refine ⟨⟨by simpa [Env.consAnonList] using hwfResult,
    ?_, ?_, ?_, hanon.write_place_noShrDeref hpl hwl⟩, ?_⟩
  · exact hlink'.consAnon_shrBorrow
  · exact hvml'.consAnon_shrBorrow
  · intro π v τ hread
    exact (hwfResult.virtualBottomForgettable hread).toPartial
  · exact hacyc'.consAnon_noMutBorrow Value.NoMutBorrow.shrBorrow

theorem rvMutBorrow_sim_full {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hβ : BC.LftLive Γ β) (hαβ : BC.LftGe Γ α β)
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan α τ_p) Ω_r') :
    RvSim Γ Ω (.mutBorrow p) (.mutBorrow β τ_p τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto_c, hal⟩ := access_toBC_mut hwf hacc
  have hα := hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoan Ω
  have hfreshSet : ℓ ∉ Ω.loanSet := by
    unfold Env.FreshLoan at hfresh
    simpa [Env.loanSet] using hfresh
  obtain ⟨Ω', hwl⟩ :=
    writeExists_of_place hpl (.mutLoan ℓ α α τ_p τ_p)
  have hacyc' :
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω').BorrowAcyclic := by
    cases hpl with
    | base hfind hlook hpe =>
        obtain ⟨Pi₀, hpath, hread_v⟩ := place_mut_read hpe rfl
        simp only [List.nil_append] at hpath
        obtain ⟨rfl, rfl⟩ := hpath
        exact hacyc.mutBorrow_relocate hfreshSet hlook hread_v hto_c
          (by simp only [BC.Value.shape]; exact BC.Compat.toShape hcompat)
          hwl
  refine ⟨Ω', .mutBorrow ℓ β τ_p v_c,
    EvalRv.mutBorrow rfl hpl hto_c hcompat hwfτ hβ hαβ hfresh hwl rfl,
    ?_, envWrite_toBC hpl hacc hwl hwr (ToBC.mutLoan rfl rfl),
    ToBC.mutBorrow rfl hto_c rfl⟩
  refine ⟨⟨wf_mutBorrow_relocate hwf hpl hto_c hwfτ hcompat hα hβ hαβ
    hfresh hwl hacc.bot_not_mem, ?_, ?_, ?_,
    hanon.write_place hpl hwl⟩,
    hacyc'⟩
  · exact hlink.mutBorrow_relocate hpl hwl
  · exact hvml.mutBorrow_relocate hpl hwl
  · exact hpartial.mutBorrow_relocate hpl hwl hacc.bot_not_mem

theorem rvShrBorrowBorrow_sim_full {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.shrBorrow α τ_l) π_b)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hβ : BC.LftLive Γ β) (hαβ : BC.LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hlink hacc
  have hal_access := access_toBC_allLive hwf hacc
  obtain ⟨ℓ, P_b, α₀, τ_b, π_b, ρ_b, π_l, π_a, α_l, v_l, v_a,
      hpl, hread_b, hEl, hdisj, hα_lα, hpe_prefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hrel₀ hal₀ hal_access.1
  obtain ⟨ρ_a, hread_a⟩ := hpe_prefix.envRead_output
    (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj (.deref β rfl rfl) v_a hrel_a
      π_a ρ_a (hwf.allLive_read hread_a) hal_access.2 hread_a
  have hrel_c := hrel_out.trans hss
  obtain ⟨ρ_out, hread_out⟩ := hpe.envRead_output hread_a
  have hcompat_c := hrel_c.toCompat_of_invariant hwf hlink hvml
    ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_out
  have hα_lβ : BC.LftGe Γ α_l β :=
    BC.LftLe.trans hαβ hα_lα
  have hpe_full :
      PlaceEval Γ Ω π_l v_l (P_b ++ P) (.deref β) v_out π' :=
    (hpe_prefix.deref_mono hαβ).then hpe
  refine ⟨Ω, .shrBorrow ℓ (P_b ++ P) β τ_c,
    EvalRv.shrBorrowBorrow rfl hpl hEl hβ hα_lβ hpe_full
      hrel_c hal_c rfl, ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_shrBorrow_existing hwf ⟨hβ, bcAllLive_of hal_c⟩
        ⟨π_l, π', α_l, v_l, v_out, hEl,
          hα_lβ, hpe_full, hrel_c, hcompat_c⟩
  · change Env.VmlLinked Γ
      (Env.consAnon (.shrBorrow ℓ (P_b ++ P) β τ_c) Ω)
    exact hlink.consAnon_shrBorrow
  · change Env.VmlTyped Γ
      (Env.consAnon (.shrBorrow ℓ (P_b ++ P) β τ_c) Ω)
    exact hvml.consAnon_shrBorrow
  · apply hpartial.consAnon
    intro Q v τ hread
    cases hread <;> simp_all
  · change (Env.consAnon (.shrBorrow ℓ (P_b ++ P) β τ_c) Ω).BorrowAcyclic
    exact hacyc.consAnon_noMutBorrow Value.NoMutBorrow.shrBorrow

theorem rvShrBorrowLoan_sim_full {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value} {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.shrLoan α τ_l) π)
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hβ : BC.LftLive Γ β) (hαβ : BC.LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwf, hlink, hvml, hpartial, hanon⟩ := hcore
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hlink hacc
  have hal_access := access_toBC_allLive hwf hacc
  obtain ⟨ℓ, α₀, v_l, π_l, ρ_l, hpl, hα₀α, hrel_l, hEl⟩ :=
    hpl₀.normalize_sharedLoan hwf hrel₀ hal₀ hal_access
  have hread_l : EnvRead Ω
      ⟨ρ_l.pos, ρ_l.projs ++ [BC.PathElem.loan]⟩ v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_out, π', hpe_inv, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj (.deref β rfl rfl) v_l hrel_l
      ρ_l _ (hwf.allLive_read hread_l) hal_access.2 hread_l
  have hrel_c := hrel_out.trans hss
  obtain ⟨ρ_out, hread_out⟩ := hpe_inv.envRead_output hread_l
  have hcompat_c := hrel_c.toCompat_of_invariant hwf hlink hvml
    ⟨fun _ h => h, fun _ h => BC.LftDead.mem h⟩ hread_out
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe_inv.rebase (π_l ++ [BC.PathElem.loan])
  have hα₀β : BC.LftGe Γ α₀ β :=
    BC.LftLe.trans hαβ hα₀α
  refine ⟨Ω, .shrBorrow ℓ P β τ_c,
    EvalRv.shrBorrowLoan rfl hpl hβ hα₀β hpe_eval
      hrel_c hal_c rfl, ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_shrBorrow_existing hwf ⟨hβ, bcAllLive_of hal_c⟩
        ⟨ρ_l, π', α₀, v_l, v_out, hEl, hα₀β,
          hpe_inv, hrel_c, hcompat_c⟩
  · change Env.VmlLinked Γ (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω)
    exact hlink.consAnon_shrBorrow
  · change Env.VmlTyped Γ (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω)
    exact hvml.consAnon_shrBorrow
  · apply hpartial.consAnon
    intro Q v τ hread
    cases hread <;> simp_all
  · change (Env.consAnon (.shrBorrow ℓ P β τ_c) Ω).BorrowAcyclic
    exact hacyc.consAnon_noMutBorrow Value.NoMutBorrow.shrBorrow

theorem rvalue_sim {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant Γ [] Ω) :
    RvSim Γ Ω rv τ Ω_r' := by
  induction hbc with
  | op hrv ho =>
      subst hrv
      exact rvOp_sim_full (operand_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv; subst hτ
      exact rvMutBorrow_sim_full hinv hacc hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss hal_l hal_c hwr hτ =>
      subst hrv; subst hτ
      exact rvShrBorrowFresh_sim_full hinv hacc hβ hαβ
        hsub hss hal_l hal_c hwr
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowBorrow_sim_full hinv hacc hproj hβ hαβ hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowLoan_sim_full hinv hacc hproj hβ hαβ hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv; subst hτ
      exact rvBoolNeg_sim_full hinv ho
  | u32Add hrv ho₀ ho₁ hτ =>
      subst hrv; subst hτ
      exact rvU32Add_sim_full hinv ho₀ ho₁
  | new hrv ho hτ =>
      subst hrv; subst hτ
      exact rvNew_sim_full hinv ho

theorem assign_sim {Γ : LftCtx} {Ω : Env} {s : BC.Statement}
    {Γ' : LftCtx} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.EvalStmt Γ Ω.toBC s Γ' Ω_r') :
    StmtSim Γ Ω s Γ' Ω_r' := by
  /- BLOCKER (documented, not a rule/invariant issue): same compounding-drift family as
     `assign_core_sim` in `Assign.lean` (which this theorem's proof structure calls via
     `rvalue_core_sim`/analogous core lemmas). Specifically, on top of `assign_core_sim`'s own
     already-documented blockers (`Env.CoreSimInvariant` destructuring now yields a pair for the
     virtual-bottom/anon-droppable component, `Forgettable`'s constructor no longer accepts a bare
     triple, `Value.WellFormed` needs an explicit `Env` argument), attempting to uncomment this proof
     surfaces the identical three drifts in-place:
     - `⟨hwf₁, hlink₁, hvml₁, hanon₁⟩ := hinv₁` no longer matches `Env.CoreSimInvariant`'s current
       shape (last component is a conjunction, and `hanon₁.write_place` no longer resolves).
     - `⟨τ_dest, hto_dest, hdrop⟩ : Forgettable Γ' Ω₁ none v_dest` fails: `Forgettable` now has more
       than one constructor, so anonymous-constructor notation is rejected.
     - `Value.WellFormed Γ' v_rv` needs an extra `Env` argument (`Value.WellFormed Γ' Ω₁ v_rv`), same mechanical
       fix applied elsewhere in this file/`Assign.lean`.
     Since this is the top-level orchestrator that also transitively depends on the still-blocked
     `Env.VmlTyped.assign_swap` / `Env.AnonDroppable.pushAnon` (in `Assign.lean`) and
     `assign_core_sim` itself, this was left as a documented sorry rather than attempting a partial
     fix that could not be completed without resolving the upstream invariant-shape blockers first.
     The commented-out body below is the pre-drift proof, kept for reference; it mirrors
     `assign_core_sim`'s structure closely (rvalue_sim + place/write/forget/pushAnon/move_restore
     chain) and should transfer once the upstream destructuring/constructor drifts are fixed. -/
  sorry
/-
  cases hbc with
  | @assign p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs hrv hacc hassign hdrop hcompat hwr hΓ hΩ =>
      subst hs; subst hΓ; subst hΩ
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv⟩ :=
        rvalue_sim hrv hinv
      rw [← hΩ₁] at hacc hwr
      obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
      obtain ⟨hwf₁, hlink₁, hvml₁, hanon₁⟩ := hcore₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest⟩ :=
        access_toBC_mut_held (held := [v_rv]) hwf₁ hacc
      have hassign_dest : v_dest.isAssignable = true := by
        rw [toBC_isAssignable hto_dest]
        exact hassign
      have hcompat_l : Compat v_rv v_dest :=
        ⟨τ_rv, τ_dest, hto_rv, hto_dest, hcompat⟩
      obtain ⟨Ω₂, hwl⟩ := writeExists_of_place hpl v_rv
      have hΩ₂ := envWrite_toBC hpl hacc hwl hwr hto_rv
      refine ⟨Ω₂.pushAnon τ_dest v_dest,
        EvalStmt.assign rfl hrv_l hpl hassign_dest hto_dest
          ⟨τ_dest, hto_dest, hdrop⟩
          hcompat_l hwl rfl rfl,
        ?_, by simpa using hΩ₂⟩
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · change Env.WellFormedAndLive Γ' (Ω₂.pushAnon τ_dest v_dest)
          change Env.WellFormedAndLive Γ' (Env.consAnon v_rv Ω₁) at hwf₁
          change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
          have hwt_rv : Value.WellFormed Γ' v_rv :=
            hwf₁.bindingsWf _ List.mem_cons_self
          have hal_rv : Value.AllLive Γ' v_rv :=
            hwf₁.allLive _ List.mem_cons_self
          have hvml_rv : v_rv.VmlTyped Γ' :=
            Env.VmlTyped.value_of_envRead hvml₁
              (EnvRead.base (π := ⟨0, []⟩) (consAnon_lookup_zero _ _)
                (Read.base rfl rfl))
          have hsafe_rv : v_rv.AssignmentSafe :=
            Value.assignmentSafe_of_wellTyped hwf₁.lftWf hwt_rv hal_rv
              hvml_rv hto_rv hrv.result_moveable
          obtain ⟨Ω_b, hbot⟩ :=
            writeExists_of_place hpl (.bot none τ_dest)
          have hpl_held := place_mut_lift (held := [v_rv]) hpl
          have hbot_held := hbot.consAnonList (held := [v_rv])
          have hwf_moved :
              Env.WellFormedAndLive Γ'
                (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
            change WellFormedVal Γ' v_dest
              (Env.consAnonList [v_rv] Ω_b)
            exact wf_move_relocate hwf₁ hpl_held hto_dest hbot_held
              hacc.bot_not_mem
          have hvml_moved :
              Env.VmlTyped Γ'
                (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
            change Env.VmlTyped Γ'
              (Env.consAnon v_dest (Env.consAnonList [v_rv] Ω_b))
            exact hvml₁.move_relocate hpl_held hbot_held
          have hwf_swapped := hwf_moved.swap_heads
          have hvml_swapped :
              Env.VmlTyped Γ'
                (Env.consAnon v_rv (Env.consAnon v_dest Ω_b)) :=
            Env.VmlTyped.swap_heads hvml_moved
          cases hpl with
          | base hfind hlook_dest hpe =>
            obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
            simp only [BC.Path.mk.injEq, List.nil_append] at hπ
            obtain ⟨rfl, rfl⟩ := hπ
            cases hwl with
            | @base old_new out_new hlook_new hwrite_new hΩ₂ =>
              have hroot_new :=
                Option.some.inj (hlook_dest.symm.trans hlook_new)
              subst hroot_new
              cases hbot with
              | @base old_bot out_bot hlook_bot hwrite_bot hΩ_b =>
                have hroot_bot :=
                  Option.some.inj (hlook_dest.symm.trans hlook_bot)
                subst hroot_bot
                subst hΩ₂; subst hΩ_b
                have hread_new : MutRead out_new Pi v_rv :=
                  hread_dest.write_new hwrite_new
                have hlook_new' :
                    (Env.consAnon v_dest (Ω₁.update i_l out_new)).lookup
                        (i_l + 1) = some out_new := by
                  exact (consAnon_lookup_succ v_dest
                    (Ω₁.update i_l out_new) i_l).trans
                    (Env.lookup_update_self (t' := out_new) hlook_dest)
                have hwrite_restore :
                    Write out_new Pi (.bot none τ_dest) out_bot :=
                  hwrite_new.replace hwrite_bot
                have hrestore :
                    EnvWrite
                      (Env.consAnon v_dest (Ω₁.update i_l out_new))
                      ⟨i_l + 1, Pi⟩ (.bot none τ_dest)
                      (Env.consAnon v_dest (Ω₁.update i_l out_bot)) := by
                  exact EnvWrite.base hlook_new' hwrite_restore
                    (calc
                      Env.consAnon v_dest (Ω₁.update i_l out_bot) =
                          Env.consAnon v_dest
                            ((Ω₁.update i_l out_new).update i_l out_bot) := by
                              rw [Env.update_override hlook_dest]
                      _ = (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)).update
                              (i_l + 1) out_bot :=
                        (update_consAnon v_dest
                          (Ω₁.update i_l out_new) i_l out_bot).symm)
                have hwf_restored :=
                  wf_move_restore hwf_swapped hvml_swapped hlook_new'
                    hread_new hto_rv hsafe_rv
                    (BC.Compat.toShape hcompat).symm hrestore
                    hacc.bot_not_mem
                exact Env.WellFormedAndLive.pushAnon_of_consAnon hwf_restored
        · change Env.VmlLinked Γ' (Ω₂.pushAnon τ_dest v_dest)
          change Env.VmlLinked Γ' (Env.consAnon v_rv Ω₁) at hlink₁
          exact hlink₁.assign_swap hpl hwl
        · change Env.VmlTyped Γ' (Ω₂.pushAnon τ_dest v_dest)
          change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
          exact hvml₁.assign_swap hpl hwl
        · exact Env.AnonDroppable.pushAnon
            (hanon₁.write_place hpl hwl) ⟨τ_dest, hto_dest, hdrop⟩
      · change (Ω₂.pushAnon τ_dest v_dest).BorrowAcyclic
        change (Env.consAnon v_rv Ω₁).BorrowAcyclic at hacyc₁
        change Env.WellFormedAndLive Γ' (Env.consAnon v_rv Ω₁) at hwf₁
        change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
        have hwt_rv : Value.WellFormed Γ' v_rv :=
          hwf₁.bindingsWf _ List.mem_cons_self
        have hal_rv : Value.AllLive Γ' v_rv :=
          hwf₁.allLive _ List.mem_cons_self
        have hvml_rv : v_rv.VmlTyped Γ' :=
          Env.VmlTyped.value_of_envRead hvml₁
            (EnvRead.base (π := ⟨0, []⟩) (consAnon_lookup_zero _ _)
              (Read.base rfl rfl))
        have hsafe_rv : v_rv.AssignmentSafe :=
          Value.assignmentSafe_of_wellTyped hwf₁.lftWf hwt_rv hal_rv
            hvml_rv hto_rv hrv.result_moveable
        obtain ⟨Ω_b, hbot⟩ :=
          writeExists_of_place hpl (.bot none τ_dest)
        have hpl_held := place_mut_lift (held := [v_rv]) hpl
        have hbot_held := hbot.consAnonList (held := [v_rv])
        have hwf_moved :
            Env.WellFormedAndLive Γ'
              (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
          change WellFormedVal Γ' v_dest
            (Env.consAnonList [v_rv] Ω_b)
          exact wf_move_relocate hwf₁ hpl_held hto_dest hbot_held
            hacc.bot_not_mem
        have hvml_moved :
            Env.VmlTyped Γ'
              (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
          change Env.VmlTyped Γ'
            (Env.consAnon v_dest (Env.consAnonList [v_rv] Ω_b))
          exact hvml₁.move_relocate hpl_held hbot_held
        have hwf_swapped := hwf_moved.swap_heads
        have hvml_swapped :
            Env.VmlTyped Γ'
              (Env.consAnon v_rv (Env.consAnon v_dest Ω_b)) :=
          Env.VmlTyped.swap_heads hvml_moved
        cases hpl with
        | base hfind hlook_dest hpe =>
          obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
          simp only [BC.Path.mk.injEq, List.nil_append] at hπ
          obtain ⟨rfl, rfl⟩ := hπ
          cases hwl with
          | @base old_new out_new hlook_new hwrite_new hΩ₂ =>
            have hroot_new :=
              Option.some.inj (hlook_dest.symm.trans hlook_new)
            subst hroot_new
            cases hbot with
            | @base old_bot out_bot hlook_bot hwrite_bot hΩ_b =>
              have hroot_bot :=
                Option.some.inj (hlook_dest.symm.trans hlook_bot)
              subst hroot_bot
              subst hΩ₂; subst hΩ_b
              have hlook_held :=
                (consAnon_lookup_succ v_rv Ω₁ i_l).trans hlook_dest
              have hacyc_moved :
                  (Env.consAnon v_dest
                    (Env.consAnon v_rv (Ω₁.update i_l out_bot))).BorrowAcyclic := by
                simpa [update_consAnon] using
                  hacyc₁.move_relocate hlook_held hread_dest hto_dest
                    rfl hwrite_bot
              have hacyc_swapped :
                  (Env.consAnon v_rv
                    (Env.consAnon v_dest
                      (Ω₁.update i_l out_bot))).BorrowAcyclic :=
                hacyc_moved.swap_heads
              have hread_new : MutRead out_new Pi v_rv :=
                hread_dest.write_new hwrite_new
              have hlook_new' :
                  (Env.consAnon v_dest (Ω₁.update i_l out_new)).lookup
                      (i_l + 1) = some out_new := by
                exact (consAnon_lookup_succ v_dest
                  (Ω₁.update i_l out_new) i_l).trans
                  (Env.lookup_update_self (t' := out_new) hlook_dest)
              have hwrite_restore :
                  Write out_new Pi (.bot none τ_dest) out_bot :=
                hwrite_new.replace hwrite_bot
              have hrestore :
                  EnvWrite (Env.consAnon v_dest (Ω₁.update i_l out_new))
                    ⟨i_l + 1, Pi⟩ (.bot none τ_dest)
                    (Env.consAnon v_dest (Ω₁.update i_l out_bot)) := by
                exact EnvWrite.base hlook_new' hwrite_restore
                  (calc
                    Env.consAnon v_dest (Ω₁.update i_l out_bot) =
                        Env.consAnon v_dest
                          ((Ω₁.update i_l out_new).update i_l out_bot) := by
                            rw [Env.update_override hlook_dest]
                    _ = (Env.consAnon v_dest
                          (Ω₁.update i_l out_new)).update
                            (i_l + 1) out_bot :=
                      (update_consAnon v_dest
                        (Ω₁.update i_l out_new) i_l out_bot).symm)
              have hacyc_restored :=
                hacyc_swapped.move_restore hwf_swapped hvml_swapped
                  hlook_new' hread_new hto_rv hsafe_rv
                  (BC.Compat.toShape hcompat).symm hrestore
                  hacc.bot_not_mem
              exact hacyc_restored.pushAnon_of_consAnon



-/

end BorrowCheck.LLBCA
