module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinks
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem reservedRecords_loan_right {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {rs ss : List ReservedRecord} (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs ss) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) rs (ReservedRecords.prefix .loan ss) := by
  induction h with
  | nil => exact .nil
  | cons hr hs ih =>
      refine .cons ⟨?_, hr.2⟩ ih
      simpa only [PathElems.borrowTrace, List.filterMap_cons, PathElem.borrowTrace?] using hr.1

theorem SequenceLinks.returned_reservedRecords {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) (vis : Bool) (β : Option Lifetime) :
    List.Forall₂ (ReservedRecord.Rel D Δ Γ) source.reservedRecords
      (if vis then Value.fakeMutLoan β target else target).reservedRecords := by
  cases vis with
  | false => exact h.reservedRecords
  | true => exact reservedRecords_loan_right h.reservedRecords

private theorem path_append_assoc (π : Path) (P Q : PathElems) :
    (π ++ P) ++ Q = π ++ (P ++ Q) := by
  change (⟨π.pos, (π.projs ++ P) ++ Q⟩ : Path) = ⟨π.pos, π.projs ++ (P ++ Q)⟩
  rw [List.append_assoc]

private theorem branches_filter_trace (P : PathElems) :
    P.branches = P.borrowTrace.filterMap id := by
  induction P with
  | nil => rfl
  | cons e P ih =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simpa only [PathElems.branches, PathElems.borrowTrace, List.filterMap_cons,
            PathElem.branch?, PathElem.borrowTrace?, id_eq] using ih
      | field i =>
          simpa only [PathElems.branches, PathElems.borrowTrace, List.filterMap_cons,
            PathElem.branch?, PathElem.borrowTrace?, id_eq] using congrArg (List.cons i) ih

private theorem Write.reserved_origin {source target new : Value} {P : PathElems}
    {d : ReservedDescriptor} (hw : Write source P new target) (hn : P ≠ [])
    (hd : target.reservedDescriptor = some d) :
    ∃ d₀, source.reservedDescriptor = some d₀ ∧
      d₀.family = d.family ∧ d₀.loan = d.loan := by
  cases hw with
  | base hp ho => exact (hn hp).elim
  | resLoan hv hp ho hi | cyclicResLoan hv hp ho hi =>
      subst hv; subst ho
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst d
      exact ⟨_, rfl, rfl, rfl⟩
  | var hv hp ho hi | derefBox hv hp ho hi | derefMutBorrow hv hp ho hi | pinnedMutBorrow hv hp ho hi
  | cyclicMutBorrow hv hp ho hi
  | virtualMutLoan hv hp ho hi | fakeMutLoan hv hp ho hi | shrLoan hv hp ho hi
  | activatedResLoan hv hp ho hi | activatedResBorrow hv hp ho hi | bot hv hp ho hi | deadMutBorrow hv hp ho hi | deadShrBorrow hv hp ho hi
  | ifThenElse hv hp ho hi =>
      subst ho
      simp only [Value.reservedDescriptor, reduceCtorEq] at hd
  | fieldTuple hv hg hp ho hi | fieldAdt hv hg hp ho hi | fieldVariants hv hg hp ho hi =>
      subst ho
      simp only [Value.reservedDescriptor, reduceCtorEq] at hd

private theorem Read.dead_none_not_reserved {p₀ p c₀ c : BC.Ty} {P : PathElems}
    {v : Value} {d : ReservedDescriptor}
    (hr : Read (.deadMutBorrow none p₀ p c₀ c none) P v)
    (hd : v.reservedDescriptor = some d) : False := by
  cases P with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst v
      simp [Value.reservedDescriptor] at hd
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A reserved give-back occurrence is either outside the cleared current
region or is paired by its exact occurrence-list index. -/
inductive Env.ReservedGivenBack (π_b π_l : Path) (source returned : Value)
    (old now : Path) (edge : PathElem := .deref) : Prop where
  | same : now = old → ¬ Path.IsPrefix (π_b ++ [edge]) old →
      Env.ReservedGivenBack π_b π_l source returned old now edge
  | moved : ∀ (i : Nat) (hi : i < source.reservedRecords.length)
      (hj : i < returned.reservedRecords.length),
      old = (π_b ++ [edge]) ++ (source.reservedRecords[i]'hi).1 →
      now = π_l ++ (returned.reservedRecords[i]'hj).1 →
      Env.ReservedGivenBack π_b π_l source returned old now edge

theorem Env.ReservedGivenBack.functional {π_b π_l old now now' : Path}
    {source returned : Value} {edge : PathElem}
    (h : Env.ReservedGivenBack π_b π_l source returned old now edge)
    (h' : Env.ReservedGivenBack π_b π_l source returned old now' edge) : now = now' := by
  cases h with
  | same he hn =>
      cases h' with
      | same he' hn' => exact he.trans he'.symm
      | moved i hi hj hs ht =>
          apply False.elim
          apply hn
          rw [hs]
          exact ⟨rfl, List.prefix_append _ _⟩
  | moved i hi hj hs ht =>
      cases h' with
      | same he hn =>
          apply False.elim
          apply hn
          rw [hs]
          exact ⟨rfl, List.prefix_append _ _⟩
      | moved j hi' hj' hs' ht' =>
          have hp := congrArg Path.projs (hs.symm.trans hs')
          change _ ++ (source.reservedRecords[i]'hi).1 =
            _ ++ (source.reservedRecords[j]'hi').1 at hp
          have he := source.reservedRecords_index_eq (List.append_cancel_left hp)
          subst j
          exact ht.trans ht'.symm

theorem Env.ReservedGivenBack.toGivenBack {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {π_b π_l old now : Path} {source returned : Value}
    (h : Env.ReservedGivenBack π_b π_l source returned old now)
    (hr : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords) :
    Env.GivenBack π_b π_l old now := by
  cases h with
  | same he hn => exact .same he
  | moved i hi hj hs ht =>
      have hrecord := hr.get hi hj
      have htrace := hrecord.1
      have hbranches := congrArg (List.filterMap id) htrace
      simp only [List.get_eq_getElem, ← branches_filter_trace] at hbranches
      exact .moved (by simpa only [path_append_assoc, List.singleton_append] using hs)
        ht hbranches.symm

private theorem EnvWrite.clear_reserved_origin {Ω Ω₁ : Env} {π_b π : Path}
    {p₀ p c₀ c : BC.Ty} {v : Value} {d : ReservedDescriptor} (edge : PathElem)
    (hw : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c none) Ω₁)
    (hr : EnvRead Ω₁ π v) (hd : v.reservedDescriptor = some d) :
    ∃ old d₀, EnvRead Ω π old ∧ old.reservedDescriptor = some d₀ ∧
      d₀.family = d.family ∧ d₀.loan = d.loan ∧
      ¬ Path.IsPrefix (π_b ++ [edge]) π := by
  rcases hw.read_cases hr with ⟨hdisj, hold⟩ |
    ⟨S, he, hnew⟩ | ⟨S, he, hn, old, hold, hwrite⟩
  · refine ⟨v, d, hold, hd, rfl, rfl, ?_⟩
    intro hp
    apply hdisj.1
    exact ⟨hp.1, (List.prefix_append π_b.projs [edge]).trans hp.2⟩
  · exact (hnew.dead_none_not_reserved hd).elim
  · obtain ⟨d₀, hd₀, hf, hl⟩ := hwrite.reserved_origin hn hd
    refine ⟨old, d₀, hold, hd₀, hf, hl, ?_⟩
    intro hp
    have hlen := hp.2.length_le
    have hproj := congrArg Path.projs he
    simp only [Path.append_projs] at hproj hlen
    rw [hproj] at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    omega

theorem Env.reservedReturn_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path} {source returned v : Value}
    {p₀ p c₀ c : BC.Ty} {d : ReservedDescriptor} {edge : PathElem}
    (hb : EnvRead Ω (π_b ++ [edge]) source)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c none) Ω₁)
    (hwl : EnvWrite Ω₁ π_l returned Ω₂)
    (hrecords : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d) :
    ∃ π₀ old d₀, EnvRead Ω π₀ old ∧ old.reservedDescriptor = some d₀ ∧
      d₀.family = d.family ∧ d₀.loan = d.loan ∧
      Env.ReservedGivenBack π_b π_l source returned π₀ π edge := by
  rcases hwl.read_cases hr with ⟨hdisj, hold⟩ |
    ⟨Q, rfl, hnew⟩ | ⟨Q, he, hn, mid, hmid, hw⟩
  · obtain ⟨old, d₀, hr₀, hd₀, hf, hl, hp⟩ := hwb.clear_reserved_origin edge hold hd
    exact ⟨π, old, d₀, hr₀, hd₀, hf, hl, .same rfl hp⟩
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hnew.reservedRecords_mem hd)
    have his : i < source.reservedRecords.length := by
      rw [hrecords.length_eq]
      exact hi
    have hrecord : ReservedRecord.Rel D Δ Γ (source.reservedRecords[i]'his) (Q, d) := by
      simpa only [List.get_eq_getElem, hget] using hrecords.get his hi
    obtain ⟨old, hold, hd₀⟩ := Value.reservedRecords_read
      (v := source) (P := (source.reservedRecords[i]'his).1)
      (d := (source.reservedRecords[i]'his).2) (List.getElem_mem his)
    refine ⟨(π_b ++ [edge]) ++ (source.reservedRecords[i]'his).1,
      old, (source.reservedRecords[i]'his).2, ?_, hd₀,
      congrArg Prod.fst hrecord.2.1, hrecord.2.loan, .moved i his hi rfl ?_⟩
    · exact hb.append hold
    · simp only [hget]
  · obtain ⟨d₁, hd₁, hf₁, hl₁⟩ := hw.reserved_origin hn hd
    obtain ⟨old, d₀, hr₀, hd₀, hf₀, hl₀, hp⟩ := hwb.clear_reserved_origin edge hmid hd₁
    exact ⟨π, old, d₀, hr₀, hd₀, hf₀.trans hf₁, hl₀.trans hl₁, .same rfl hp⟩

theorem Env.reservedReturn_unique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π π' : Path} {source returned v v' : Value}
    {p₀ p c₀ c : BC.Ty} {d d' : ReservedDescriptor} {allow : Bool} {edge : PathElem}
    (hwf : Env.WellFormed D Δ Γ Ω allow) (side : Bool)
    (hb : EnvRead Ω (π_b ++ [edge]) source)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c none) Ω₁)
    (hwl : EnvWrite Ω₁ π_l returned Ω₂)
    (hrecords : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords)
    (hr : EnvRead Ω₂ π v) (hr' : EnvRead Ω₂ π' v')
    (hd : v.reservedDescriptor = some d) (hd' : v'.reservedDescriptor = some d')
    (hs : d.Side side) (hs' : d'.Side side) (hid : d.loan = d'.loan) : π' = π := by
  obtain ⟨q, w, d₀, hw, hd₀, hf₀, hl₀, hq⟩ :=
    reservedReturn_origin hb hwb hwl hrecords hr hd
  obtain ⟨q', w', d₁, hw', hd₁, hf₁, hl₁, hq'⟩ :=
    reservedReturn_origin hb hwb hwl hrecords hr' hd'
  have hs₀ : d₀.Side side := by simpa only [ReservedDescriptor.Side, hf₀] using hs
  have hs₁ : d₁.Side side := by simpa only [ReservedDescriptor.Side, hf₁] using hs'
  have hi₀ := Value.reservedDescriptor_sideId hd₀ hs₀
  have hi₁ := Value.reservedDescriptor_sideId hd₁ hs₁
  have heid : d₁.loan = d₀.loan := hl₁.trans (hid.symm.trans hl₀.symm)
  rw [heid] at hi₁
  have he : q' = q := by
    cases side with
    | true => exact hwf.loanUnique hw hw' hi₀ hi₁
    | false => exact hwf.borrowUnique hw hw' hi₀ hi₁
  subst q'
  exact hq'.functional hq

theorem Env.giveBack_reserved_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path} {source returned v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p c₀ c : BC.Ty}
    {d : ReservedDescriptor}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α p₀ p source))
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c none) Ω₁)
    (hwl : EnvWrite Ω₁ π_l returned Ω₂)
    (hrecords : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d) :
    ∃ π₀ old d₀, EnvRead Ω π₀ old ∧ old.reservedDescriptor = some d₀ ∧
      d₀.family = d.family ∧ d₀.loan = d.loan ∧
      Env.ReservedGivenBack π_b π_l source returned π₀ π :=
  reservedReturn_origin (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    hwb hwl hrecords hr hd

theorem Env.giveBack_reserved_unique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π π' : Path} {source returned v v' : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p c₀ c : BC.Ty}
    {d d' : ReservedDescriptor} {allow : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allow) (side : Bool)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α p₀ p source))
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none p₀ p c₀ c none) Ω₁)
    (hwl : EnvWrite Ω₁ π_l returned Ω₂)
    (hrecords : List.Forall₂ (ReservedRecord.Rel D Δ Γ)
      source.reservedRecords returned.reservedRecords)
    (hr : EnvRead Ω₂ π v) (hr' : EnvRead Ω₂ π' v')
    (hd : v.reservedDescriptor = some d) (hd' : v'.reservedDescriptor = some d')
    (hs : d.Side side) (hs' : d'.Side side) (hid : d.loan = d'.loan) : π' = π :=
  reservedReturn_unique hwf side (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    hwb hwl hrecords hr hr' hd hd' hs hs' hid

end BorrowCheck.LLBCA

end
