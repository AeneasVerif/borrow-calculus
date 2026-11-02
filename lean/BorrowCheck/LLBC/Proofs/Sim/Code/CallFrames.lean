module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBC.Proofs.Sim.Code.Operands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Entry

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem pointer_loans_nonempty {v : Value}
    (h : v.loanId ≠ none ∨ v.mutBorrowId ≠ none) : v.loans ≠ [] := by
  rcases h with h | h
  · cases hi : v.loanId with
    | none => exact (h hi).elim
    | some ℓ =>
        rcases Value.loanId_eq_some_iff.mp hi with
          ⟨vis, α₀, α, τ, ts, rfl⟩ | ⟨vis, A, α, τ, ts, rfl⟩ | ⟨vis, α, u, rfl⟩
          | ⟨res, α₀, α, p, vc, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, A, β₀, β, f, ts, vc, rfl⟩
        · simp [Value.loans]
        · simp [Value.loans]
        · simp [Value.loans]
        · simp [Value.loans]
        · simp [Value.loans]
  · cases hi : v.mutBorrowId with
    | none => exact (h hi).elim
    | some ℓ =>
        rcases Value.mutBorrowId_eq_some_iff.mp hi with
          ⟨α₀, α, τ₀, τ, u, rfl⟩ | ⟨A, α, _, tp, _, tc, u, rfl⟩
          | ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩
        · simp [Value.loans]
        · simp [Value.loans]
        · simp [Value.loans]
        · simp [Value.loans]

theorem weak_callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {fd : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hs : LLBC.SimInv D Δ Γ
      (Env.consAnonList ((List.range fd.inputs.length).map values).reverse Ω))
    (htypes : ∀ τ ∈ (fd.inputs ++ fd.locals).map Prod.snd ++ [fd.output],
      (τ.subst σ).WellFormed D Δ.toBC) :
    LLBC.SimInv D Δ Γ.freeze ((FunDecl.envCall fd σ values).pushCallFrame Ω) := by
  let args := ((List.range fd.inputs.length).map values).reverse
  let locals := (fd.locals.map (fun p => Value.bot none (p.2.subst σ))).reverse
  let out := Value.bot none (fd.output.subst σ)
  let source := Env.consAnonList args Ω
  let target := (FunDecl.envCall fd σ values).pushCallFrame Ω
  have hsource : source.bindings.map Prod.snd = args ++ Ω.bindings.map Prod.snd := by
    simp [source, Env.bindings_consAnonList, List.map_map]
  have htarget : target.bindings.map Prod.snd = locals ++ (args ++ out :: Ω.bindings.map Prod.snd) :=
    callee_entry_values fd σ values Ω
  have hlocals : ∀ v ∈ locals, v.WeakWellFormed D Δ := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact (htypes p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_right _ hp, rfl⟩)))
  have hout : out.WeakWellFormed D Δ :=
    (htypes fd.output (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlocalLoans : ∀ v ∈ locals, v.loans = [] := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.loans]
  have houtLoans : out.loans = [] := by simp [out, Value.loans]
  have hctx : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hΓ : Γ.Le Γ.freeze :=
    ⟨fun _ h => h, fun _ h => Finset.mem_union_right _ h, fun _ _ h => hctx.lftLe h⟩
  have hsrc : source.WeakWellFormed D Δ Γ.freeze := hs.1.mono hΓ
  have hsrcValues : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.WeakWellFormed D Δ := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsrc.bindingsWf p hp
  have hbindings : ∀ p ∈ target.bindings, p.2.WeakWellFormed D Δ := by
    intro p hp
    have hm : p.2 ∈ locals ++ (args ++ out :: Ω.bindings.map Prod.snd) := by
      rw [← htarget]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hlocal | harg | hout' | hrest
    · exact hlocals p.2 hlocal
    · exact hsrcValues p.2 (List.mem_append_left _ harg)
    · exact hout' ▸ hout
    · exact hsrcValues p.2 (List.mem_append_right _ hrest)
  obtain ⟨hfwd, hback⟩ := entry_reads hsource htarget hlocalLoans houtLoans
  refine ⟨?_, closedCycles_relocate _ hs.2 hfwd hback⟩
  apply hsrc.relocate_heads hbindings (fun π ρ => rootPath (entryRoot locals.length args.length) π = ρ)
  · intro π v hr hp
    exact ⟨_, v, hfwd hr, rfl, rfl, rfl⟩
  · intro π v hr hp
    obtain ⟨π₀, hr₀, hpath⟩ := hback (pointer_loans_nonempty hp) hr
    exact ⟨π₀, v, hr₀, hpath, rfl, rfl⟩
  · intro π ρ ρ' v v' hR hR' hr hr' hn hn'
    exact hR'.symm.trans hR
  · intro π v hr
    by_cases hbot : ∃ τ, v = .bot none τ
    · obtain ⟨τ, rfl⟩ := hbot
      exact Value.bot_strongAdt.root
    · have hlocalBottom : ∀ w ∈ locals, ∃ τ, w = .bot none τ := by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
        exact ⟨p.2.subst σ, rfl⟩
      obtain ⟨π₀, hr₀⟩ := entry_nonbottom_read_origin hsource htarget hlocalBottom ⟨_, rfl⟩
        (fun τ he => hbot ⟨τ, he⟩) hr
      exact hsrc.strongAdt hr₀

private theorem bindings_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {xs : List (BC.Binder × Value)} {ys : List (BC.Binder × LLBC.Value)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2) xs ys) :
    EnvToLLBC D Δ ⟨xs.map (fun p => EnvElem.binding p.1 p.2)⟩
      ⟨ys.map (fun p => LLBC.EnvElem.binding p.1 p.2)⟩ := by
  induction h with
  | nil => exact .empty rfl rfl
  | @cons p q xs ys hp htail ih =>
      rcases p with ⟨b, v⟩
      rcases q with ⟨b', w⟩
      rcases hp with ⟨rfl, hv⟩
      exact .binding rfl rfl hv ih

theorem envCall_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {fd : BC.FunDecl} {σ ρ : BC.Subst} {values : Nat → Value} {ws : List LLBC.Value}
    (hlen : ws.length = fd.inputs.length)
    (hvals : List.Forall₂ (ToLLBC D Δ) ((List.range fd.inputs.length).map values) ws)
    (htypes : ∀ τ ∈ (fd.inputs ++ fd.locals).map Prod.snd ++ [fd.output],
      BC.Compat D ((τ.subst σ).subst Δ.layoutSubst) (τ.subst ρ)) :
    EnvToLLBC D Δ (FunDecl.envCall fd σ values) (LLBC.FunDecl.envCall fd ρ ws) := by
  have hlocal : List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2)
      (fd.locals.map (fun p => (BC.Binder.named p.1, Value.bot none (p.2.subst σ))))
      (fd.locals.map (fun p => (BC.Binder.named p.1, LLBC.Value.bot (p.2.subst ρ)))) := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hi'
    have hil : i < fd.locals.length := by simpa only [List.length_map] using hi
    simp only [List.get_eq_getElem, List.getElem_map]
    refine ⟨trivial, .botNone rfl ?_ rfl⟩
    exact htypes _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨fd.locals[i], List.mem_append_right _ (List.getElem_mem hil), rfl⟩))
  have hinput : List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2)
      (fd.inputs.zipIdx.map (fun q => (BC.Binder.named q.1.1, values q.2)))
      ((fd.inputs.zip ws).map (fun q => (BC.Binder.named q.1.1, q.2))) := by
    apply List.forall₂_of_length_eq_of_get (by simp [hlen])
    intro i hi hi'
    have hiw : i < ws.length := by simpa [hlen] using hi
    have hiv : i < ((List.range fd.inputs.length).map values).length := by simpa using hi
    have hv := hvals.get hiv hiw
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx,
      List.getElem_zip, Nat.zero_add]
    constructor
    · trivial
    · simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using hv
  have hout : ToLLBC D Δ (.bot none (fd.output.subst σ)) (.bot (fd.output.subst ρ)) :=
    .botNone rfl (htypes _ (List.mem_append_right _ (List.mem_singleton_self _))) rfl
  have houtput : List.Forall₂ (fun p q => p.1 = q.1 ∧ ToLLBC D Δ p.2 q.2)
      [(BC.Binder.named BC.outVar, Value.bot none (fd.output.subst σ))]
      [(BC.Binder.named BC.outVar, LLBC.Value.bot (fd.output.subst ρ))] :=
    .cons ⟨rfl, hout⟩ .nil
  have hall := List.rel_append (List.rel_reverse hlocal)
    (List.rel_append (List.rel_reverse hinput) houtput)
  have he := bindings_toLLBC hall
  simpa only [FunDecl.envCall, LLBC.FunDecl.envCall, List.map_append, List.map_reverse,
    List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.append_assoc] using he

end BorrowCheck.LLBCA.Call

end
