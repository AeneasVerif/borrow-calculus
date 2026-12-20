module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Frame
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.StatementRank

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Named bindings and frame delimiters, ignoring retained anonymous values. -/
def binderScope : Binder → Option (Option String)
  | .anon => none
  | .named x => some (some x)

def elementScope : EnvElem → Option (Option String)
  | .frame => some none
  | .binding b _ => binderScope b

def envScope (Ω : Env) : List (Option String) :=
  Ω.elems.filterMap elementScope

theorem scope_cons_binding (b : Binder) (v : Value) (es : List EnvElem)
    (U : Finset BC.LftConstraint) :
    envScope ⟨.binding b v :: es, U⟩ = (binderScope b).toList ++ envScope ⟨es, U⟩ := by
  cases b with
  | anon => rfl
  | named x => rfl

@[simp] theorem scope_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    envScope (Ω.withUp U) = envScope Ω := rfl

@[simp] theorem scope_consAnon (v : Value) (Ω : Env) :
    envScope (Env.consAnon v Ω) = envScope Ω := rfl

@[simp] theorem scope_pushAnon (Ω : Env) (v : Value) :
    envScope (Ω.pushAnon v) = envScope Ω := rfl

@[simp] theorem scope_consAnonList (vs : List Value) (Ω : Env) :
    envScope (Env.consAnonList vs Ω) = envScope Ω := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      change envScope (Env.consAnon v (Env.consAnonList vs Ω)) = _
      exact ih

theorem scope_update (Ω : Env) (i : Nat) (v : Value) :
    envScope (Ω.update i v) = envScope Ω := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simpa [envScope, Env.update, Env.updateElems, elementScope] using ih i
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  change envScope ⟨.binding b w :: Env.updateElems es i v, U⟩ = _
                  rw [scope_cons_binding, scope_cons_binding]
                  exact congrArg ((binderScope b).toList ++ ·) (ih i)

theorem scope_write (h : EnvWrite Ω π v Ω') : envScope Ω' = envScope Ω := by
  cases h with
  | base hlookup hwrite hupdate =>
      subst Ω'
      exact scope_update _ _ _

theorem scope_of_frames_bindings
    (hf : Ω.frames = Ω'.frames)
    (hb : Ω.bindings.map Prod.fst = Ω'.bindings.map Prod.fst) :
    envScope Ω' = envScope Ω := by
  cases Ω with
  | mk es U =>
      cases Ω' with
      | mk es' U' =>
          induction es generalizing es' with
          | nil =>
              cases es' with
              | nil => rfl
              | cons e es' => simp [Env.frames] at hf
          | cons e es ih =>
              cases es' with
              | nil => simp [Env.frames] at hf
              | cons e' es' =>
                  cases e with
                  | frame =>
                      cases e' with
                      | binding b v => simp [Env.frames] at hf
                      | frame =>
                          simp only [Env.frames_cons_frame, List.cons.injEq, true_and] at hf
                          simp only [Env.bindings_cons_frame] at hb
                          exact congrArg (none :: ·) (ih _ hf hb)
                  | binding b v =>
                      cases e' with
                      | frame => simp [Env.frames] at hf
                      | binding b' v' =>
                          simp only [Env.frames_cons_binding, List.cons.injEq, true_and] at hf
                          simp only [Env.bindings_cons_binding, List.map_cons,
                            List.cons.injEq] at hb
                          obtain ⟨rfl, hb⟩ := hb
                          rw [scope_cons_binding, scope_cons_binding, ih _ hf hb]

private theorem names_of_forall₂ {R : Value → Value → Prop}
    {bs bs' : List (Binder × Value)}
    (h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) bs bs') :
    bs.map Prod.fst = bs'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hhead htail ih => simp only [List.map_cons, hhead.1, ih]

theorem scope_subtype (h : EnvSubtype D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  exact scope_of_frames_bindings h.frames (names_of_forall₂ h.forall₂_hctx)

theorem scope_endLifetimes (h : Env.EndLifetimes D Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  exact scope_of_frames_bindings h.1 (names_of_forall₂ h.2.1)

theorem scope_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    envScope (Ω.substLifetimes σ) = envScope Ω := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simpa [envScope, Env.substLifetimes, elementScope] using
              congrArg (none :: ·) ih
          | binding b v =>
              change envScope ⟨.binding b (v.substLifetimes σ) ::
                ((⟨es, U⟩ : Env).substLifetimes σ).elems, _⟩ = _
              rw [scope_cons_binding, scope_cons_binding]
              exact congrArg ((binderScope b).toList ++ ·) ih

theorem scope_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    envScope (Ω.rename ρ) = envScope Ω := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simpa [envScope, Env.rename, elementScope] using
              congrArg (none :: ·) ih
          | binding b v =>
              change envScope ⟨.binding b (v.rename ρ) ::
                ((⟨es, U⟩ : Env).rename ρ).elems, _⟩ = _
              rw [scope_cons_binding, scope_cons_binding]
              exact congrArg ((binderScope b).toList ++ ·) ih

theorem scope_enlargeCyclicSets (h : EnlargeCyclicSets Γ Ω Ω') :
    envScope Ω' = envScope Ω :=
  EnlargeCyclicSets.lift (R := fun Ω Ω' => envScope Ω' = envScope Ω) (fun _ => rfl)
    (fun h₁ h₂ => h₂.trans h₁)
    (fun hd => by
      obtain ⟨_, _, _, _, _, hw₁, hw₂⟩ := hd.writes
      exact (scope_write hw₂).trans (scope_write hw₁)) h

theorem scope_directReorgEnd (h : DirectReorgEnd D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  cases h with
  | deadMutBorrow hr hw => exact scope_write hw
  | pinnedMutBorrowReset hr hd hw => exact scope_write hw
  | deadShrBorrow hr hw => exact scope_write hw
  | shrBorrowKeep hr hd hl hw => exact scope_write hw
  | shrBorrowKill hr hd hw => exact scope_write hw
  | shrLoan hr hd hw => exact scope_write hw
  | mutBorrowKeep hr hd hl hw => exact scope_write hw
  | mutBorrowKill hr hl hp hd ha hw₁ hs ho hv hw₂ =>
      exact (scope_write hw₂).trans (scope_write hw₁)
  | mutBorrowCyclic hr hl hd ha hw he => exact scope_write he
  | pinnedMutBorrowKill hr hl hp hd ha hw₁ hs ho hv hw₂ =>
      exact (scope_write hw₂).trans (scope_write hw₁)
  | pinnedMutBorrowCyclic hr hl hd ha hw he => exact scope_write he
  | cyclicMutBorrow hr hl hp hw₁ hs ho hv hw₂ =>
      exact (scope_write hw₂).trans (scope_write hw₁)
  | cyclicMutBorrowKeep hr hw => exact scope_write hw
  | cyclicMutLoan hr hd hw => exact scope_write hw
  | virtualMutLoan hr hd ha hs ho hv hw => exact scope_write hw
  | fakeMutLoan hr hd hw => exact scope_write hw
  | resLoanKeep hr hd hl hw | resBorrowKeep hr hd hl hw
  | cyclicResBorrowKeep hr hd hl hw | activatedResLoan hr ha hb hw
  | activatedResBorrow hr ha hb hw => exact scope_write hw
  | resBorrowActivate hr hb hd hdis hsr hos hs hvb hvbb hβ hvis hvl hvFuture hvll hw₁ hw₂ =>
      exact (scope_write hw₂).trans (scope_write hw₁)
  | resBorrowCyclic hr hb hd hvb hvbb hw hβ hvis hvl hvFuture hvll he => exact scope_write he
  | cyclicResBorrow hr hb hdis hsr hos hs hw₁ hw₂ =>
      exact (scope_write hw₂).trans (scope_write hw₁)
  | cyclicResBorrowMutReturn hr hb hd hw hs hsrc ho hsf hβ hv he =>
      exact scope_write he
  | enlargeCyclicSets he => exact scope_enlargeCyclicSets he

theorem scope_reorgEnd (h : ReorgEnd D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  induction h with
  | refl => rfl
  | tail h hd ih => exact (scope_directReorgEnd hd).trans ih

theorem scope_directReorg (h : DirectReorg D Δ Γ Ω Γ' Ω') :
    envScope Ω' = envScope Ω := by
  cases h with
  | subtype hg hs hv => exact scope_subtype hs
  | equiv h₁ h₂ he => exact congrArg envScope he
  | freshLifetime hf hg he => exact congrArg envScope he
  | addConstraint ha hb hg he => exact congrArg envScope he
  | collapseLifetimes hm he hf hfix _ _ hg hs =>
      rw [hs]
      exact scope_substLifetimes _ _
  | substLifetimes hi hf hg hs =>
      rw [← hs]
      exact scope_substLifetimes _ _
  | endLifetimes hc he hg hr hn hcy hend =>
      exact (scope_endLifetimes hend).trans (scope_reorgEnd hr)
  | freshSymbolic hf hp hq hw hg => exact scope_write hw
  | addIfThenElseTrue hp hp' hc hl hv hw hg => exact scope_write hw
  | addIfThenElseFalse hp hp' hc hl hv hw hg => exact scope_write hw
  | enlargeCyclicSets he hg => exact scope_enlargeCyclicSets he
  | fold hp hf hl hfr hc hup hw hU hΩ hΓ =>
      rw [hΩ, scope_withUp]; exact scope_write hw
  | unfold hp hd hT h1 hfr hρ hU hΓ hw hΩ =>
      rw [hΩ, scope_withUp]; exact (scope_write hw).trans (scope_rename _ _)
  | forgetMutBorrow hp hPi hγ hH hv hu hu' h0 hk hne hnd hl hfr hβ hc hup hw hU hΩ hΓ =>
      rw [hΩ, scope_withUp]; exact scope_write hw
  | renameHidden hi hΓ hx hg he => rw [he]; exact scope_rename _ _
  | endDeadShrBorrow hr hw hg => exact scope_write hw
  | pinDeadMutBorrow hr hs hw hg => exact scope_write hw

theorem scope_reorg (h : Reorg D Δ Γ Ω Γ' Ω') :
    envScope Ω' = envScope Ω := by
  induction h with
  | refl => rfl
  | tail _ hd ih => exact (scope_directReorg hd).trans ih

theorem scope_directRefine (h : DirectRefine D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  cases h with
  | physical hl hs _ _ hc hw => exact scope_write hw
  | initial hl hr hs hs' hw hc he => exact scope_write he
  | current hl hr ha hs hs' hw hc he => exact scope_write he
  | cyclic hl hr hc hp hob hinit hw => exact scope_write hw

theorem scope_refine (h : Refine D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  induction h with
  | refl he => exact congrArg envScope he
  | step hd hr ih => exact ih.trans (scope_directRefine hd)

theorem scope_rawEnvRepr (h : EnvEqModComp D Ω Ω') :
    envScope Ω' = envScope Ω := by
  induction h with
  | empty hΩ hΩ' => subst hΩ; subst hΩ'; rfl
  | frame hΩ hr hΩ' ih =>
      subst hΩ; subst hΩ'
      simpa only [envScope, Env.pushFrame, List.filterMap_cons, elementScope] using
        congrArg (List.cons none) ih
  | @binding Ω Ω' Ω₀ Ω'₀ b v v' hΩ hv hr hΩ' ih =>
      subst hΩ; subst hΩ'
      rw [scope_cons_binding, scope_cons_binding]
      exact congrArg (fun xs => (binderScope b).toList ++ xs) ih

theorem scope_rawRefine (h : RawRefine D Δ Γ Ω Ω') :
    envScope Ω' = envScope Ω := by
  induction h with
  | subtype hsub => exact scope_subtype hsub
  | eqModComp hr => exact scope_rawEnvRepr hr
  | refl he => exact congrArg envScope he
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁

def scopeTail : List (Option String) → List (Option String)
  | [] => []
  | none :: xs => xs
  | some _ :: xs => scopeTail xs

theorem scope_outFrames (Ω : Env) :
    envScope Ω.outFrames = scopeTail (envScope Ω) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              cases b with
              | anon => exact ih
              | named x => exact ih

theorem scope_pop (Ω : Env) :
    envScope Ω.popFrame = scopeTail (envScope Ω) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              cases b with
              | anon => exact ih
              | named x => exact ih

theorem scope_pop_of_entry
    (h : envScope Ω' = envScope ((FunDecl.envCall f_d σ values).pushCallFrame Ω)) :
    envScope Ω'.popFrame = envScope Ω := by
  rw [scope_pop, h, ← scope_outFrames,
    Env.outFrames_pushCallFrame _ _ (FunDecl.envCall_noFrame f_d σ values), scope_withUp]

theorem scope_chain {n : Nat} {Ωs : Nat → Env}
    (h : ∀ i < n, envScope (Ωs (i + 1)) = envScope (Ωs i)) :
    envScope (Ωs n) = envScope (Ωs 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact (h n (Nat.lt_succ_self n)).trans
        (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

private theorem scope_chain_list {n : Nat} {Ωs : List Env}
    (hlen : Ωs.length = n + 1)
    (h : ∀ i (hi : i < n), envScope Ωs[i + 1] = envScope Ωs[i]) :
    envScope Ωs[n] = envScope Ωs[0] := by
  have aux (k : Nat) (hk : k ≤ n) : envScope Ωs[k] = envScope Ωs[0] := by
    induction k with
    | zero => rfl
    | succ k ih => exact (h k (by omega)).trans (ih (by omega))
  exact aux n le_rfl

theorem scope_op (h : EvalOp D Δ Γ Ω op v Ω') : envScope Ω' = envScope Ω := by
  induction h with
  | move hop hp hm hc hw => exact scope_write hw
  | copy hop hp hc he => exact congrArg envScope he
  | lit hop hv he => exact congrArg envScope he
  | literalValue hop hv he => exact congrArg envScope he
  | tuple hop hv hlen hstart hend hvs hsteps ih =>
      have hs := scope_chain_list hlen (fun i hi => by simpa using ih i hi)
      simpa only [hstart, hend] using hs
  | cons hop hv hlen hstart hd hn ht htw hσ hlf hc hvs hsteps hend ih =>
      have hs := scope_chain_list hlen (fun i hi => by simpa using ih i hi)
      simpa only [hstart, hend] using hs

theorem scope_operands {ops : List BC.Operand} {Ωs : Nat → Env}
    {values : Nat → Value} {m : Nat} (hlen : m = ops.length)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ
        (Env.consAnonList ((List.range k).map values).reverse (Ωs k))
        op (values k)
        (Env.consAnonList ((List.range k).map values).reverse (Ωs (k + 1)))) :
    envScope (Ωs m) = envScope (Ωs 0) := by
  apply scope_chain
  intro k hk
  have hkl : k < ops.length := by omega
  simpa using scope_op (hops k hk ops[k] (List.getElem?_eq_getElem hkl))

theorem scope_rv (h : EvalRv D Δ Γ Ω rv v Ω') : envScope Ω' = envScope Ω := by
  cases h with
  | op he hop => exact scope_op hop
  | mutBorrow he hp hc hv hb hg hf hw ho => exact scope_write hw
  | resBorrow he hp hf ha hb hab hpc hpf hlp hlf hw hv => exact scope_write hw
  | shrBorrowFresh he hp hb hg hs hv hf hw ho => exact scope_write hw
  | shrBorrowBorrow he hc hp hr hl hg hpe hs hv hf hw ho =>
      exact (scope_write hw).trans (scope_enlargeCyclicSets hc)
  | shrBorrowLoan he hc hp hl hg hpe hs hv hf hw ho =>
      exact (scope_write hw).trans (scope_enlargeCyclicSets hc)
  | boolNot he hop ht hv => exact scope_op hop
  | binOpArith he h₁ ht₁ h₂ ht₂ hab hv => exact (scope_op h₂).trans (scope_op h₁)
  | binOpCmp he h₁ ht₁ h₂ ht₂ hv => exact (scope_op h₂).trans (scope_op h₁)
  | binOpBoolCmp he h₁ ht₁ h₂ ht₂ hv => exact (scope_op h₂).trans (scope_op h₁)
  | intNot he hop ht hv => exact scope_op hop
  | intNeg he hop ht hs hv => exact scope_op hop
  | binOpBit he h₁ ht₁ h₂ ht₂ hv => exact (scope_op h₂).trans (scope_op h₁)
  | binOpBoolBit he h₁ ht₁ h₂ ht₂ hv => exact (scope_op h₂).trans (scope_op h₁)
  | binOpShift he h₁ ht₁ h₂ ht₂ hv => exact (scope_op h₂).trans (scope_op h₁)
  | intCast he hop ht hv => exact scope_op hop
  | boolCast he hop ht hv => exact scope_op hop
  | new he hop hv => exact scope_op hop
  | fnPtr =>
    rename_i hΩ
    rw [hΩ]

private theorem state_of_lift {o : Outcome} (h : o.lift = some (.state r Γ Ω)) :
    ∃ r', o = .state r' Γ Ω := by
  cases o with
  | abort => cases h
  | outOfFuel => cases h
  | state r' Γ' Ω' =>
      cases r' with
      | unit => cases h
      | «return» =>
          cases h
          exact ⟨.return, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              cases h
              exact ⟨.break 0, rfl⟩
          | succ n =>
              cases h
              exact ⟨.break (n + 1), rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases h
          | succ n =>
              cases h
              exact ⟨.continue (n + 1), rfl⟩

theorem scope_expand {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (h : Env.Expand s b Ω Ω') :
    envScope Ω' = envScope Ω := by
  cases Ω with
  | mk es U =>
      cases Ω' with
      | mk es' U' =>
          have h1 := h.1
          clear h
          simp only at h1
          induction h1 with
          | nil => rfl
          | cons he _ ih =>
              rcases he with ⟨rfl, rfl⟩ | ⟨binder, v, v', rfl, rfl, _⟩
              · simpa [envScope, elementScope] using congrArg (none :: ·) ih
              · rw [scope_cons_binding, scope_cons_binding]
                exact congrArg ((binderScope binder).toList ++ ·) ih

mutual

/-- Evaluation preserves every named binder and frame delimiter, not merely the
current frame's names. This includes calls whose popped values remain anonymous. -/
theorem scope_stmt (h : EvalStmt D Δ Γ Ω n s o)
    (hout : o = .state r Γ' Ω') : envScope Ω' = envScope Ω := by
  cases h with
  | abort hs ho => simp [ho] at hout
  | nop hs ho =>
      rw [ho] at hout
      cases hout
      rfl
  | «return» hs ho =>
      rw [ho] at hout
      cases hout
      rfl
  | «break» hs ho =>
      rw [ho] at hout
      cases hout
      rfl
  | «continue» hs ho =>
      rw [ho] at hout
      cases hout
      rfl
  | assign hs hrv hp hf hover hc hw he ho =>
      rw [ho] at hout
      cases hout
      rw [he, scope_pushAnon]
      exact (scope_write hw).trans (scope_rv hrv)
  | assignAbort hs hrv ho => simp [ho] at hout
  | free hs hp hf hc hover hw he ho =>
      rw [ho] at hout
      cases hout
      rw [he, scope_pushAnon]
      exact scope_write hw
  | switchBranch hs hop hb heval =>
      exact scope_block heval hout
  | switchFallback hs hop hb heval =>
      exact scope_block heval hout
  | switchSymbolic hs hdom htrue hfalse hbc hp hexp heval =>
      split at heval
      case isTrue hc =>
          exact (scope_block heval hout).trans (scope_expand hexp)
      case isFalse hc =>
          exact (scope_block heval hout).trans (scope_expand hexp)
  | @«match» _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ηs _ _ _ _ _ _ _ _ hs hp hb hη hfr hρ hU hΓ hnil hwrite hr
      heval =>
      refine (scope_block heval hout).trans ((scope_rawRefine hr).trans ?_)
      by_cases hη' : ηs = []
      · rw [hnil hη']
      · obtain ⟨Ω_w, hw, rfl⟩ := hwrite hη'
        exact (scope_write hw).trans (scope_rename _ _)
  | matchVariants hs hp hb hr heval =>
      exact (scope_block heval hout).trans (scope_rawRefine hr)
  | loopOutOfFuel hs hn ho => simp [ho] at hout
  | loopContinue hs hn hg ht hv hb heval =>
      exact (scope_stmt heval hout).trans
        ((scope_block hb rfl).trans (scope_subtype ht))
  | loopExit hs hn hg ht hv hb hl =>
      obtain ⟨r', he⟩ := state_of_lift (hl.trans (congrArg some hout))
      exact (scope_block hb he).trans (scope_subtype ht)
  | callOutOfFuel hs hn ho => simp [ho] at hout
  | callBodyReturn hs hn hd hal htl hwargs hm hi hσ hsl hst hzero hops hinputs hf hg ht he hb
      hΓlive hΓfrz hΓle hΓout hp hoSub hwout hover hmove hdrop hpop hpDest hcDest hfDest hoverDest
      hwDest hfinal ho =>
      rw [ho] at hout
      cases hout
      have hbefore := (scope_op hmove).trans
        ((scope_write hwout).trans ((scope_block hb rfl).trans (scope_subtype ht)))
      have hpopScope := scope_pop_of_entry hbefore
      have hargsScope := scope_operands hm hops
      rw [hfinal, scope_pushAnon]
      exact (scope_write hwDest).trans
        ((congrArg envScope hpop).trans
          (hpopScope.trans (hargsScope.trans (congrArg envScope hzero))))
  | callBodyStop hs hn hd hal htl hwargs hm hi hσ hsl hst hz hops hinputs hf hg ht he hb hstop =>
      rcases hstop with ha | hf
      · simp [hout, Outcome.isAbort] at ha
      · simp [hout, Outcome.isOutOfFuel] at hf
  | callPtrOutOfFuel hs hn ho => simp [ho] at hout
  | callPtrBodyReturn hs hn hr₀ hop hγ hd hm hi htl hσ hσl hσt hops hinputs hwfσ hcons hf hg
      ht he hb hΓlive hΓfrz hΓle hΓout hp hoSub hwout hover hmove hdrop hpop hpDest hcDest hfDest
      hoverDest hwDest hfinal hr₁ ho =>
      rw [ho] at hout
      cases hout
      have hbefore := (scope_op hmove).trans
        ((scope_write hwout).trans ((scope_block hb rfl).trans (scope_subtype ht)))
      have hpopScope := scope_pop_of_entry hbefore
      have hargsScope := scope_operands hm hops
      refine (scope_reorg hr₁).trans ?_
      rw [hfinal, scope_pushAnon]
      exact (scope_write hwDest).trans
        ((congrArg envScope hpop).trans
          (hpopScope.trans (hargsScope.trans ((scope_op hop).trans (scope_reorg hr₀)))))
  | callPtrBodyStop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstop =>
      rcases hstop with ha | hf
      · simp [hout, Outcome.isAbort] at ha
      · simp [hout, Outcome.isOutOfFuel] at hf
termination_by (n, BC.Statement.rank s)
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

theorem scope_block (h : EvalBlock D Δ Γ Ω n b o)
    (hout : o = .state r Γ' Ω') : envScope Ω' = envScope Ω := by
  cases h with
  | empty hb hr ho =>
      rw [ho] at hout
      cases hout
      exact scope_reorg hr
  | seqContinue hb hr hs heval =>
      exact (scope_block heval hout).trans
        ((scope_stmt hs rfl).trans (scope_reorg hr))
  | seqExit hb hr hs hunit =>
      exact (scope_stmt hs hout).trans (scope_reorg hr)
termination_by (n, BC.Statement.blockRank b)
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

end

end BorrowCheck.LLBCA.Call

end
