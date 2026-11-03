module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupRunFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteSame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem dead_valid_none {Γ : BC.LftCtx} {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (hv : BC.LftLiveOpt Γ α) : α = none := by
  cases α with
  | none => rfl
  | some a => exact (hd.not_live hv).elim

private theorem retarget_valid {Γ : BC.LftCtx} {α : Option Lifetime}
    (hv : BC.LftLiveOpt Γ α) : Γ.endLft α = α := by
  classical
  show (if BC.LftDead Γ α then none else α) = α
  split
  · exact (dead_valid_none ‹BC.LftDead Γ α› hv).symm
  · rfl

/-- Updating one binding along a binding transport is a frame transport. -/
theorem update_frameTransport {Ω : Env} {i : Nat} {b : Binder} {root out : Value}
    (hg : Ω.bindings[i]? = some (b, root)) (hrel : BindingTransport (b, root) (b, out)) :
    FrameTransport Ω (Ω.update i out) := by
  refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
  rw [Env.bindings_update _ _ _ hg]
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro j hj hj'
  simp only [List.get_eq_getElem]
  by_cases hpos : j = i
  · subst j
    simp only [List.getElem_set_self]
    rw [(List.getElem?_eq_some_iff.mp hg).2]
    exact hrel
  · rw [List.getElem_set_ne (Ne.symm hpos)]
    exact BindingTransport.refl _

private theorem outer_mem_of_get {Ω : Env} {i : Nat} {p : Binder × Value}
    (hg : Ω.bindings[i]? = some p) (hcur : ¬ i < Ω.curFrame.bindings.length) :
    p ∈ Ω.outFrames.bindings := by
  rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hg
  rw [Ω.outFrames_bindings]
  exact List.mem_of_getElem? hg

/-- **A write at a framing-rule write position transports the outer frames**: it is in the
    current frame, in an outer anonymous binding, or below an unkept child of a kept path of
    an outer named binding, which keeps the BC view, the initial-lifetime checks and the kept
    heads of that binding. -/
theorem framingWrite_frameTransport {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hpos : Env.FramingWritePos Ω π) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  by_cases hcur : π.pos < Ω.curFrame.bindings.length
  · exact FrameTransport.of_outFrames_eq (write_outFrames_current hcur hw)
  · rcases hpos with h | ⟨b, root, hget, hb⟩
    · exact absurd h hcur
    · cases hw with
      | @base root' out hlook hwr hΩ =>
          subst hΩ
          have hlook' : Ω.lookup π.pos = some root := by
            simp only [Env.lookup, hget, Option.map_some]
          rw [hlook'] at hlook
          injection hlook with hroot
          subst root'
          refine (update_frameTransport (out := out) hget ⟨rfl, fun x hx => ?_⟩).outFrames
          rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
          · rw [hanon] at hx
            cases hx
          · rw [hP] at hwr
            exact ⟨Value.toBC_write_keptPath_unkept hk hu hwr,
              ⟨fun F X => ⟨fun h => Value.InitsFrozen.write_keptPath_unkept hk hu h hwr,
                fun h => Value.InitsKept.write_keptPath_unkept hk hu h hwr⟩,
               fun S h => h.write_unkept hk.read hu hwr⟩⟩

private theorem foldl_lifetimes_of_mem {vs : List Value} {v : Value} (hv : v ∈ vs) :
    v.toBC.lifetimes ⊆ (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  fun _ hx => BC.Values.mem_foldl_lifetimes_iff.mpr
    (Or.inr ⟨v.toBC, List.mem_map.mpr ⟨v, hv, rfl⟩, hx⟩)

private theorem map_toBC_set {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (heq : new.toBC = old.toBC) :
    (vs.set i new).map Value.toBC = vs.map Value.toBC := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.getElem_map, List.getElem_set]
  split
  · subst j
    rw [heq, (List.getElem?_eq_some_iff.mp hget).2]
  · rfl

/-- **A write keeps the BC view of the root when the overwritten node, if seen by the root's
    BC view, keeps its own.** The hypothesis is only used when every lifetime of the
    overwritten node's BC view is a lifetime of the root's. -/
theorem _root_.BorrowCheck.LLBCA.Write.toBC_congr_of_visible {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : old.toBC.lifetimes ⊆ source.toBC.lifetimes → new.toBC = old.toBC) :
    target.toBC = source.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq (subset_refl _)
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
        intro x hx
        simpa only [Value.toBC, BC.Value.lifetimes] using hx)))
      simp only [Value.toBC, hb]
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
        intro x hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hx)))
      simp only [Value.toBC, hb]
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
        intro x hx
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hx)))
      simp only [Value.toBC, hb]
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      cases b with
      | true =>
          have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
            intro x hx
            simp only [Value.toBC, ↓reduceIte, BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl hx)))
          simp only [Value.toBC, hb]
      | false =>
          have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
            intro x hx
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.lifetimes,
              Finset.mem_union]
            exact Or.inr hx)))
          simp only [Value.toBC, hb]
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false =>
          have hb := ih (hread.after_child rfl) (fun h => heq (by simpa only [Value.toBC] using h))
          simpa only [Value.toBC] using hb
      | true =>
          have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
            intro x hx
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr hx)))
          simp only [Value.toBC, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true =>
          have hb := ih (hread.after_child rfl) (fun h => heq (h.trans (by
            intro x hx
            simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (Or.inr hx)))))
          simp only [Value.toBC, hb]
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | @fieldTuple source new target inner inner' vs i P Q hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
        (fun h => heq (h.trans (by
          simp only [Value.toBC, BC.Value.lifetimes]
          exact foldl_lifetimes_of_mem (List.mem_of_getElem? hget))))
      simp only [Value.toBC, map_toBC_set hget hb]
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some αs => simp only [Value.toBC]
      | true =>
          have hb := ih (hread.after_child (by simpa [Value.childAt] using hget))
            (fun h => heq (h.trans (by
              simp only [Value.toBC, BC.Value.lifetimes]
              exact foldl_lifetimes_of_mem (List.mem_of_getElem? hget))))
          simp only [Value.toBC, map_toBC_set hget hb]

/-- **An in-place rewrite of a node**, in any frame, transports the outer frames when it keeps
    the initial-lifetime checks and kept heads of the node and, if the node is seen by the BC
    view of an outer named binding (whose lifetimes are frozen by the framing rule), its BC
    view. -/
theorem outer_node_frameTransport {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hview : Env.OuterFramesViewFrozen Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω')
    (hbc : old.toBC.lifetimes ⊆ Γ.frozen → new.toBC = old.toBC)
    (hin : InitsTransport old new) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  by_cases hcur : π.pos < Ω.curFrame.bindings.length
  · exact FrameTransport.of_outFrames_eq (write_outFrames_current hcur hw)
  · cases hw with
    | @base root out hl hwr hΩ =>
        subst hΩ
        cases hr with
        | @base root' hl' hrd =>
            have hroot := Option.some.inj (hl'.symm.trans hl)
            subst root'
            obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
            change w₀ = root at heq
            subst w₀
            refine (update_frameTransport (out := out) hg ⟨rfl, fun x hx => ?_⟩).outFrames
            subst hx
            have hsub := (hview x root (outer_mem_of_get hg hcur)).1
            exact ⟨Write.toBC_congr_of_visible hwr hrd (fun h => hbc (h.trans hsub)),
              ⟨fun F X => ⟨fun h => h.write_node hrd hwr fun h' => (hin.inits F _).1 h',
                fun h => h.write_node hrd hwr fun h' => (hin.inits F _).2 h'⟩,
              fun S h => h.write_node hrd hwr fun h' => hin.heads S h'⟩⟩

/-- A node rewritten in place with the same children, the same unkept edges and fewer head
    lifetimes keeps every bound on the kept heads. -/
theorem _root_.BorrowCheck.LLBCA.Value.KeptHeadsIn.of_sameChildren {S : Set Lifetime} {ov nv : Value}
    (h : ov.KeptHeadsIn S) (hhead : ∀ x ∈ nv.headLifetimes, x ∈ ov.headLifetimes)
    (hedge : nv.unkeptEdge = ov.unkeptEdge) (hch : ∀ e, nv.childAt e = ov.childAt e) :
    nv.KeptHeadsIn S := by
  refine Value.KeptHeadsIn.of_children (v := ov)
    (fun x hx => h [] ov (.base rfl rfl) x (hhead x hx)) hedge ?_
  intro e c' hc' _
  refine ⟨c', (hch e) ▸ hc', fun hk P w hk' => ?_⟩
  exact h (e :: P) w (by simpa using hk.append hk')

/-- A lifetime of the BC view that is frozen survives the killing (`NoOutliveFrozen`). -/
private theorem frozen_not_dead {Γ : LftCtx} {Alpha : Finset Lifetime} {a : Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (ha : a ∈ Γ.frozen)
    (hd : BC.LftDead (Γ.killSet Alpha) (some a)) : False :=
  hd.not_live (hgroup.frozen_live ha)

/-- `endLft` fixes an optional lifetime that is frozen when present. -/
private theorem endLft_frozen {Γ : LftCtx} {Alpha : Finset Lifetime} {α : Option Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (h : ∀ a, α = some a → a ∈ Γ.frozen) :
    (Γ.killSet Alpha).endLft α = α := by
  cases α with
  | none => exact retarget_valid trivial
  | some a => exact retarget_valid (hgroup.frozen_live (h a rfl))

private theorem inits_of_node {ov nv : Value}
    (hf : ∀ F X, ov.InitsFrozen F X → nv.InitsFrozen F X)
    (hk : ∀ F X, ov.InitsKept F X → nv.InitsKept F X)
    (hhead : ∀ x ∈ nv.headLifetimes, x ∈ ov.headLifetimes)
    (hedge : nv.unkeptEdge = ov.unkeptEdge) (hch : ∀ e, nv.childAt e = ov.childAt e) :
    InitsTransport ov nv :=
  ⟨fun F X => ⟨hf F X, hk F X⟩, fun _ h => Value.KeptHeadsIn.of_sameChildren h hhead hedge hch⟩

/-- Two writes at places holding targets whose `inits_kept` clause checks a dying lifetime (a
    give-back, the activation of a reservation) transport the outer frames: both places are
    framing-rule write positions. -/
private theorem dying₂_frameTransport {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {π₁ π₂ : Path} {w₁ w₂ n₁ n₂ : Value} {a₁ a₂ : Lifetime}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hhk : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η)
    (hkept : Env.OuterFramesInitsKept Γ Ω) (hhw : Env.HiddenListsWf Γ Ω)
    (hr₁ : EnvRead Ω π₁ w₁) (hc₁ : ∀ Y, w₁.InitsKept Γ.toLftCtx Y → a₁ ∈ Γ.frozen ∪ Y)
    (hd₁ : ¬ BC.LftLive (Γ.killSet Alpha) a₁)
    (hW₁ : EnvWrite Ω π₁ n₁ Ω₁) (hn₁ : n₁.hiddenLists = ∅)
    (hr₂ : EnvRead Ω₁ π₂ w₂) (hc₂ : ∀ Y, w₂.InitsKept Γ.toLftCtx Y → a₂ ∈ Γ.frozen ∪ Y)
    (hd₂ : ¬ BC.LftLive (Γ.killSet Alpha) a₂)
    (hW₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) :
    FrameTransport Ω.outFrames Ω₂.outFrames := by
  have hpos₁ : Env.FramingWritePos Ω π₁ :=
    Env.framingWritePos_of_dying hgroup hhk hkept hhw hr₁ hc₁ hd₁
  have hkept₁ : Env.OuterFramesInitsKept Γ Ω₁ :=
    hkept.envWrite_framing hW₁ (by rw [hn₁]; exact Finset.empty_subset _) hpos₁
  have hhw₁ : Env.HiddenListsWf Γ Ω₁ := ⟨hhw.1, hhw.2.write_empty hW₁ hn₁⟩
  have hpos₂ : Env.FramingWritePos Ω₁ π₂ :=
    Env.framingWritePos_of_dying hgroup hhk hkept₁ hhw₁ hr₂ hc₂ hd₂
  exact (framingWrite_frameTransport hW₁ hpos₁).trans (framingWrite_frameTransport hW₂ hpos₂)

/-- **Runtime cleanup transports the outer frames** (one step of Reorg-EndLifetimes' cleanup,
    from the invariant at its source). A give-back or the resolution of a reservation writes
    at framing-rule write positions (the dying target is off the kept paths of the outer named
    bindings, or the place of a cycle target); every other rule rewrites a node in place, with
    the same initial-lifetime checks and kept heads, and drops to `∅` only a dead lifetime,
    which the BC view of an outer named binding cannot contain (its lifetimes are frozen). -/
theorem directReorgEnd_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (h : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  have hwf := hinv.wellFormed
  have hview := hinv.outerView
  have hgroup := hinv.group
  cases h with
  | @deadMutBorrow π α τ_p_0 τ_p τ_c_0 τ_c hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .deadMutBorrow rfl) (fun _ _ _ => .deadMutBorrow rfl)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hlocal.2.1).elim
  | @deadShrBorrow π α τ₀ τ hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .deadShrBorrow rfl) (fun _ _ _ => .deadShrBorrow rfl)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hlocal.1).elim
  | @shrBorrowKeep π ℓ α₀ τ₀ α τ hr hd hl hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .shrBorrow rfl (Or.inl rfl)) (fun _ _ _ => .shrBorrow rfl)
          (fun x hx => by simpa [Value.headLifetimes] using hx)
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | @shrBorrowKill π ℓ α₀ τ₀ α τ hr hd hw =>
      have hαd : BC.LftDead (Γ.killSet Alpha) α :=
        .leDead hd (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).1
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .deadShrBorrow rfl) (fun _ _ _ => .deadShrBorrow rfl)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => simp [Value.toBC]
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hαd).elim
  | @shrLoan π vis ℓ α v hr hd hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ h => .shrLoan rfl h.shrLoan_inv)
          (fun _ _ h => .shrLoan rfl h.shrLoan_inv)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases α with
          | none => rfl
          | some a =>
              exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
                BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | @mutBorrowKeep π ℓ α₀ α τ_p_0 τ_p v_c hr hd hl hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ h => by
            obtain ⟨hα, hc⟩ := h.mutBorrow_inv
            refine .mutBorrow rfl ?_ hc
            rcases hα with hf | ⟨-, hx⟩
            · exact Or.inl hf
            · exact Or.inr ⟨rfl, hx⟩)
          (fun _ _ h => .mutBorrow rfl h.mutBorrow_inv.1 h.mutBorrow_inv.2)
          (fun x hx => by simpa [Value.headLifetimes] using hx)
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | mutBorrowKill hb hl hdisj hd hstatus hwb hs hos hseq hwl =>
      exact dying₂_frameTransport hgroup hinv.hiddenKillLive hinv.outerKept
        hinv.hiddenListsWf hb (fun _ hY => hY.mutBorrow_inv.1) hd.not_live hwb
        (Value.hiddenLists_eq_empty_of_leaf
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he))
        ((hwb.read_disjoint hdisj).mpr hl) (fun _ hY => hY.mutLoan_inv) hd.not_live hwl
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      exact framingWrite_frameTransport hw (Env.framingWritePos_of_dying hgroup
        hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
        (fun _ hY => hY.virtualMutLoan_inv.1) hd.not_live)
  | @fakeMutLoan π α v hr hd hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ h => .fakeMutLoan rfl h.fakeMutLoan_inv)
          (fun _ _ h => .fakeMutLoan rfl h.fakeMutLoan_inv)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | @cyclicMutBorrowKeep π ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .cyclicMutBorrow rfl) (fun _ _ _ => .cyclicMutBorrow rfl)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases α with
      | none => rfl
      | some a =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hlocal.2.1).elim
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr hd hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .cyclicMutLoan rfl) (fun _ _ _ => .cyclicMutLoan rfl)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases α with
          | none => rfl
          | some a =>
              exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
                BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | mutBorrowCyclic hb hl hd hstatus hw hwb =>
      exact framingWrite_frameTransport hwb (Env.framingWritePos_of_dying hgroup
        hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hb
        (fun _ hY => hY.mutBorrow_inv.1) hd.not_live)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hwb hs hos hseq hwl =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
      have h₁ : FrameTransport Ω.outFrames Ω₁.outFrames := by
        refine outer_node_frameTransport hview hb hwb (fun hsub => ?_)
          ⟨fun _ _ => ⟨fun _ => .deadMutBorrow rfl, fun _ => .deadMutBorrow rfl⟩,
            fun _ _ => Value.KeptHeadsIn.of_leaf
              (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
              (fun x hx => by simp [Value.headLifetimes] at hx)⟩
        cases β with
        | none => simp [Value.toBC]
        | some a =>
            exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
              BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hlocal.2.1).elim
      have hcyc₁ : Env.OuterCycleTargetsUnkept Ω₁ :=
        hinv.outerCycleTargetsUnkept.envWrite_node hb hwb (fun _ =>
          Value.KeptTargetsFree.of_leaf (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by simp))
      have hl₁ := (hwb.read_disjoint hdisj).mpr hl
      exact h₁.trans (framingWrite_frameTransport hwl (hcyc₁.framingWritePos hl₁ (by simp)))
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd hl hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ h => .resBorrow rfl h.resBorrow_inv.1 h.resBorrow_inv.2)
          (fun _ _ h => .resBorrow rfl h.resBorrow_inv.1 h.resBorrow_inv.2)
          (fun x hx => by simpa [Value.headLifetimes] using hx)
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases β with
      | none => rfl
      | some b =>
          cases res with
          | true =>
              exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
                BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
          | false =>
              exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
                BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | resBorrowActivate hl hb hd hdisj _ _ hseq hnb hnbb hβ hvis hnl hnFuture hnll hwl hwb =>
      subst hnb hnbb hβ hvis hnl hnFuture hnll
      exact dying₂_frameTransport hgroup hinv.hiddenKillLive hinv.outerKept
        hinv.hiddenListsWf hl (fun _ hY => hY.resLoan_inv.1) hd.not_live hwl
        (Value.activationLoan_hiddenLists _ _ _ _ _ _ _ _ _ _ _)
        ((hwl.read_disjoint hdisj).mpr hb) (fun _ hY => hY.resBorrow_inv.1) hd.not_live hwb
  | resBorrowCyclic hl hb hd hnb hnbb hcut hβ hvis hnl hnFuture hnll hw =>
      exact framingWrite_frameTransport hw (Env.framingWritePos_of_dying hgroup
        hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hl
        (fun _ hY => hY.resLoan_inv.1) hd.not_live)
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hwl hwb =>
      have h₁ : FrameTransport Ω.outFrames Ω₁.outFrames := by
        refine outer_node_frameTransport hview hl hwl (fun _ => ?_)
          ⟨fun _ _ => ⟨fun h => .mutLoan rfl h.cyclicResLoan_inv,
              fun h => .mutLoan rfl h.cyclicResLoan_inv⟩,
            fun _ h => Value.KeptHeadsIn.of_leaf
              (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
              (fun x hx => h [] _ (.base rfl rfl) x (by simpa [Value.headLifetimes] using hx))⟩
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC]
      have hcyc₁ : Env.OuterCycleTargetsUnkept Ω₁ :=
        hinv.outerCycleTargetsUnkept.envWrite_node hl hwl (fun _ =>
          Value.KeptTargetsFree.of_leaf (fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by simp))
      have hb₁ := (hwl.read_disjoint hdisj).mpr hb
      exact h₁.trans (framingWrite_frameTransport hwb (hcyc₁.framingWritePos hb₁ (by simp)))
  | cyclicResBorrowMutReturn hl hb hd hcut hseqp hs hos hseqf hβ hvf hw =>
      exact framingWrite_frameTransport hw (Env.framingWritePos_of_dying hgroup
        hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hl
        (fun _ hY => hY.cyclicResLoan_inv) hd.not_live)
  | @cyclicResBorrowKeep π ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hr hd hl hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .cyclicResBorrow rfl) (fun _ _ _ => .cyclicResBorrow rfl)
          (fun x hx => by simpa [Value.headLifetimes] using hx)
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases β with
      | none => rfl
      | some b =>
          exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
            BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .activatedResBorrow rfl)
          (fun _ _ h => .activatedResBorrow rfl h.activatedResBorrow_inv)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      rw [endLft_frozen hgroup (fun a ha => hsub (by subst ha; simp [Value.toBC,
          BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])),
        endLft_frozen hgroup (fun a ha => hsub (by subst ha; simp [Value.toBC,
          BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))]
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ h => .resLoan rfl h.resLoan_inv.1 h.resLoan_inv.2.1
            h.resLoan_inv.2.2)
          (fun _ _ h => .resLoan rfl h.resLoan_inv.1 h.resLoan_inv.2.1 h.resLoan_inv.2.2)
          (fun x hx => by simpa [Value.headLifetimes] using hx)
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.toBC]
          | true => simp [Value.toBC]
      | true =>
          cases α with
          | none => rfl
          | some a =>
              exact (frozen_not_dead hgroup (hsub (by simp [Value.toBC, BC.Value.lifetimes,
                BC.LftVar.freeLifetimes, BC.LftVar.toFree?])) hd).elim
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine outer_node_frameTransport hview hr hw (fun hsub => ?_)
        (inits_of_node (fun _ _ _ => .activatedResLoan rfl)
          (fun _ _ h => .activatedResLoan rfl h.activatedResLoan_inv)
          (by simp [Value.headLifetimes])
          (by funext e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      rw [endLft_frozen hgroup (fun a ha => hsub (by subst ha; simp [Value.toBC,
          BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])),
        endLft_frozen hgroup (fun a ha => hsub (by subst ha; simp [Value.toBC,
          BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))]
  | enlargeCyclicSets he =>
      exact (enlargeCyclicSets_frameTransport he).outFrames

/-- `directReorgEnd_frameTransport` along a checked cleanup trace. -/
theorem checked_cleanup_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  induction h with
  | refl => exact FrameTransport.refl _
  | tail _ hlast ih =>
      obtain ⟨-, -, hstep, Γ₀, Alpha, Ω_r, hΓ, hinv⟩ := hlast
      subst hΓ
      exact ih.trans (directReorgEnd_frameTransport hinv hstep)

theorem batch_outFrames (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).outFrames = Ω.outFrames.endHardShrBorrows Γ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

private theorem values_endHardShrBorrows_toBC {Ξ : BC.LftCtx} :
    ∀ (vs : List Value), (∀ i (hi : i < vs.length), (vs[i].endHardShrBorrows Ξ).toBC = vs[i].toBC) →
      (Values.endHardShrBorrows Ξ vs).map Value.toBC = vs.map Value.toBC
  | [], _ => rfl
  | v :: vs, h => by
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simp only [Values.endHardShrBorrows, List.map_cons]
      rw [h0, values_endHardShrBorrows_toBC vs (fun i hi => by
        have hs := h (i + 1) (by simpa using hi)
        simpa only [List.getElem_cons_succ] using hs)]

/-- **Ending the hard shared borrows keeps the BC view of a value whose initial lifetimes are
    frozen (`inits_frozen`) in a context whose frozen lifetimes stay alive**: a shared borrow that
    BC sees and whose initial lifetime dies has `α^? = ∅`, so its BC view is unchanged. -/
theorem _root_.BorrowCheck.LLBCA.Value.InitsFrozen.toBC_endHardShrBorrows {F Ξ : BC.LftCtx} {X : Finset Lifetime}
    {v : Value} (h : v.InitsFrozen F X) (hF : ∀ a ∈ F.frozen, BC.LftLive Ξ a) :
    (v.endHardShrBorrows Ξ).toBC = v.toBC := by
  induction h with
  | lit hv => subst hv; simp [Value.endHardShrBorrows]
  | var hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | @bot _ v? _ hv =>
      subst hv
      cases v? with
      | none => simp [Value.endHardShrBorrows, Value.toBC]
      | some w => simp [Value.endHardShrBorrows, Value.toBC]
  | fnPtr hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | deadMutBorrow hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | deadShrBorrow hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | cyclicMutLoan hv => subst hv; simp [Value.endHardShrBorrows]
  | cyclicMutBorrow hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | cyclicResBorrow hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | activatedResBorrow hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | activatedResLoan hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | @adtFolded _ T n αs? τs υs ηs τ_h_0? hv =>
      subst hv
      cases αs? with
      | none => simp [Value.endHardShrBorrows, Value.toBC]
      | some αs => simp [Value.endHardShrBorrows, Value.toBC]
  | @tuple _ vs hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Value.toBC]
      rw [values_endHardShrBorrows_toBC vs ih]
  | @adt _ T n αs? τs υs ηs τ_h_0? hv _ ih =>
      subst hv
      simp only [Value.endHardShrBorrows, Value.toBC]
      rw [values_endHardShrBorrows_toBC υs ih]
  | box hv _ ih => subst hv; simp only [Value.endHardShrBorrows, Value.toBC, ih]
  | fakeMutLoan hv _ ih => subst hv; simp only [Value.endHardShrBorrows, Value.toBC, ih]
  | @shrLoan _ v₀ vis _ _ hv _ ih =>
      subst hv
      cases vis with
      | false => simpa only [Value.endHardShrBorrows, Value.toBC] using ih
      | true => simp only [Value.endHardShrBorrows, Value.toBC, ih]
  | @ifThenElse _ v₀ s b _ _ hv _ ih =>
      subst hv
      cases b with
      | false => simp only [Value.endHardShrBorrows, Value.toBC, ih]
      | true => simp only [Value.endHardShrBorrows, Value.toBC, ih]
  | mutBorrow hv _ _ ih => subst hv; simp only [Value.endHardShrBorrows, Value.toBC, ih]
  | @shrBorrow _ ℓ α₀ τ₀ α τ hv hα =>
      subst hv
      simp only [Value.endHardShrBorrows]
      split
      · rename_i hd
        rcases hα with rfl | hf
        · simp [Value.toBC]
        · exact (hd (hF α₀ hf)).elim
      · rfl
  | mutLoan hv => subst hv; simp [Value.endHardShrBorrows]
  | virtualMutLoan hv => subst hv; simp [Value.endHardShrBorrows, Value.toBC]
  | resBorrow hv => subst hv; simp [Value.endHardShrBorrows]
  | @resLoan _ v_c res vis _ _ _ _ _ _ _ _ hv _ _ hc ih =>
      subst hv
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.endHardShrBorrows, Value.toBC]
          | true => simp [Value.endHardShrBorrows, Value.toBC]
      | true => simp only [Value.endHardShrBorrows, Value.toBC, ih rfl]
  | @cyclicResLoan _ _ vis _ _ _ _ _ _ hv =>
      subst hv
      cases vis with
      | false => simp [Value.endHardShrBorrows, Value.toBC]
      | true => simp [Value.endHardShrBorrows, Value.toBC]

private theorem headLifetimes_endHardShrBorrows {Ξ : BC.LftCtx} (w : Value) :
    ∀ x ∈ (w.endHardShrBorrows Ξ).headLifetimes, x ∈ w.headLifetimes := by
  intro x hx
  cases w with
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.endHardShrBorrows] at hx
      split at hx
      · simp [Value.headLifetimes] at hx
      · exact hx
  | bot v? τ =>
      cases v? with
      | none => simp [Value.endHardShrBorrows, Value.headLifetimes] at hx
      | some u => simp [Value.endHardShrBorrows, Value.headLifetimes] at hx
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse =>
      revert hx
      simp [Value.endHardShrBorrows, Value.headLifetimes]

/-- `Read.endHardShrBorrows`, through the public `EnvRead.endHardShrBorrows` on a one-binding
    environment. -/
private theorem read_endHardShrBorrows {Ξ : BC.LftCtx} {v r : Value} {Q : PathElems}
    (h : Read v Q r) : Read (v.endHardShrBorrows Ξ) Q (r.endHardShrBorrows Ξ) := by
  have hl : (Env.mk [.binding .anon v]).lookup (⟨0, Q⟩ : Path).pos = some v := rfl
  cases EnvRead.endHardShrBorrows (Γ := Ξ) (EnvRead.base hl h) with
  | base hl' hr =>
      rw [Env.lookup, Env.bindings_endHardShrBorrows] at hl'
      simp [Env.bindings] at hl'
      subst hl'
      exact hr

/-- `Read.endHardShrBorrows_inv`, through the public `EnvRead.endHardShrBorrows_inv` on a
    one-binding environment. -/
private theorem read_endHardShrBorrows_inv (Ξ : BC.LftCtx) {v r' : Value} {Q : PathElems}
    (h : Read (v.endHardShrBorrows Ξ) Q r') : ∃ r, Read v Q r ∧ r' = r.endHardShrBorrows Ξ := by
  have hl : ((Env.mk [.binding .anon v]).endHardShrBorrows Ξ).lookup (⟨0, Q⟩ : Path).pos =
      some (v.endHardShrBorrows Ξ) := by
    rw [Env.lookup, Env.bindings_endHardShrBorrows]
    simp [Env.bindings]
  obtain ⟨r, hr, rfl⟩ := EnvRead.endHardShrBorrows_inv (EnvRead.base hl h)
  cases hr with
  | base hl' hr =>
      simp [Env.lookup, Env.bindings] at hl'
      subst hl'
      exact ⟨r, hr, rfl⟩

/-- Ending the hard shared borrows keeps every bound on the kept heads. -/
theorem _root_.BorrowCheck.LLBCA.Value.KeptHeadsIn.endHardShrBorrows {S : Set Lifetime} {Ξ : BC.LftCtx} {v : Value}
    (h : v.KeptHeadsIn S) : (v.endHardShrBorrows Ξ).KeptHeadsIn S := by
  intro P w hk
  obtain ⟨w₀, hr₀, rfl⟩ := read_endHardShrBorrows_inv Ξ hk.read
  have hk₀ : Value.KeptPath v P w₀ := by
    rcases Read.keptPath_or_unkept hr₀ with hk₀ | ⟨Q, R, e, u, c, hP, hq, hu, -⟩
    · exact hk₀
    · subst hP
      exact (hk.not_unkept (read_endHardShrBorrows hq.read) hu.endHardShrBorrows).elim
  exact fun x hx => h P w₀ hk₀ x (headLifetimes_endHardShrBorrows w₀ x hx)

private theorem frames_endHardShrBorrows (Ξ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Ξ).frames = Ω.frames := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => simpa [Env.endHardShrBorrows, Env.frames] using ih
          | binding b v => simpa [Env.endHardShrBorrows, Env.frames] using ih

/-- **Ending the hard shared borrows transports the outer frames**: on an outer named binding
    it keeps the BC view (`Value.InitsFrozen.toBC_endHardShrBorrows`, the frozen lifetimes
    staying alive), the initial-lifetime checks and the kept heads. -/
theorem endHardShrBorrows_frameTransport {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hview : Env.OuterFramesViewFrozen Γ Ω) :
    FrameTransport Ω.outFrames (Ω.endHardShrBorrows (Γ.killSet Alpha)).outFrames := by
  have hfr : (Ω.endHardShrBorrows (Γ.killSet Alpha)).outFrames.frames = Ω.outFrames.frames := by
    rw [batch_outFrames, frames_endHardShrBorrows]
  refine ⟨hfr.symm, ?_⟩
  rw [Env.outFrames_bindings_endHardShrBorrows, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun p hp => ⟨rfl, fun x hx => ?_⟩
  obtain ⟨b, v⟩ := p
  simp only at hx
  subst hx
  obtain ⟨-, hinits⟩ := hview x v hp
  exact ⟨hinits.toBC_endHardShrBorrows (fun _ ha => hgroup.frozen_live ha),
    ⟨fun _ _ => ⟨fun h => h.endHardShrBorrows, fun h => h.endHardShrBorrows⟩,
      fun _ h => Value.KeptHeadsIn.endHardShrBorrows h⟩⟩

end BorrowCheck.LLBCA.Call
