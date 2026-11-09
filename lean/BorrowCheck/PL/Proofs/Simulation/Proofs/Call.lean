module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.FramePush
public import BorrowCheck.PL.Proofs.Renaming
public import BorrowCheck.LLBC.EvalStatement

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Call initialization

The operands are evaluated into pending roots (`EvalOps.simV`), subtyped by shared-loan
reorganizations (`Subtype.reorgPend`), then the frame is inserted below them
(`insert_inv`: the pending roots become the inputs, on the same PL blocks) and the locals
are pushed (`pushLocals`). The PL `AllocFrame` uses the pending blocks for the inputs. -/

variable {D : BC.DeclCtx}

theorem zip_reverse_eq {α β : Type} {l : List α} {m : List β} (h : l.length = m.length) :
    l.reverse.zip m.reverse = (l.zip m).reverse := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  simp only [List.getElem_zip, List.getElem_reverse, List.length_zip, h, Nat.min_self]

theorem zip_drop_mid {α β γ δ : Type} (l : List α) (m : List β) (n : List γ) (f : α → γ → δ)
    (h : n.length ≤ m.length) :
    ((l.zip m).zip n).map (fun p => f p.1.1 p.2) = (l.zip n).map (fun p => f p.1 p.2) := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp

theorem updAll_vals {s : Finset BlockId} : ∀ {H : Heap} {χs : List BlockId} {vs : List Value},
    (∀ i w, H.lookup i = some (.value w) → w.ids ⊆ s) → (∀ v ∈ vs, v.ids ⊆ s) →
    ∀ i w, (updAll H χs vs).lookup i = some (.value w) → w.ids ⊆ s
  | H, χ :: χs, v :: vs, hH, hv, i, w, h => by
      simp only [updAll] at h
      refine updAll_vals (H := H.update χ (.value v)) (fun j u hj => ?_)
        (fun u hu => hv u (List.mem_cons_of_mem _ hu)) i w h
      by_cases hjχ : j = χ
      · subst hjχ
        rw [Heap.lookup_update_self] at hj
        cases hj
        exact hv _ (List.mem_cons_self ..)
      · rw [Heap.lookup_update_ne _ _ hjχ] at hj
        exact hH j u hj
  | _, [], _, hH, _, i, w, h => hH i w h
  | _, _ :: _, [], hH, _, i, w, h => hH i w h

/-- The core of `CallInit.sim`, for any instantiation `σ_c` of the callee: the
    operands evaluate in PL to values compatible with the instantiated inputs, and
    the PL frame allocation of the instantiated callee frame is related to the
    LLBC callee frame. -/
theorem CallInit.simInst {S : State} {Ω Ω_m : LLBC.Env} {f_d : BC.FunDecl}
    {ops : List BC.Operand} {vs vs' : List LLBC.Value} {σ_c : BC.Subst}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hops : LLBC.EvalOps D Ω ops vs Ω_m)
    (hsub : LLBC.Subtype Ω_m.loanSet (.tuple vs) (.tuple vs'))
    (hinputs : vs'.length = f_d.inputs.length)
    (hcomp : ∀ k (hk : k < vs'.length), vs'[k].Compatible D (f_d.inputs[k].2.subst σ_c)) :
    ∃ (S_e : State) (vs_l : List Value) (hops_l : ops.length = vs_l.length)
      (hinputs_l : vs_l.length = f_d.inputs.length),
      (∀ k (hk : k < ops.length), EvalOp D S ops[k] vs_l[k]) ∧
      (∀ k (hk : k < ops.length), vs_l[k].Compatible D (f_d.inputs[k].2.subst σ_c)) ∧
      AllocFrame S (((BC.outVar, Value.bot (f_d.output.subst σ_c)) ::
        (f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2)) ++
        f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst σ_c)))) :
          List (String × Value)).reverse S_e ∧
      EnvInv D ((LLBC.FunDecl.envCall f_d σ_c vs').pushCallFrame Ω_m) ∧ S_e.Closed ∧
      ∃ σ : IdSubst, Separated S_e.env ((LLBC.FunDecl.envCall f_d σ_c vs').pushCallFrame Ω_m) σ ∧
        ∀ n, EnvRel D S_e.heap ((LLBC.FunDecl.envCall f_d σ_c vs').pushCallFrame Ω_m) σ n
          S_e.env ((LLBC.FunDecl.envCall f_d σ_c vs').pushCallFrame Ω_m) := by
  obtain ⟨tmp, htmp⟩ := fresh_string (opsVars ops)
  have hvs : vs.length = ops.length := by
    cases hops with
    | eval _ _ _ hvalues _ => exact hvalues
  obtain ⟨vs_l, φs, hl, hφl, hev, hfr, hnd, hvi⟩ :=
    EvalOps.simV hops (m := 0) (Ω_p := []) (VInv.init (tmp := tmp) hinv) htmp
  change VInv D S tmp (updAll S.heap φs vs_l) (pendEnv tmp φs ++ [])
    (consNamedList tmp vs.reverse Ω_m) at hvi
  -- subtyping of the pending roots
  obtain ⟨ℓs', ws', hw', hlw, hro⟩ := Subtype.reorgPend (D := D) (tmp := tmp) (Ω_m := Ω_m) hsub
    (ℓs := []) (ws := vs) rfl (fun ℓ hℓ => by
      rcases consNamedList_loans hℓ with ⟨x, hx, hxl⟩ | h
      · exact .inr (tuple_loans_mem.mpr ⟨x, List.mem_reverse.mp hx, hxl⟩)
      · exact .inl (List.mem_toFinset.mpr h))
  have hws : ws' = vs' := by
    cases ℓs' with
    | nil =>
        simp only [wrapSL, LLBC.Value.tuple.injEq] at hw'
        exact hw'.symm
    | cons _ _ => cases hw'
  subst hws
  have hvi' := hvi.reorg hro
  have hlen' : vs_l.length = ws'.length := by omega
  have hφlen' : φs.length = ws'.length := by omega
  have hroots := hvi'.pendRoots hlen' hφlen' hnd
  -- the virtual state as `oldE`
  obtain ⟨σ₁, hn⟩ := hvi'.nInv
  have hold : consNamedList tmp ws'.reverse Ω_m = oldE tmp ws'.reverse Ω_m.elems :=
    Env.ext_elems (consNamedList_elems _ _ _)
  rw [List.append_nil, pendEnv_eq, hold] at hn
  -- the frame insertion
  obtain ⟨ψ, hψ⟩ := fresh_block (updAll S.heap φs vs_l).dom
  have hx : ((f_d.inputs.map Prod.fst).reverse).length = ws'.reverse.length := by
    simp [hinputs]
  have hb' : φs.reverse.length = ws'.reverse.length := by simp [hφlen']
  obtain ⟨henv₁, hsep₁, hrel₁⟩ := insert_inv (o := BC.outVar)
    (τ_o := f_d.output.subst σ_c) hx hb' hn hψ
  have hψφ : ψ ∉ φs := fun hm => hψ ((mem_dom_updAll (hφlen'.trans hlen'.symm)).mpr (.inr hm))
  have hbind₁ : ∀ x i, EnvElem.binding x i ∈ topRl (f_d.inputs.map Prod.fst).reverse φs.reverse ++
      .binding BC.outVar ψ :: .frame :: S.env →
      i ∈ ((updAll S.heap φs vs_l).update ψ
        (.value (.bot (f_d.output.subst σ_c)))).dom := by
    intro x i hm
    refine Heap.mem_dom_update.mpr ?_
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm | hm
    · simp only [topRl, List.mem_map] at hm
      obtain ⟨⟨y, j⟩, hyj, he⟩ := hm
      simp only [EnvElem.binding.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ((mem_dom_updAll (hφlen'.trans hlen'.symm)).mpr
        (.inr (List.mem_reverse.mp (List.of_mem_zip hyj).2)))
    · simp only [EnvElem.binding.injEq] at hm
      exact .inl hm.2
    · cases hm
    · exact .inr (hvi'.mem_dom (hinv.2.1.1 x i hm))
  have hn₁ := NInv.of henv₁ hsep₁ hrel₁ hbind₁
  -- the locals
  obtain ⟨χs, hχl, hχnd, hχfr⟩ := fresh_blocks ((updAll S.heap φs vs_l).update ψ
    (.value (.bot (f_d.output.subst σ_c)))).dom f_d.locals.length
  obtain ⟨σ₂, hn₂⟩ := pushLocals (f_d.locals.map
    (fun p => (p.1, p.2.subst σ_c))) χs (by simp [hχl]) hχnd hχfr hn₁
  -- the LLBC environment
  have hΩ : LLBC.Env.mk (((f_d.locals.map (fun p => (p.1, p.2.subst
      σ_c))).map (fun p =>
        LLBC.EnvElem.binding (.named p.1) (.bot p.2))).reverse ++
      (newE (f_d.inputs.map Prod.fst).reverse ws'.reverse BC.outVar
        (f_d.output.subst σ_c) Ω_m.elems).elems) =
      (LLBC.FunDecl.envCall f_d σ_c ws').pushCallFrame Ω_m := by
    have hz := zip_reverse_eq (l := f_d.inputs.map Prod.fst) (m := ws') (by simp [hinputs])
    simp only [newE, topR, LLBC.FunDecl.envCall, LLBC.Env.pushCallFrame, hz, List.map_map,
      List.map_reverse, List.append_assoc, List.zip_map_left, List.singleton_append]
    rfl
  -- the PL frame allocation
  have hvsl : vs_l.length = f_d.inputs.length := by omega
  have hsnd : ((f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))).map Prod.snd = vs_l := by
    simp only [List.map_map]
    exact List.map_snd_zip (by omega)
  have hQ : (f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
      σ_c)))).map Prod.snd =
      (f_d.locals.map (fun p => (p.1, p.2.subst σ_c))).map
        (fun p => Value.bot p.2) := by
    simp [List.map_map]
  have hvars : ((BC.outVar, Value.bot (f_d.output.subst σ_c)) ::
      (f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2)) ++
      f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst σ_c)))).reverse =
      (f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
        σ_c)))).reverse ++
      (((f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))).reverse ++
        [(BC.outVar, Value.bot (f_d.output.subst σ_c))]) := by
    simp
  have hH₁dom : ∀ i, i ∈ S.heap.dom → i ∈ ((updAll S.heap φs vs_l).update ψ
      (.value (.bot (f_d.output.subst σ_c)))).dom :=
    fun i hi => Heap.mem_dom_update.mpr (.inr (hvi'.mem_dom hi))
  have hids_nd : (χs.reverse ++ (φs.reverse ++ [ψ])).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hχnd, List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr hnd, List.nodup_singleton ψ, fun a ha c hc hac => ?_⟩,
      fun a ha c hc hac => ?_⟩
    · rw [List.mem_singleton.mp hc] at hac
      exact hψφ (hac ▸ List.mem_reverse.mp ha)
    · subst hac
      refine hχfr a (List.mem_reverse.mp ha) (Heap.mem_dom_update.mpr ?_)
      rcases List.mem_append.mp hc with hc | hc
      · exact .inr ((mem_dom_updAll (hφlen'.trans hlen'.symm)).mpr (.inr (List.mem_reverse.mp hc)))
      · exact .inl (List.mem_singleton.mp hc)
  have hids_fr : ∀ i ∈ χs.reverse ++ (φs.reverse ++ [ψ]), i ∉ S.heap.dom := by
    intro i hi hm
    rcases List.mem_append.mp hi with hi | hi
    · exact hχfr i (List.mem_reverse.mp hi) (hH₁dom i hm)
    · rcases List.mem_append.mp hi with hi | hi
      · exact hfr i (List.mem_reverse.mp hi) hm
      · rw [List.mem_singleton.mp hi] at hm
        exact hψ (hvi'.mem_dom hm)
  have hal := allocFrame_build S.heap S.env
    ((f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
      σ_c)))).reverse ++
      (((f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))).reverse ++
        [(BC.outVar, Value.bot (f_d.output.subst σ_c))]))
    (χs.reverse ++ (φs.reverse ++ [ψ])) (by simp; omega) hids_nd hids_fr
  have hlenQ : (f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
      σ_c)))).reverse.length = χs.reverse.length := by simp [hχl]
  have hlenP : ((f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))).reverse.length =
      φs.reverse.length := by simp; omega
  rw [allocH_append _ _ _ hlenQ, allocH_append _ _ _ hlenP, allocE_append _ _ _ hlenQ,
    allocE_append _ _ _ hlenP] at hal
  have hsingle : ∀ (H : Heap) (x : String) (v : Value) (i : BlockId),
      allocH H [(x, v)] [i] = H.update i (.value v) := fun _ _ _ _ => rfl
  rw [hsingle, allocH_rev (P := (f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))) (φs := φs) _
      (by simp; omega), hsnd, updAll_update_comm _ _ _ _ hψφ,
    allocH_rev (P := f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
      σ_c)))) (φs := χs) _ (by simp [hχl]), hQ] at hal
  have hPL : ((f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
        σ_c)))).reverse.zip χs.reverse).map
        (fun p => EnvElem.binding p.1.1 p.2) ++
      ((((f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2))).reverse.zip φs.reverse).map
        (fun p => EnvElem.binding p.1.1 p.2) ++
        allocE S.env [(BC.outVar, Value.bot (f_d.output.subst
          σ_c))] [ψ]) =
      (((f_d.locals.map (fun p => (p.1, p.2.subst σ_c))).zip
        χs).map (fun p => EnvElem.binding p.1.1 p.2)).reverse ++
      (topRl (f_d.inputs.map Prod.fst).reverse φs.reverse ++
        .binding BC.outVar ψ :: .frame :: S.env) := by
    have hzQ := zip_reverse_eq (l := f_d.locals.map (fun p => (p.1, Value.bot (p.2.subst
      σ_c)))) (m := χs) (by simp [hχl])
    have hzP := zip_reverse_eq (l := (f_d.inputs.zip vs_l).map (fun p => (p.1.1, p.2)))
      (m := φs) (by simp; omega)
    have hzX := zip_reverse_eq (l := f_d.inputs.map Prod.fst) (m := φs) (by simp; omega)
    have hmid := zip_drop_mid f_d.inputs vs_l φs (fun a i => EnvElem.binding a.1 i) (by omega)
    simp only [hzQ, hzP, topRl, hzX, List.map_reverse, List.zip_map_left, List.map_map]
    simp only [Function.comp_def, Prod.map, id]
    rw [hmid]
    rfl
  rw [hPL] at hal
  have hcompl : ∀ k (hk : k < vs_l.length), vs_l[k].Compatible D
      ((f_d.inputs[k]'(by omega)).2.subst σ_c) := by
    intro k hk
    obtain ⟨τ_l, τ_r, h₁, h₂, hc⟩ := (hroots k (by omega)).1
    obtain ⟨τ_v, hτv, hc₂⟩ := hcomp k (by omega)
    have hτv' : (ws'[k]'(by omega)).layout D = some τ_v := hτv
    rw [h₂] at hτv'
    cases hτv'
    exact ⟨τ_l, h₁, .trans hc hc₂⟩
  have hdom : S.heap.dom ⊆ (updAll ((updAll S.heap φs vs_l).update ψ
      (.value (.bot (f_d.output.subst σ_c)))) χs
      ((f_d.locals.map (fun p => (p.1, p.2.subst σ_c))).map
        (fun p => Value.bot p.2))).dom := by
    intro i hi
    exact (mem_dom_updAll (by simp [hχl])).mpr (.inl (hH₁dom i hi))
  have hvals : ∀ i w, (updAll ((updAll S.heap φs vs_l).update ψ
      (.value (.bot (f_d.output.subst σ_c)))) χs
      ((f_d.locals.map (fun p => (p.1, p.2.subst σ_c))).map
        (fun p => Value.bot p.2))).lookup i = some (.value w) → w.ids ⊆ S.heap.dom := by
    refine updAll_vals (fun j u hj => ?_) (fun u hu => ?_)
    · by_cases hjψ : j = ψ
      · subst hjψ
        rw [Heap.lookup_update_self] at hj
        cases hj
        simp [Value.ids]
      · rw [Heap.lookup_update_ne _ _ hjψ] at hj
        exact hvi'.vals j u hj
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
      simp [Value.ids]
  rw [← hvars] at hal
  refine ⟨_, vs_l, by omega, by omega, fun k hk => hev k hk (by omega),
    fun k hk => hcompl k (by omega), hal, ?_⟩
  rw [← hΩ]
  exact ⟨hn₂.env, ⟨hn₂.bind, fun i w hw => (hvals i w hw).trans hdom⟩, σ₂, hn₂.sep, hn₂.rel⟩

theorem CallInit.sim {S : State} {Ω Ω_e : LLBC.Env} {f : String}
    {αs : List BC.Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    {b : BC.Block}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hinit : LLBC.CallInit D Ω f αs τs ops b Ω_e) :
    ∃ S_e, PL.CallInit D S f αs τs ops S_e b ∧
      EnvInv D Ω_e ∧ S_e.Closed ∧ ∃ σ : IdSubst, Separated S_e.env Ω_e σ ∧
        ∀ n, EnvRel D S_e.heap Ω_e σ n S_e.env Ω_e := by
  cases hinit with
  | init hf hαs hτs hops hsub hinputs hσ hcomp hΩe hb =>
  subst hσ hΩe hb
  obtain ⟨S_e, vs_l, hops_l, hinputs_l, hev, hcompl, hal, hrest⟩ :=
    CallInit.simInst hinv hops hsub hinputs hcomp
  exact ⟨S_e, .init hf rfl rfl hαs hτs rfl hops_l hinputs_l hev rfl hcompl rfl hal rfl, hrest⟩

end BorrowCheck.PL.Sim

end
