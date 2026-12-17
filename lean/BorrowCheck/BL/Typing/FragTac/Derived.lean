import BorrowCheck.BL.Typing.FragTac.WP
import BorrowCheck.BC.Proofs.Tactics.DropGlue

set_option linter.concreteInstances false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! BC's derived rules `wpBlock_dropGlue` and `wpBlock_storageDead` (`BorrowCheck.BC.Proofs.Tactics.DropGlue`,
    `StorageDead`) on the fragment judgements, under the same names in `BorrowCheck.BC.Tactics.Frag`. Also BC's `DirectReorg` shapes of the symbolic reorganisations as rules of `ReorgF`. The premises
    are BC's. -/

namespace BorrowCheck.BC.Tactics.Frag

open BorrowCheck.BC BorrowCheck.BL.RulesI BorrowCheck.BL.RawI

theorem DirectReorg.freshSymbolic {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {s : SymbolicId}
    {p : Place} {π : Path} {τ_lit : Literal.Ty} (hs : s ∉ Ω.symbolicIds)
    (hacc : Env.PlaceProjF D Γ Ω p .mut (.lit τ_lit) π) (hw : Env.Write Ω π (.symbolic s τ_lit) Ω')
    (hΓ : Γ' = Γ) : ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ; exact .freshSymbolic hs hacc hw

theorem DirectReorg.addIfThenElseTrue {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {s : SymbolicId}
    {p p' : Place} {π π' : Path} {τ τ' : Ty}
    (hacc : Env.PlaceProjF D Γ Ω p .immut (.symbolic s (.val (.bool true))) π)
    (hacc' : Env.PlaceProjF D Γ Ω p' .mut τ π') (hc : Compat D τ τ') (hv : τ'.ValidLifetimes Γ)
    (hw : τ'.WellFormed D Δ) (hW : Env.Write Ω π' (.ifThenElse s τ τ') Ω') (hΓ : Γ' = Γ) :
    ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ; exact .addIfThenElseTrue hacc hacc' hc hv hw hW

theorem DirectReorg.addIfThenElseFalse {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {s : SymbolicId}
    {p p' : Place} {π π' : Path} {τ τ' : Ty}
    (hacc : Env.PlaceProjF D Γ Ω p .immut (.symbolic s (.val (.bool false))) π)
    (hacc' : Env.PlaceProjF D Γ Ω p' .mut τ π') (hc : Compat D τ τ') (hv : τ'.ValidLifetimes Γ)
    (hw : τ'.WellFormed D Δ) (hW : Env.Write Ω π' (.ifThenElse s τ' τ) Ω') (hΓ : Γ' = Γ) :
    ReorgF D Δ Γ Ω Γ' Ω' := by
  subst hΓ; exact .addIfThenElseFalse hacc hacc' hc hv hw hW

theorem envAccessF_var {D : DeclCtx} {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat} {τ : Ty} {k : Capa}
    (hx : Ω.pos x = some i) (hτ : Ω.lookup i = some τ) :
    Env.PlaceProjF D Γ Ω ⟨x, []⟩ k τ ⟨i, []⟩ :=
  Env.PlaceProjF.baseOld hx hτ (Ty.PlaceProjF.baseOld rfl rfl rfl) rfl

theorem wpBlock_addLiveList {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} {b : Block}
    {Q : Outcome → Prop} :
    ∀ {Γ : LftCtx} {βs : List Lifetime}, (∀ β ∈ βs, β ∉ Γ.live) → βs.Nodup →
      WPBlock D Δ (Γ.addLiveList βs) Ω b Q → WPBlock D Δ Γ Ω b Q
  | _, [], _, _, h => h
  | Γ, β :: βs, hβs, hnd, h => by
    rw [List.nodup_cons] at hnd
    refine wpBlock_directReorg (DirectReorg.freshLifetime (α := β)
      (LftCtx.fresh_of_not_live (hβs β List.mem_cons_self)) rfl rfl) ?_
    refine wpBlock_addLiveList (fun β' hβ' => ?_) hnd.2 h
    simp only [LftCtx.addLive, Finset.mem_insert, not_or]
    exact ⟨fun he => hnd.1 (he ▸ hβ'), hβs β' (List.mem_cons_of_mem _ hβ')⟩

theorem wpBlock_dropGlue {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₂ : LftCtx} {Ω : Env}
    {rest : Block} {Q : Outcome → Prop} {p : Place} {dk rk f : String} {α s : Lifetime}
    {βs αs : List Lifetime} {τ v_x τ_c v'_x v''_x v_dk v_rk τ_out : Ty} {Pi : PathElems}
    {f_d : FunDecl} {i j k : Nat}
    (hα : α ∉ Γ.live) (hαβ : α ∉ βs) (hβs : ∀ β ∈ βs, β ∉ Γ.live) (hnd : βs.Nodup)
    (hs : s ∈ Γ.live) (hΓ₂ : Γ.storageDeadCtx βs α s hs = Γ₂)
    (hx : Ω.pos p.var = some i) (hv_x : Ω.lookup i = some v_x)
    (hdk : Ω.pos dk = some j) (hv_dk : Ω.lookup j = some v_dk)
    (hrk : Ω.pos rk = some k) (hv_rk : Ω.lookup k = some v_rk)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hacc : Ty.PlaceProjF D Γ₂ v_x p.projs .mut τ_c Pi)
    (hcompat_x : Compat D (.bot τ) τ_c)
    (hwrite : Ty.Write v_x Pi (.mutLoan (some (.free α)) (.bot τ)) v'_x)
    (hforget_dk : Forgettable D Δ Γ₂ ∅ false v_dk)
    (hcompat_dk : Compat D (.mutBorrow (some (.free α)) (.bot τ) τ_c) v_dk)
    (hmoveable : (Ty.mutBorrow (some (.free α)) (.bot τ) τ_c).Moveable D Δ)
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : [τ].length = f_d.typeVars.length)
    (hlive : ∀ a ∈ αs, LftLive Γ₂ a)
    (hτlive : ∀ τ' ∈ [τ], Ty.LiveLifetimes Γ₂ τ')
    (hτwf : ∀ τ' ∈ [τ], Ty.WellFormed D Δ τ')
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ₂ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsMove j = true → τ_j.Moveable D Δ)
    (hcopy : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsCopy j = true → Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsForget j = true →
      Forgettable D Δ Γ₂ ∅ false τ_j)
    (hargs : List.Forall₂ (fun υ (xτ : String × Ty) =>
      Subtype D Δ Γ₂ ∅ υ (Ty.substFunDecl f_d αs [τ] xτ.2))
      [.mutBorrow (some (.free α)) (.bot τ) τ_c] f_d.inputs)
    (hout : Ty.substFunDecl f_d αs [τ] f_d.output = τ_out)
    (hforget_rk : Forgettable D Δ Γ₂ ∅ false v_rk)
    (hcompat_rk : Compat D τ_out v_rk)
    (hrest : Env.endStableExceptB D Γ [i, j, k] 0 Ω.bindings = true)
    (hroot : Ty.dropEndB D Γ α v'_x = true)
    (hclean : Ty.cleanLoan α v'_x = v''_x)
    (hout_stable : Ty.endStableB D Γ τ_out = true)
    (h : WPBlock D Δ Γ (((Ω.update i v''_x).update j
      (.bot (.mutBorrow (some (.free α)) (.bot τ) τ_c))).update k τ_out) rest Q) :
    WPBlock D Δ Γ Ω (.assign ⟨dk, []⟩ (.mutBorrow p) ::
      .call ⟨rk, []⟩ f αs [τ] [.move ⟨dk, []⟩] :: rest) Q := by
  subst hΓ₂ hout hclean
  have hjk' : k ≠ j := Ne.symm hjk
  have hik' : k ≠ i := Ne.symm hik
  have hij' : j ≠ i := Ne.symm hij
  have hαΓ₂ : α ∈ (Γ.storageDeadCtx βs α s hs).live := by
    rw [LftCtx.storageDeadCtx_live]
    exact Finset.mem_insert_self _ _
  refine wpBlock_addLiveList hβs hnd ?_
  refine wpBlock_directReorg (DirectReorg.freshLifetime (α := α)
    (LftCtx.fresh_of_not_live ?_) rfl rfl) ?_
  · rw [LftCtx.addLiveList_live, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hα, hαβ⟩
  refine wpBlock_directReorg (DirectReorg.addConstraint (α := α) (β := s) ?_ ?_ rfl rfl) ?_
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (by
      rw [LftCtx.addLiveList_live]
      exact Finset.mem_union_left _ hs)
  change WPBlock D Δ (Γ.storageDeadCtx βs α s hs) Ω _ Q
  set mb : Ty := .mutBorrow (some (.free α)) (.bot τ) τ_c with hmb'
  set Ω₁ := Ω.update i v'_x with hΩ₁
  have hdk₁ : Ω₁.pos dk = some j := by rw [Env.update_findVarPos]; exact hdk
  have hv_dk₁ : Ω₁.lookup j = some v_dk := by rw [Env.update_lookup, hv_dk]; simp [hij']
  refine wpBlock_cons .refl ?_
  refine wpStmt_assign (EvalRvF.mutBorrow (α := α) (β := α) (τ_p := .bot τ) rfl
    (Env.PlaceProjF.baseOld hx hv_x hacc rfl) hcompat_x (.bot rfl) hαΓ₂ LftLe.refl
    (Env.Write.baseOld hv_x hwrite rfl) rfl)
    (envAccessF_var hdk₁ hv_dk₁) hforget_dk hcompat_dk (envWrite_var hv_dk₁) ?_
  rw [SeqPost.unit]
  set Ω₂ := Ω₁.update j mb with hΩ₂
  have hdk₂ : Ω₂.pos dk = some j := by rw [Env.update_findVarPos]; exact hdk₁
  have hv_dk₂ : Ω₂.lookup j = some mb := by rw [Env.update_lookup, hv_dk₁]; simp
  set Ω₃ := Ω₂.update j (.bot mb) with hΩ₃
  have hrk₃ : Ω₃.pos rk = some k := by
    rw [Env.update_findVarPos, Env.update_findVarPos, Env.update_findVarPos]; exact hrk
  have hv_rk₃ : Ω₃.lookup k = some v_rk := by
    rw [Env.update_lookup, Env.update_lookup, Env.update_lookup, hv_rk]; simp [hjk', hik']
  refine wpBlock_cons .refl ?_
  refine wpStmt_call' hdecl hαs hτs hlive hτlive hτwf hcs hmove hcopy hforget
    (EvalOps.cons (EvalOpF.move rfl (envAccessF_var hdk₂ hv_dk₂) hmoveable (envWrite_var hv_dk₂))
      (EvalOps.nil rfl))
    hargs (envAccessF_var hrk₃ hv_rk₃) hforget_rk hcompat_rk (envWrite_var hv_rk₃) ?_
  rw [SeqPost.unit, Env.update_update_same]
  set τ_o := Ty.substFunDecl f_d αs [τ] f_d.output with hτ_o
  have hkill := LftCtx.storageDeadCtx_killSet (βs := βs) (s := s) (hs := hs) hα hβs
  have hother : ∀ (n : Nat) q, Ω.bindings[n]? = some q → n ≠ i → n ≠ j → n ≠ k →
      EndStable D Δ Γ q.2 := by
    intro n q hq hni hnj hnk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
    have hB := Env.endStableExceptB_sound hrest n hlt (by simp [hni, hnj, hnk])
    rw [heq] at hB
    exact Ty.endStableB_sound q.2 hB
  have hτ_oS : EndStable D Δ Γ τ_o := Ty.endStableB_sound τ_o hout_stable
  have hrootS : DropEnd D Δ Γ α v'_x := Ty.dropEndB_sound hα v'_x hroot
  refine wpBlock_directReorg
    (Ω' := ((Ω.update i (Ty.endLoan α v'_x)).update j (.bot mb)).update k τ_o)
    (DirectReorg.endLifetimes (Alpha := (α :: βs).toFinset) ?_ ?_ ?_ rfl) ?_
  · rw [NoOutliveFrozen, hkill]
    intro a ha
    rw [LftFrozen, LftCtx.storageDeadCtx_frozen] at ha
    exact Γ.frozenLive ha
  · rw [hkill]
    exact fun x τ hp => Env.update3_forall_mem (P := fun v => v.Endable D Δ Γ) hτ_oS.2.1
      (.bot rfl) hrootS.2.1 (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).2.1) (x, τ) hp
  · rw [hkill]
    exact Env.update3_forall₂ (R := Ty.EndLifetimes D Γ) hτ_oS.1
      (.bot rfl rfl .refl) hrootS.1
      (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).1)
  rw [hkill]
  refine wpBlock_directReorg (DirectReorg.subtype rfl ?_ ?_) h
  · exact Env.Subtype.iff_forall₂.mpr (Env.update3_forall₂ (R := Subtype D Δ Γ ∅) .refl .refl
      (hrootS.2.2.1 ∅) (fun _ _ _ _ _ _ => .refl))
  · exact fun x τ hp => Env.update3_forall_mem (P := Ty.ValidLifetimes Γ) hτ_oS.2.2
      (.bot rfl) hrootS.2.2.2 (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).2.2) (x, τ) hp

theorem wpBlock_storageDead {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₂ : LftCtx} {Ω : Env}
    {rest : Block} {Q : Outcome → Prop} {x xk uk f : String} {α s : Lifetime}
    {βs αs : List Lifetime} {τ τ_x v_xk v_uk τ_out : Ty} {f_d : FunDecl}
    {i j k : Nat}
    (hα : α ∉ Γ.live) (hαβ : α ∉ βs) (hβs : ∀ β ∈ βs, β ∉ Γ.live) (hnd : βs.Nodup)
    (hs : s ∈ Γ.live) (hΓ₂ : Γ.storageDeadCtx βs α s hs = Γ₂)
    (hx : Ω.pos x = some i) (hτ_x : Ω.lookup i = some τ_x)
    (hxk : Ω.pos xk = some j) (hv_xk : Ω.lookup j = some v_xk)
    (huk : Ω.pos uk = some k) (hv_uk : Ω.lookup k = some v_uk)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcompat_x : Compat D (.bot τ) τ_x)
    (hforget_xk : Forgettable D Δ Γ₂ ∅ false v_xk)
    (hcompat_xk : Compat D (.mutBorrow (some (.free α)) (.bot τ) τ_x) v_xk)
    (hmoveable : (Ty.mutBorrow (some (.free α)) (.bot τ) τ_x).Moveable D Δ)
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : [τ].length = f_d.typeVars.length)
    (hlive : ∀ a ∈ αs, LftLive Γ₂ a)
    (hτlive : ∀ τ' ∈ [τ], Ty.LiveLifetimes Γ₂ τ')
    (hτwf : ∀ τ' ∈ [τ], Ty.WellFormed D Δ τ')
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ₂ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsMove j = true → τ_j.Moveable D Δ)
    (hcopy : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsCopy j = true → Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsForget j = true →
      Forgettable D Δ Γ₂ ∅ false τ_j)
    (hargs : List.Forall₂ (fun υ (xτ : String × Ty) =>
      Subtype D Δ Γ₂ ∅ υ (Ty.substFunDecl f_d αs [τ] xτ.2))
      [.mutBorrow (some (.free α)) (.bot τ) τ_x] f_d.inputs)
    (hout : Ty.substFunDecl f_d αs [τ] f_d.output = τ_out)
    (hforget_uk : Forgettable D Δ Γ₂ ∅ false v_uk)
    (hcompat_uk : Compat D τ_out v_uk)
    (hrest : Env.endStableExceptB D Γ [i, j, k] 0 Ω.bindings = true)
    (hout_stable : Ty.endStableB D Γ τ_out = true)
    (h : WPBlock D Δ Γ (((Ω.update i (.bot τ)).update j
      (.bot (.mutBorrow (some (.free α)) (.bot τ) τ_x))).update k τ_out) rest Q) :
    WPBlock D Δ Γ Ω (.assign ⟨xk, []⟩ (.mutBorrow ⟨x, []⟩) ::
      .call ⟨uk, []⟩ f αs [τ] [.move ⟨xk, []⟩] :: rest) Q := by
  subst hΓ₂ hout
  have hjk' : k ≠ j := Ne.symm hjk
  have hik' : k ≠ i := Ne.symm hik
  have hij' : j ≠ i := Ne.symm hij
  have hαΓ₂ : α ∈ (Γ.storageDeadCtx βs α s hs).live := by
    rw [LftCtx.storageDeadCtx_live]
    exact Finset.mem_insert_self _ _
  refine wpBlock_addLiveList hβs hnd ?_
  refine wpBlock_directReorg (DirectReorg.freshLifetime (α := α)
    (LftCtx.fresh_of_not_live ?_) rfl rfl) ?_
  · rw [LftCtx.addLiveList_live, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hα, hαβ⟩
  refine wpBlock_directReorg (DirectReorg.addConstraint (α := α) (β := s) ?_ ?_ rfl rfl) ?_
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (by
      rw [LftCtx.addLiveList_live]
      exact Finset.mem_union_left _ hs)
  change WPBlock D Δ (Γ.storageDeadCtx βs α s hs) Ω _ Q
  set mb : Ty := .mutBorrow (some (.free α)) (.bot τ) τ_x with hmb'
  set Ω₁ := Ω.update i (.mutLoan (some (.free α)) (.bot τ)) with hΩ₁
  have hxk₁ : Ω₁.pos xk = some j := by rw [Env.update_findVarPos]; exact hxk
  have hv_xk₁ : Ω₁.lookup j = some v_xk := by rw [Env.update_lookup, hv_xk]; simp [hij']
  refine wpBlock_cons .refl ?_
  refine wpStmt_assign (EvalRvF.mutBorrow (α := α) (β := α) (τ_p := .bot τ) rfl
    (envAccessF_var hx hτ_x) hcompat_x (.bot rfl) hαΓ₂ LftLe.refl (envWrite_var hτ_x) rfl)
    (envAccessF_var hxk₁ hv_xk₁) hforget_xk hcompat_xk (envWrite_var hv_xk₁) ?_
  rw [SeqPost.unit]
  set Ω₂ := Ω₁.update j mb with hΩ₂
  have hxk₂ : Ω₂.pos xk = some j := by rw [Env.update_findVarPos]; exact hxk₁
  have hv_xk₂ : Ω₂.lookup j = some mb := by rw [Env.update_lookup, hv_xk₁]; simp
  set Ω₃ := Ω₂.update j (.bot mb) with hΩ₃
  have huk₃ : Ω₃.pos uk = some k := by
    rw [Env.update_findVarPos, Env.update_findVarPos, Env.update_findVarPos]; exact huk
  have hv_uk₃ : Ω₃.lookup k = some v_uk := by
    rw [Env.update_lookup, Env.update_lookup, Env.update_lookup, hv_uk]; simp [hjk', hik']
  refine wpBlock_cons .refl ?_
  refine wpStmt_call' hdecl hαs hτs hlive hτlive hτwf hcs hmove hcopy hforget
    (EvalOps.cons (EvalOpF.move rfl (envAccessF_var hxk₂ hv_xk₂) hmoveable (envWrite_var hv_xk₂))
      (EvalOps.nil rfl))
    hargs (envAccessF_var huk₃ hv_uk₃) hforget_uk hcompat_uk (envWrite_var hv_uk₃) ?_
  rw [SeqPost.unit, Env.update_update_same]
  set τ_o := Ty.substFunDecl f_d αs [τ] f_d.output with hτ_o
  have hkill := LftCtx.storageDeadCtx_killSet (βs := βs) (s := s) (hs := hs) hα hβs
  have hother : ∀ (n : Nat) p, Ω.bindings[n]? = some p → n ≠ i → n ≠ j → n ≠ k →
      EndStable D Δ Γ p.2 := by
    intro n p hp hni hnj hnk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hp
    have hB := Env.endStableExceptB_sound hrest n hlt (by simp [hni, hnj, hnk])
    rw [heq] at hB
    exact Ty.endStableB_sound p.2 hB
  have hτ_oS : EndStable D Δ Γ τ_o := Ty.endStableB_sound τ_o hout_stable
  refine wpBlock_directReorg
    (Ω' := ((Ω.update i (.mutLoan none (.bot τ))).update j (.bot mb)).update k τ_o)
    (DirectReorg.endLifetimes (Alpha := (α :: βs).toFinset) ?_ ?_ ?_ rfl) ?_
  · rw [NoOutliveFrozen, hkill]
    intro a ha
    rw [LftFrozen, LftCtx.storageDeadCtx_frozen] at ha
    exact Γ.frozenLive ha
  · rw [hkill]
    exact fun x τ hp => Env.update3_forall_mem (P := fun v => v.Endable D Δ Γ) hτ_oS.2.1
      (.bot rfl) (.mutLoan (α := some α) rfl (.bot rfl))
      (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).2.1) (x, τ) hp
  · rw [hkill]
    exact Env.update3_forall₂ (R := Ty.EndLifetimes D Γ) hτ_oS.1
      (.bot rfl rfl .refl)
      (.mutLoanDead (α := some α) rfl rfl (LftDead.dead rfl hα) (.bot rfl rfl .refl))
      (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).1)
  rw [hkill]
  refine wpBlock_directReorg (DirectReorg.subtype rfl ?_ ?_) h
  · exact Env.Subtype.iff_forall₂.mpr (Env.update3_forall₂ (R := Subtype D Δ Γ ∅) .refl .refl
      (SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (LftDead.emptyDead rfl) .refl)
      (fun _ _ _ _ _ _ => .refl))
  · exact fun x τ hp => Env.update3_forall_mem (P := Ty.ValidLifetimes Γ) hτ_oS.2.2
      (.bot rfl) (.bot rfl) (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).2.2) (x, τ) hp

end BorrowCheck.BC.Tactics.Frag
