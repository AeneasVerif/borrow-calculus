module

public import BorrowCheck.LLBC.Proofs.Sim.Code.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Operands
@[expose] public section

namespace BorrowCheck.LLBCA

namespace OperandSimulation

theorem code_sequence {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ops ops_l : List BC.Operand} {vs : List Value} {Ωs : List Env} {Ω_l : LLBC.Env}
    (henvs : Ωs.length = ops.length + 1) (hvalues : vs.length = ops.length)
    (hcode : (ops.map (BC.Operand.subst Δ.layoutSubst)).map Program.eraseOp =
      ops_l.map Program.eraseOp)
    (hpreserve : ∀ i (hi : i < ops.length),
      LLBC.SimInv D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      LLBC.SimInv D Δ Γ (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])))
    (hsim : ∀ i (hi : i < ops.length), ∀ op_l,
      Program.eraseOp (ops[i].subst Δ.layoutSubst) = Program.eraseOp op_l →
      ∀ {Λ : LLBC.Env},
        LLBC.SimInv D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) →
        EnvToLLBC D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ →
        CodeOpTransfer D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ op_l vs[i]
          (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))
    (hstate : LLBC.SimInv D Δ Γ Ωs[0]) (hEnv : EnvToLLBC D Δ Ωs[0] Ω_l) :
    ∃ ws Λ, LLBC.EvalOps D Ω_l ops_l ws Λ ∧
      List.Forall₂ (ToLLBC D Δ) vs ws ∧ EnvToLLBC D Δ Ωs[ops.length] Λ ∧
      EnvEvolution Ωs[0] Ω_l Ωs[ops.length] Λ ∧
      LLBC.SimInv D Δ Γ (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have hrel : List.Forall₂ (fun op op_l =>
      Program.eraseOp (op.subst Δ.layoutSubst) = Program.eraseOp op_l) ops ops_l :=
    Program.map_eq_relation (by simpa only [List.map_map, Function.comp_def] using hcode)
  have hlen := hrel.length_eq
  have he := henvs.trans (congrArg (· + 1) hlen)
  have hv := hvalues.trans hlen
  have hp := fun i (hi : i < ops_l.length) => hpreserve i (by omega)
  have ht : ∀ i (hi : i < ops_l.length) {Λ : LLBC.Env},
      LLBC.SimInv D Δ Γ (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      EnvToLLBC D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ →
      CodeOpTransfer D Δ (Env.consAnonList (vs.take i).reverse Ωs[i]) Λ ops_l[i] vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1]) := by
    intro i hi Λ hs hr
    exact hsim i (by omega) ops_l[i] (hrel.get (by omega) hi) hs hr
  simpa only [← hlen] using sequence_transfer_code he hv hp ht hstate hEnv

/-- `BC.TypeDecl.fieldTypes_compat` from well-formed layouts. -/
private theorem fieldTypes_compat_layout {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs αs' γs γs' : List (Option Lifetime)} {τs τs' : List BC.Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedLayout D Δ)
    (hadt' : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormedLayout D Δ)
    (hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs' γs').length) :
    BC.Compat D (T_d.fieldTypes n αs τs γs)[k] (T_d.fieldTypes n αs' τs' γs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, hlenα, hlenτ⟩, hargs, -⟩ := BC.Value.WellFormedLayout.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, hlenα', hlenτ'⟩, hargs', -⟩ := BC.Value.WellFormedLayout.adt_iff.mp hadt'
  obtain rfl := hd.unique hd₀
  obtain rfl := hd.unique hd₁
  exact BC.TypeDecl.fieldTypes_compatRec hD hd
    (BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hlenτ⟩, fun t ht => (hargs t ht).toL⟩)
    (BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα', hlenτ'⟩, fun t ht => (hargs' t ht).toL⟩)
    hshape (fun t ht => (hargs t ht).closed _) (fun t ht => (hargs' t ht).closed _) k hk hk'

theorem weak_evalOp_code_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    ∀ op_l, Program.eraseOp (op.subst Δ.layoutSubst) = Program.eraseOp op_l →
      ∀ {Ω_l}, LLBC.SimInv D Δ Γ Ω → EnvToLLBC D Δ Ω Ω_l →
        CodeOpTransfer D Δ Ω Ω_l op_l v Ω' := by
  induction h with
  | move hop hp hm hc hw hv' =>
      intro op_l hcode Ω_l hs hEnv
      subst hop
      subst hv'
      rw [BC.Operand.subst] at hcode
      have he := Program.operand_erasure_inv hcode
      dsimp at he
      clear hcode
      subst op_l
      simpa only [CodeOpTransfer, OpTransfer, BC.Operand.subst] using
        (weak_move_transfer hs hEnv hp hm hc hw).unghost
  | copy hop hp₀ hc hshc hΩ =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hΩ
      rw [BC.Operand.subst] at hcode
      have he := Program.operand_erasure_inv hcode
      dsimp at he
      clear hcode
      subst op_l
      obtain ⟨π', hp⟩ := Place.unghost hp₀
      obtain ⟨π_l, w, hπ, hp_l, hr_l, hrel⟩ := place_related hp hEnv
      obtain ⟨w', hc_l, he'⟩ := hc.toLLBC hs.1.tyVarsWf.typesClosed hs.1.declsWf
        (hs.1.read hp.read_at_output) hrel
      simp only [Capa.toLLBC] at hp_l
      exact ⟨w', Ω_l, .copy rfl hp_l hc_l rfl, he', hEnv, EnvEvolution.refl hEnv⟩
  | lit hop hv hΩ =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hv; subst hΩ
      rw [BC.Operand.subst] at hcode
      have he := Program.operand_erasure_inv hcode
      dsimp at he
      clear hcode
      subst op_l
      exact ⟨_, Ω_l, .lit rfl rfl rfl, .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | literalValue hop hv hΩ =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hv; subst hΩ
      rw [BC.Operand.subst] at hcode
      have he := Program.operand_erasure_inv hcode
      dsimp at he
      clear hcode
      subst op_l
      exact ⟨_, Ω_l, .lit rfl rfl rfl, .lit rfl rfl, hEnv, EnvEvolution.refl hEnv⟩
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hv
      rw [BC.Operand.subst] at hcode
      have hobs := Program.operand_erasure_inv hcode
      obtain ⟨ops_l, rfl, hcodes⟩ := hobs
      have hs₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ hs
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol, hstack⟩ :=
        code_sequence henvs hvalues hcodes
          (fun i hi hstate => ((hsteps i hi).weak_preserves hstate).1) ih hs₀ hEnv₀
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.tuple ws, Λ, .tuple rfl rfl heval, ?_, hfinal, hevol⟩
      rw [ToLLBC.cases_iff]
      exact ⟨ws, rfl, hvals⟩
  | @cons Ω op v Ω' T n αs τs ops vs τf Ωs Td
      hop hv hd hn hα hτ hal hargs henvs hstart hend hvalues hsteps heq hlen hfields ih =>
      intro op_l hcode Ω_l hs hEnv
      subst hop; subst hv
      rw [BC.Operand.subst] at hcode
      have hobs := Program.operand_erasure_inv hcode
      obtain ⟨αs_l, τs_l, ops_l, rfl, hα_l, htypes, hcodes⟩ := hobs
      have hs₀ : LLBC.SimInv D Δ Γ Ωs[0] := hstart ▸ hs
      have hEnv₀ : EnvToLLBC D Δ Ωs[0] Ω_l := hstart ▸ hEnv
      obtain ⟨ws, Λ, heval, hvals, hfinal, hevol, hstack⟩ :=
        code_sequence henvs hvalues hcodes
          (fun i hi hstate => ((hsteps i hi).weak_preserves hstate).1) ih hs₀ hEnv₀
      have hrelτ := Program.erased_list_relation htypes
      have hτ_l : Td.typeVars.length = τs_l.length := by
        exact hτ.trans (by simpa only [List.length_map] using hrelτ.length_eq)
      have hα_l' : Td.lifetimes.length = αs_l.length := by
        exact hα.trans (by simpa only [List.length_map] using hα_l)
      have hsourceArgs : ∀ t ∈ τs.map (BC.Value.subst Δ.layoutSubst),
          t.WellFormed D BC.TyVarCtx.empty := by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact hs.1.tyVarsWf.layout_type hs.1.declsWf (hargs u hu)
      have htargetArgs : ∀ t ∈ τs_l, t.WellFormed D BC.TyVarCtx.empty := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        have hi' : i < (τs.map (BC.Value.subst Δ.layoutSubst)).length := by
          rw [hrelτ.length_eq]
          exact hi
        exact Program.value_wf_of_erasure hs.1.declsWf
          (hsourceArgs _ (List.getElem_mem hi')) (hrelτ.get hi' hi)
      have hheader : (BC.Value.adt T (((αs.map Δ.layoutSubst.lft).map some).map BC.LftVar.ofOpt)
          (τs.map (BC.Value.subst Δ.layoutSubst))).WellFormedLayout D BC.TyVarCtx.empty :=
        BC.Value.WellFormedLayout.adt_iff.mpr
          ⟨⟨Td, hd, by simpa only [List.length_map] using hα,
            by simpa only [List.length_map] using hτ⟩, fun t ht => (hsourceArgs t ht).toLayout, by
              simp only [List.map_map, List.mem_map]
              rintro _ ⟨a, -, rfl⟩
              exact BC.LftVar.LC_free _ _⟩
      have hheader' : (BC.Value.adt T ((αs_l.map some).map BC.LftVar.ofOpt) τs_l).WellFormedLayout D
          BC.TyVarCtx.empty :=
        BC.Value.WellFormedLayout.adt_iff.mpr
          ⟨⟨Td, hd, by simpa only [List.length_map] using hα_l', hτ_l⟩,
            fun t ht => (htargetArgs t ht).toLayout, by
              simp only [List.map_map, List.mem_map]
              rintro _ ⟨a, -, rfl⟩
              exact BC.LftVar.LC_free _ _⟩
      have hshapes : (τs.map (BC.Value.subst Δ.layoutSubst)).map BC.Value.shape =
          τs_l.map BC.Value.shape := by
        apply List.ext_getElem
        · simpa using hrelτ.length_eq
        · intro i hi hi'
          simp only [List.getElem_map]
          have hi₀ : i < (τs.map (BC.Value.subst Δ.layoutSubst)).length := by
            simpa only [List.length_map] using hi
          have he := hrelτ.get hi₀ (by simpa only [List.length_map] using hi')
          simpa only [List.get_eq_getElem, List.getElem_map] using
            Program.value_shape_of_erasure hs.1.declsWf (hsourceArgs _ (List.getElem_mem hi₀)) he
      have hfieldEq : Td.fieldTypes n ((αs.map Δ.layoutSubst.lft).map some)
          (τs.map (BC.Value.subst Δ.layoutSubst)) (Td.existsArgs n none) =
            τf.map (BC.Value.subst Δ.layoutSubst) := by
        have hx : (Td.existsArgs n none).map (Option.map Δ.layoutSubst.lft) =
            Td.existsArgs n none := by
          simp [BC.TypeDecl.existsArgs]
        rw [← hx, ← fieldTypes_operand_subst hs.1.declsWf hd (by omega), heq]
      have hflen : (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none)).length = τf.length := by
        have he : (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none)).length =
            (Td.fieldTypes n ((αs.map Δ.layoutSubst.lft).map some)
              (τs.map (BC.Value.subst Δ.layoutSubst)) (Td.existsArgs n none)).length := by
          simp [BC.TypeDecl.fieldTypes]
        simpa only [hfieldEq, List.length_map] using he
      have hwslen : ws.length = (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none)).length :=
        hvals.length_eq.symm.trans (hlen.trans hflen.symm)
      have hcompat : ∀ i (hi : i < ws.length),
          ws[i].Compatible D (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none))[i] := by
        intro i hi
        have hiv : i < vs.length := by rw [hvals.length_eq]; exact hi
        have hif : i < τf.length := by omega
        have hif' : i < (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none)).length := by omega
        have hif₀ : i < (Td.fieldTypes n ((αs.map Δ.layoutSubst.lft).map some)
            (τs.map (BC.Value.subst Δ.layoutSubst)) (Td.existsArgs n none)).length := by
          rw [hfieldEq, List.length_map]
          exact hif
        have hc := fieldTypes_compat_layout hs.1.declsWf hd hheader hheader' hshapes i hif₀ hif'
        have hc' : BC.Compat D (τf[i].subst Δ.layoutSubst)
            (Td.fieldTypes n (αs_l.map some) τs_l (Td.existsArgs n none))[i] := by
          simpa only [hfieldEq, List.getElem_map] using hc
        have hvField := hstack.1.held (List.getElem_mem hiv)
        obtain ⟨μ, hl, hm⟩ := CompatType.toLLBC_weak hs.1.declsWf hs.1.tyVarsWf
          hvField (hfields i hiv) (hvals.get hiv hi)
        exact ⟨μ, hl, hm.trans hc'⟩
      have hAnn : List.Forall₂ (fun t t' => BC.Compat D (t.subst Δ.layoutSubst) t') τs τs_l := by
        apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hrelτ.length_eq)
        intro i hi hi'
        have hi₀ : i < (τs.map (BC.Value.subst Δ.layoutSubst)).length := by simpa using hi
        have he := hrelτ.get hi₀ hi'
        simp only [List.get_eq_getElem, List.getElem_map] at he
        exact Program.value_compat_of_erasure hs.1.declsWf
          (hs.1.tyVarsWf.layout_type hs.1.declsWf (hargs _ (List.getElem_mem hi))) he
      rw [hend] at hfinal
      rw [hstart, hend] at hevol
      refine ⟨.adt T n τs_l ws, Λ, ?_, ?_, hfinal, hevol⟩
      · exact .cons rfl hd hn hα_l' hτ_l heval rfl
          (hvals.length_eq.symm.trans (hlen.trans hflen.symm)) hcompat rfl
      · rw [ToLLBC.cases_iff]
        exact ⟨τs_l, ws, rfl, hAnn, hvals⟩

end OperandSimulation

theorem EvalOp.literal_code_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {op op_l : BC.Operand} {lv : BC.Literal.Val}
    (h : EvalOp D Δ Γ Ω op (.lit none ⟨false, lv⟩) Ω')
    (hcode : Program.eraseOp (op.subst Δ.layoutSubst) = Program.eraseOp op_l)
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.EvalOp D Ω_l op_l (.lit lv) Ω'_l ∧
      EnvToLLBC D Δ Ω' Ω'_l ∧ LLBC.SimInv D Δ Γ Ω' := by
  obtain ⟨w, Ω'_l, he, hv, hrel, hevol⟩ :=
    OperandSimulation.weak_evalOp_code_transfer h op_l hcode hs hEnv
  rw [ToLLBC.cases_iff] at hv
  subst w
  exact ⟨Ω'_l, he, hrel, WeakOperands.tail_lit (h.weak_preserves hs).1⟩

end BorrowCheck.LLBCA

end
