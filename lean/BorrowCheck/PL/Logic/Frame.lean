module

public import BorrowCheck.PL.Logic.Heap
public import BorrowCheck.PL.Frame

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.BI.BigSepL Std

section

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : BC.DeclCtx}

theorem stateInterp_push_frame {H : Heap} {Ω : Env} :
    ⊢@{IProp GF} stateInterp D ⟨H, Ω⟩ -∗ curEnv Ω ==∗
      stateInterp D ⟨H, .frame :: Ω⟩ ∗ curEnv (.frame :: Ω) := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp curEnv
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hcur
  imod ghost_var_update_halves (EnvElem.frame :: Ω) _ _ _ $$ Henv Hcur with ⟨Henv, Hcur⟩
  imodintro
  iframe Hcur Henv
  iexists m
  iframe Hauth
  isplitr [HL]
  · ipureintro
    exact ⟨hok.deep, hok.read, fun π k v h ha x hx => hok.heap π k v h ha x (by simpa using hx),
      fun x b hx => hok.envDom x b (by simpa using hx),
      ⟨fun x b hx => hok.bound.1 x b (by simpa using hx), by simpa [boundIds] using hok.bound.2⟩,
      fun id c h => let ⟨h₁, h₂, h₃⟩ := hok.tok id c h; ⟨h₁, fun x hx => h₂ x (by simpa using hx), h₃⟩⟩
  · iapply layoutInterp_congr (S := ⟨H, Ω⟩) (S' := ⟨H, .frame :: Ω⟩) rfl $$ HL

theorem stateInterp_alloc_stack {H : Heap} {Ω : Env} {x : String} {id_block : BlockId}
    {v : Value} {τ : BC.Ty} (hfresh : id_block ∉ H.dom) (hlay : v.HasLayout D τ)
    (hwf : τ.WellFormed D .empty) (hvl : v.Laid D) :
    ⊢@{IProp GF} stateInterp D ⟨H, Ω⟩ -∗ curEnv Ω ==∗
      stateInterp D ⟨H.update id_block (.value v), .binding x id_block :: Ω⟩ ∗
      curEnv (.binding x id_block :: Ω) ∗ pointsTo .stack ⟨id_block, []⟩ v ∗
      blockLayout id_block τ := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp curEnv pointsTo cellAt cellsAuth
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hcur
  obtain ⟨hnone, hok'⟩ := hok.alloc (v := v) (k := .stack)
    (Ω' := .binding x id_block :: Ω) hfresh rfl
    (by
      intro π k w h ha y hy
      rcases List.mem_cons.mp hy with heq | hy
      · exact hfresh ((EnvElem.binding.inj heq).2 ▸ hok.block_mem_dom h)
      · exact hok.heap π k w h ha y hy)
    (by intro h; cases h)
    (by
      intro y b hy
      rcases List.mem_cons.mp hy with heq | hy
      · exact Or.inl (EnvElem.binding.inj heq).2
      · exact Or.inr (hok.envDom y b hy))
    (by
      refine ⟨fun y j hy => ?_, ?_⟩
      · rcases List.mem_cons.1 hy with e | hy
        · cases e; exact ⟨v, Heap.lookup_update_self _ _ _⟩
        · obtain ⟨w, hw⟩ := hok.bound.1 y j hy
          exact HeapKeeps.update_value H id_block v j w hw
      · refine List.nodup_cons.2 ⟨fun hm => ?_, hok.bound.2⟩
        obtain ⟨y, hy⟩ := mem_boundIds.1 hm
        exact hfresh (hok.envDom y id_block hy))
    (fun y b hy => by
      rcases List.mem_cons.1 hy with e | hy
      · exact .inl (EnvElem.binding.inj e).2
      · exact .inr hy)
  imod ghost_map_insert (pathKey ⟨id_block, []⟩) (CellKind.stack, Cell.val v) hnone $$ Hauth
    with ⟨Hauth, Hpt⟩
  imod ghost_var_update_halves (EnvElem.binding x id_block :: Ω) _ _ _ $$ Henv Hcur
    with ⟨Henv, Hcur⟩
  imod layoutInterp_alloc (S := ⟨H, Ω⟩) (Ω := .binding x id_block :: Ω) hfresh hlay hwf hvl $$ HL
    with ⟨HL, Hl⟩
  imodintro
  iframe Hcur Hpt Henv Hl
  iexists _
  iframe Hauth HL
  ipureintro
  exact hok'

def frameCells (E : Env) (vars : List (String × Value)) : IProp GF :=
  iprop([∗list] p ∈ vars, ∃ id_block, ⌜E.lookup p.1 = some id_block⌝ ∗
    pointsTo .stack ⟨id_block, []⟩ p.2)

theorem allocFrame_law {S S' : State} {vars : List (String × Value)}
    (h : AllocFrame S vars S') (hnodup : (vars.map Prod.fst).Nodup)
    (hlay : ∀ p ∈ vars, ∃ τ, p.2.HasLayout D τ ∧ τ.WellFormed D .empty)
    (hlaid : ∀ p ∈ vars, p.2.Laid D) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv S.env ==∗
      stateInterp D S' ∗ curEnv S'.env ∗ frameCells S'.env vars := by
  induction h with
  | empty hS hvars hS' =>
    subst hS hvars hS'
    iintro HS Hcur
    imod stateInterp_push_frame $$ HS Hcur with ⟨HS, Hcur⟩
    imodintro
    iframe HS Hcur
    unfold frameCells
    iapply bigSepL_nil.2
    iempintro
  | @cons S S'' vars vars' H H' H'' Ω Ω' Ω'' x v id_block hS hvars _ hfresh hH'' hΩ'' hS'' ih =>
    subst hS hvars hH'' hΩ'' hS''
    have hnodup' : (vars'.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hx : ∀ p ∈ vars', p.1 ≠ x := by
      intro p hp heq
      have hmem : p.1 ∈ vars'.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [heq] at hmem
      exact (List.nodup_cons.mp hnodup).1 hmem
    obtain ⟨τ, hl, hwf⟩ := hlay (x, v) List.mem_cons_self
    iintro HS Hcur
    imod ih hnodup' (fun p hp => hlay p (List.mem_cons_of_mem _ hp))
      (fun p hp => hlaid p (List.mem_cons_of_mem _ hp)) $$ HS Hcur with ⟨HS, Hcur, Hcells⟩
    imod stateInterp_alloc_stack (x := x) (v := v) hfresh hl hwf
      (hlaid (x, v) List.mem_cons_self) $$ HS Hcur
      with ⟨HS, Hcur, Hpt, _⟩
    imodintro
    iframe HS Hcur
    unfold frameCells
    iapply bigSepL_cons.2
    isplitl [Hpt]
    · iexists id_block
      iframe Hpt
      ipureintro
      simp [Env.lookup]
    · iapply (bigSepL_mono ?_) $$ Hcells
      intro k p hk
      have hp : p.1 ≠ x := hx p (List.mem_of_getElem? hk)
      iintro ⟨%b, %hb, Hp⟩
      iexists b
      iframe Hp
      ipureintro
      simp [Env.lookup, hp, hb]

theorem stateInterp_pop_env {H : Heap} {e : EnvElem} {Ω : Env} :
    ⊢@{IProp GF} stateInterp D ⟨H, e :: Ω⟩ -∗ curEnv (e :: Ω) ==∗
      stateInterp D ⟨H, Ω⟩ ∗ curEnv Ω := by
  rw [stateInterp_eq, stateInterp_eq]
  unfold heapInterp curEnv
  iintro ⟨%m, Hauth, %hok, Henv, HL⟩ Hcur
  imod ghost_var_update_halves Ω _ _ _ $$ Henv Hcur with ⟨Henv, Hcur⟩
  imodintro
  iframe Hcur Henv
  iexists m
  iframe Hauth
  isplitr [HL]
  · ipureintro
    exact ⟨hok.deep, hok.read,
      fun π k v h ha x hx => hok.heap π k v h ha x (List.mem_cons_of_mem _ hx),
      fun x b hx => hok.envDom x b (List.mem_cons_of_mem _ hx),
      ⟨fun x b hx => hok.bound.1 x b (List.mem_cons_of_mem _ hx),
        by cases e with
        | binding => exact (List.nodup_cons.1 (by simpa [boundIds] using hok.bound.2)).2
        | frame => simpa [boundIds] using hok.bound.2⟩,
      fun id c h => let ⟨h₁, h₂, h₃⟩ := hok.tok id c h; ⟨h₁, fun x hx => h₂ x (List.mem_cons_of_mem _ hx), h₃⟩⟩
  · iapply layoutInterp_congr (S := ⟨H, e :: Ω⟩) (S' := ⟨H, Ω⟩) rfl $$ HL

def topBlocks : Env → List BlockId
  | [] => []
  | .frame :: _ => []
  | .binding _ id_block :: Ω => id_block :: topBlocks Ω

theorem popFrame_law {S S' : State} (h : PopFrame S S') :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv S.env -∗
      ([∗list] id_block ∈ topBlocks S.env, ∃ v, pointsTo .stack ⟨id_block, []⟩ v) ==∗
      stateInterp D S' ∗ curEnv S'.env := by
  induction h with
  | frame hS hS' =>
    subst hS hS'
    iintro HS Hcur _
    iapply stateInterp_pop_env $$ HS Hcur
  | @binding S S' H H' H'' Ω Ω' x id_block hS hpop hH'' hS' ih =>
    subst hS hH'' hS'
    iintro HS Hcur Hcells
    simp only [topBlocks]
    icases +keep stateInterp_boundOk $$ HS with %hb
    have hn : (id_block :: boundIds Ω).Nodup := by simpa [boundIds] using hb.2
    have hsuf := (popFrame_boundOk hpop ⟨fun y j hy => hb.1 y j (List.mem_cons_of_mem _ hy),
      (List.nodup_cons.1 hn).2⟩).2
    have hnb : ∀ y, EnvElem.binding y id_block ∉ Ω' := fun y hy =>
      (List.nodup_cons.1 hn).1 ((boundIds_suffix hsuf).subset (mem_boundIds.2 ⟨y, hy⟩))
    icases bigSepL_cons.1 $$ Hcells with ⟨⟨%v, Hpt⟩, Hcells⟩
    imod stateInterp_pop_env $$ HS Hcur with ⟨HS, Hcur⟩
    imod ih $$ HS Hcur Hcells with ⟨HS, Hcur⟩
    imod (pointsTo_free (D := D) (k := CellKind.stack) hnb (by decide)) $$ HS Hpt with HS
    imodintro
    iframe HS Hcur

end

end BorrowCheck.PL.Logic

end
