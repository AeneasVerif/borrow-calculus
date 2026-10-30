module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def entryRoot (locals args i : Nat) : Nat :=
  if i < args then locals + i else locals + i + 1

private theorem lookup_values (Ω : Env) (i : Nat) :
    (Ω.bindings.map Prod.snd)[i]? = Ω.lookup i := by
  simp [Env.lookup]

theorem entry_lookup {Ω Ω' : Env} {locals args rest : List Value} {out : Value}
    (hsource : Ω.bindings.map Prod.snd = args ++ rest)
    (htarget : Ω'.bindings.map Prod.snd = locals ++ (args ++ out :: rest))
    (i : Nat) :
    Ω'.lookup (entryRoot locals.length args.length i) = Ω.lookup i := by
  rw [← lookup_values, ← lookup_values, hsource, htarget]
  by_cases hi : i < args.length
  · rw [entryRoot, if_pos hi, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  · rw [entryRoot, if_neg hi, List.getElem?_append_right (by omega)]
    have hsub : locals.length + i + 1 - locals.length = i + 1 := by omega
    rw [hsub, List.getElem?_append_right (by omega)]
    have hsub' : i + 1 - args.length = (i - args.length) + 1 := by omega
    rw [hsub', List.getElem?_cons_succ, List.getElem?_append_right (by omega)]

private theorem read_root_nonempty {root v : Value} {P : PathElems}
    (h : Read root P v) (hv : v.loans ≠ []) : root.loans ≠ [] := by
  intro hnil
  cases heq : v.loans with
  | nil => exact hv heq
  | cons ℓ ls =>
      have hm := h.loans_subset ℓ (by simp [heq])
      simp [hnil] at hm

/-- The real call-entry split inserts a local prefix and one output bottom;
    it neither drops nor duplicates the held arguments or the caller suffix. -/
theorem entry_reads {Ω Ω' : Env} {locals args rest : List Value} {out : Value}
    (hsource : Ω.bindings.map Prod.snd = args ++ rest)
    (htarget : Ω'.bindings.map Prod.snd = locals ++ (args ++ out :: rest))
    (hlocal : ∀ v ∈ locals, v.loans = []) (hout : out.loans = []) :
    (∀ {π v}, EnvRead Ω π v →
      EnvRead Ω' (rootPath (entryRoot locals.length args.length) π) v) ∧
    (∀ {π v}, v.loans ≠ [] → EnvRead Ω' π v →
      ∃ π₀, EnvRead Ω π₀ v ∧
        rootPath (entryRoot locals.length args.length) π₀ = π) := by
  constructor
  · intro π v hr
    cases hr with
    | base hlookup hread =>
        exact .base ((entry_lookup hsource htarget π.pos).trans hlookup) hread
  · intro π v hv hr
    cases hr with
    | @base root hlookup hread =>
        have hnon := read_root_nonempty hread hv
        have hlookup' : (locals ++ (args ++ out :: rest))[π.pos]? = some root := by
          rw [← htarget, lookup_values]
          exact hlookup
        have hlow : locals.length ≤ π.pos := by
          by_contra hn
          have hi : π.pos < locals.length := by omega
          rw [List.getElem?_append_left hi] at hlookup'
          exact hnon (hlocal root (List.mem_of_getElem? hlookup'))
        have hnotout : π.pos ≠ locals.length + args.length := by
          intro heq
          rw [heq, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_append_right (by omega)] at hlookup'
          have hroot : out = root := by simpa using hlookup'
          exact hnon (hroot ▸ hout)
        obtain ⟨i, hi⟩ : ∃ i, entryRoot locals.length args.length i = π.pos := by
          by_cases harg : π.pos < locals.length + args.length
          · refine ⟨π.pos - locals.length, ?_⟩
            rw [entryRoot, if_pos (by omega)]
            omega
          · refine ⟨π.pos - locals.length - 1, ?_⟩
            rw [entryRoot, if_neg (by omega)]
            omega
        refine ⟨⟨i, π.projs⟩, .base ?_ hread, ?_⟩
        · rw [← entry_lookup hsource htarget i, hi]
          exact hlookup
        · exact congrArg (fun j => (⟨j, π.projs⟩ : Path)) hi

private theorem read_bot_none {τ : BC.Value} {P : PathElems} {v : Value}
    (hr : Read (.bot none τ) P v) : v = .bot none τ := by
  cases hr with
  | base hp hv => exact hv
  | var hv => cases hv
  | derefBox hv => cases hv
  | derefMutBorrow hv => cases hv
  | cyclicMutBorrow hv => cases hv
  | virtualMutLoan hv => cases hv
  | fakeMutLoan hv => cases hv
  | bot hv => cases hv
  | shrLoan hv => cases hv
  | activatedResBorrow hv => cases hv
  | resLoan hv => cases hv
  | activatedResLoan hv => cases hv
  | ghost hv => cases hv
  | cyclicResLoan hv => cases hv
  | fieldTuple hv => cases hv
  | fieldAdt hv => cases hv
  | ifThenElse hv => cases hv

/-- Every non-bottom physical read after inserting local/output bottoms has
    an unchanged source value. Layout annotations are not physical children. -/
theorem entry_nonbottom_read_origin {Ω Ω' : Env}
    {locals args rest : List Value} {out v : Value} {π : Path}
    (hsource : Ω.bindings.map Prod.snd = args ++ rest)
    (htarget : Ω'.bindings.map Prod.snd = locals ++ (args ++ out :: rest))
    (hlocal : ∀ w ∈ locals, ∃ τ, w = .bot none τ)
    (hout : ∃ τ, out = .bot none τ)
    (hv : ∀ τ, v ≠ .bot none τ) (hr : EnvRead Ω' π v) :
    ∃ π₀, EnvRead Ω π₀ v := by
  cases hr with
  | @base root hl hread =>
      have hm : root ∈ locals ++ (args ++ out :: rest) := by
        rw [← htarget]
        exact List.mem_of_getElem? ((lookup_values Ω' π.pos).trans hl)
      have hs : root ∈ args ++ rest := by
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with hm | hm | rfl | hm
        · obtain ⟨τ, rfl⟩ := hlocal root hm
          exact (hv τ (read_bot_none hread)).elim
        · exact List.mem_append_left _ hm
        · obtain ⟨τ, rfl⟩ := hout
          exact (hv τ (read_bot_none hread)).elim
        · exact List.mem_append_right _ hm
      rw [← hsource] at hs
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      exact ⟨⟨i, π.projs⟩, .base ((lookup_values Ω i).symm.trans hi) hread⟩

/-- `entry_nonbottom_read_origin`, with the source path relocated onto the target path. -/
theorem entry_nonbottom_read_origin_path {Ω Ω' : Env}
    {locals args rest : List Value} {out v : Value} {π : Path}
    (hsource : Ω.bindings.map Prod.snd = args ++ rest)
    (htarget : Ω'.bindings.map Prod.snd = locals ++ (args ++ out :: rest))
    (hlocal : ∀ w ∈ locals, ∃ τ, w = .bot none τ)
    (hout : ∃ τ, out = .bot none τ)
    (hv : ∀ τ, v ≠ .bot none τ) (hr : EnvRead Ω' π v) :
    ∃ π₀, EnvRead Ω π₀ v ∧ rootPath (entryRoot locals.length args.length) π₀ = π := by
  cases hr with
  | @base root hlookup hread =>
      have hlookup' : (locals ++ (args ++ out :: rest))[π.pos]? = some root := by
        rw [← htarget, lookup_values]
        exact hlookup
      have hlow : locals.length ≤ π.pos := by
        by_contra hn
        have hi : π.pos < locals.length := by omega
        rw [List.getElem?_append_left hi] at hlookup'
        obtain ⟨τ, rfl⟩ := hlocal root (List.mem_of_getElem? hlookup')
        exact hv τ (read_bot_none hread)
      have hnotout : π.pos ≠ locals.length + args.length := by
        intro heq
        rw [heq, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_right (by omega)] at hlookup'
        have hroot : out = root := by simpa using hlookup'
        obtain ⟨τ, hτ⟩ := hout
        rw [hτ] at hroot
        subst hroot
        exact hv τ (read_bot_none hread)
      obtain ⟨i, hi⟩ : ∃ i, entryRoot locals.length args.length i = π.pos := by
        by_cases harg : π.pos < locals.length + args.length
        · refine ⟨π.pos - locals.length, ?_⟩
          rw [entryRoot, if_pos (by omega)]
          omega
        · refine ⟨π.pos - locals.length - 1, ?_⟩
          rw [entryRoot, if_neg (by omega)]
          omega
      refine ⟨⟨i, π.projs⟩, .base ?_ hread, ?_⟩
      · rw [← entry_lookup hsource htarget i, hi]
        exact hlookup
      · exact congrArg (fun j => (⟨j, π.projs⟩ : Path)) hi

end BorrowCheck.LLBCA.Call

end
