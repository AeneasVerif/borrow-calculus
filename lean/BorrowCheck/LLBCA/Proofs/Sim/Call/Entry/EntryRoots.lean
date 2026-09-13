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

end BorrowCheck.LLBCA.Call

end
