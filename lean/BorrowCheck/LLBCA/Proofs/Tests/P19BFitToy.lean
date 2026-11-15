/-
  Scratch (never imported, never committed). Toy check of the key structural claim of
  proposal P19B-1: a value-indexed, fold-agnostic fit relation whose type-type premises are
  plain subtyping is closed under right-composition with plain subtyping *by induction on
  the subtyping derivation*, Trans included, without any cut lemma.
-/

namespace P19BToy

inductive Ty where
  | ref (n : Nat)          -- `&n`; `ref n ≤ ref m` iff `m ≤ n`
  | folded                 -- `S⟨⟩`
  | cons (t : Ty)          -- `S{t}` (field type, instance lifetime inside `t`)
  | loan (t : Ty)          -- `mut_loan _ t`
  | bot

inductive Sub : Ty → Ty → Prop where
  | refl : Sub t t
  | trans : Sub a b → Sub b c → Sub a c
  | ref : m ≤ n → Sub (.ref n) (.ref m)
  | cons : Sub a b → Sub (.cons a) (.cons b)
  | loanRight : Sub a b → Sub a (.loan b)
  | loanSame : Sub a b → Sub (.loan a) (.loan b)
  | deadLeft : Sub a b → Sub (.loan a) b
  | bot : Sub a .bot

inductive Val where
  | ref (n : Nat)
  | node (folded : Bool) (h : Nat) (field : Val)   -- instance lifetime / hidden list `h`
  | ml (t : Ty)                                    -- a loan node: plain at the node

/-- Fit. `hidden` is the hidden set; `Unpack`'s lower bounds are elided in the toy. -/
inductive Fit (hidden : Nat → Prop) : Val → Ty → Prop where
  | ref : m ≤ n → Fit hidden (.ref n) (.ref m)
  | cons : Fit hidden f t → Fit hidden (.node b h f) (.cons t)          -- same status or Unpack
  | pack : hidden h → Fit hidden f (.ref h) → Fit hidden (.node b h f) .folded
  | loanRight : Fit hidden v t → Fit hidden v (.loan t)
  | ml : Sub (.loan t) t' → Fit hidden (.ml t) t'
  | bot : Fit hidden v .bot

theorem Fit.sub {hidden : Nat → Prop} {t t' : Ty} (hs : Sub t t') :
    ∀ {v : Val}, Fit hidden v t → Fit hidden v t' := by
  induction hs with
  | refl => exact fun h => h
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)
  | ref hle =>
      intro v h
      cases h with
      | ref h' => exact .ref (Nat.le_trans hle h')
      | ml hs' => exact .ml (.trans hs' (.ref hle))
  | @cons a b hab ih =>
      intro v h
      cases h with
      | cons hf => exact .cons (ih hf)
      | ml hs' => exact .ml (.trans hs' (.cons hab))
  | loanRight _ ih => exact fun h => .loanRight (ih h)
  | @loanSame a b hab ih =>
      intro v h
      cases h with
      | loanRight hf => exact .loanRight (ih hf)
      | ml hs' => exact .ml (.trans hs' (.loanSame hab))
  | @deadLeft a b hab ih =>
      intro v h
      cases h with
      | loanRight hf => exact ih hf
      | ml hs' => exact .ml (.trans hs' (.deadLeft hab))
  | bot => exact fun _ => .bot

/-- The `not_hideCut` shape: pack (fold at a hidden `h`), then a plain loan anticipation. -/
example : Fit (· = 7) (.node false 7 (.ref 7)) (.loan .folded) :=
  Fit.sub (.loanRight .refl) (.pack rfl (.ref (Nat.le_refl 7)))

end P19BToy
