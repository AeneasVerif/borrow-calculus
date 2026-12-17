module

public import BorrowCheck.BL.Logic.ModelLdOwnDrop

@[expose] public noncomputable section

/-! The world steps on `RegLR`: `kill` (`LStep.kill`, guarded at the registry's real log `ls.Lg = LJ (IssF J)`)
    and `constrain` (`LStep.constrain`); the table, the certificates, the log, the epoch and the route stay. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

/-- A step of the world alone, as a frame-preserving update of `RegLR`. -/
theorem regLR_world (R : IReq interp) {w v : W} {O : Finset (End C)} (hwv : IWorld.le w v)
    (hstep : ∀ ls : LSt W C, ls.st.w = w → ls.st.O = O → LInvV ls → LStep ls (ls.withSt { ls.st with w := v }))
    (hX : ∀ ls : LSt W C, ls.st.w = w → ls.st.O = O → LInvV ls →
      RegX.X (GF := GF) ls.st ⊢ |==> RegX.X { ls.st with w := v }) :
    RegLR interp w O ⊢ |==> RegLR interp v O := by
  unfold RegLR
  iintro ⟨%ls, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩
  obtain ⟨hw, hO, hL, hA, hI, hF, hE, hE1⟩ := hh
  have hst := hstep ls hw hO hL
  subst hw
  set st' : St W C := { ls.st with w := v }
  have hc := contents_mono (interp := interp) (w := ls.st.w) (v := v) (st := ls.st) (st' := st') rfl
    fun _ _ _ _ _ _ => R.mono hwv
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := .rfl
  have hx : RegX.X (GF := GF) st' ⊢ RegX.X (ls.withSt st').st := .rfl
  icases hG $$ HGR with HGR
  imod (hX ls rfl hO hL) $$ HX with HX
  icases hx $$ HX with HX
  ihave Hc := hc $$ Hc
  have hc2 : contents interp v st' ⊢ contents interp v (ls.withSt st').st := .rfl
  icases hc2 $$ Hc with Hc
  imodintro
  iexists ls.withSt st', H, V, Z, J, E
  iframe HH HV HZ HJ HE HGR Hc HX
  ipureintro
  refine ⟨rfl, hO, theorem_N hL hst, ⟨fun s r p hp => ?_, hA.view⟩, hI, hF, hE, hE1⟩
  obtain ⟨i, hi, h1, h2, h4⟩ := hA.hole s r p hp
  exact ⟨i, hi, h1, h2, h4.imp_right fun ⟨a, k, b⟩ => ⟨a, k, IWorld.le_trans b hwv⟩⟩

/-- `constrain` at a live lower atom. -/
theorem regLR_constrain (R : IReq interp) {w : W} {O : Finset (End C)} {a b : Atom} (hb : ¬ dead w b)
    (hX : ∀ ls : LSt W C, ls.st.w = w → ls.st.O = O → LInvV ls →
      RegX.X (GF := GF) ls.st ⊢ |==> RegX.X (ls.st.constrain a b)) :
    RegLR interp w O ⊢ |==> RegLR interp (IWorld.constrain w a b) O :=
  regLR_world R (IWorld.le_constrain hb)
    (fun ls hw hO hL => by subst hw; exact .constrain a b hb)
    (fun ls hw hO hL => by subst hw; exact hX ls rfl hO hL)

end Lodger

end BorrowCheck.BL.Islands2
