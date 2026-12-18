module

public import BorrowCheck.BL.Sem.LdFreshFactsAtLoc
public import BorrowCheck.BL.Spec.LdEvLe

@[expose] public noncomputable section

/-! L4, located (`ld7`, Route S): BC's path on the types, with no condition at its end. The index counts the live
    owners entered before the next projection or the end: a walk with the same index lends over an owner exactly
    where BC's place ends at it. A pointee is asked not hollow only behind a reference. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open ResCore
open Worlds (dead)

section Pure

variable {K B : Type} [Leaf K B] {W : Type*} [Worlds W CAtom]

inductive TyCLS (ok : CAtom → Prop) (b : CAtom) (w : W) (kt : Share CAtom K B) :
    List Nat → Bool → List WStep → Share CAtom K B → Share CAtom K B → Prop
  | here {r : Bool} : TyCLS ok b w kt [0] r [] kt (.life .show b kt)
  | tuple {ix : List Nat} {r : Bool} {τs : List (Share CAtom K B)} {i : Nat} {τ τ' : Share CAtom K B} {p : List WStep} :
      τs[i]? = some τ → TyCLS ok b w kt ix false p τ τ' →
      TyCLS ok b w kt (0 :: ix) r (.fld i :: p) (.tuple τs) (.tuple (τs.set i τ'))
  | con {ix : List Nat} {r : Bool} {t : B} {n : Nat} {τs : List (Share CAtom K B)} {i : Nat} {τ τ' : Share CAtom K B}
      {p : List WStep} : τs[i]? = some τ → TyCLS ok b w kt ix false p τ τ' →
      TyCLS ok b w kt (0 :: ix) r (.cfld n i :: p) (.con t n τs) (.con t n (τs.set i τ'))
  | ptr {ix : List Nat} {r : Bool} {t : B} {τ τ' : Share CAtom K B} {p : List WStep} :
      (Leaf.isRef (K := K) t = true → τ.hollow (dead w) = false) →
      TyCLS ok b w kt ix (Leaf.isRef (K := K) t) p τ τ' → TyCLS ok b w kt (0 :: ix) r (.deref :: p) (.ptr t τ) (.ptr t τ')
  | key {ix : List Nat} {Cτ Pτ Cτ' : Share CAtom K B} {a' : CAtom} {L : Layout B} {p : List WStep} :
      dead w a' = false → ok a' →
      TyCLS ok b w kt ix false p Cτ Cτ' →
      TyCLS ok b w kt (ixUp ix) true p (.life (.edit Cτ Pτ) a' (.none L)) (.life (.edit Cτ' Pτ) a' (.none L))
  | own {ix : List Nat} {r : Bool} {Cτ Pτ κτ Cτ' : Share CAtom K B} {a' : CAtom} {p : List WStep} :
      dead w a' = false → ok a' →
      κτ.isNone = false → TyCLS ok b w kt ix false p Cτ Cτ' →
      TyCLS ok b w kt (ixUp ix) r p (.life (.edit Cτ Pτ) a' κτ) (.life (.edit Cτ' Pτ) a' κτ)
  | lendR {ix : List Nat} {r : Bool} {s : CAtom} {τ τ' : Share CAtom K B} {p : List WStep} : TyCLS ok b w kt ix r p τ τ' →
      TyCLS ok b w kt ix r p (.life .show s τ) (.life .show s τ')
  | loanR {ix : List Nat} {r : Bool} {t : CAtom} {τ τ' : Share CAtom K B} {p : List WStep} : dead w t →
      TyCLS ok b w kt ix r p τ τ' → TyCLS ok b w kt ix r p (.life .none t τ) (.life .none t τ')

end Pure

section BC

open BorrowCheck.BC FromBC

variable [Adts] {Loc : Type} [LocGeom Loc] {W : Type*} [Worlds W CAtom] {ι : Interp CAtom}

theorem tyCLS_of_place {ok : CAtom → Prop} {D : DeclCtx} {Γ : LftCtx} {w : W} (hM : Models ι.lft Γ w)
    (hlv : ∀ a, LftLiveOpt Γ a → dead w (ι.lft a) = false)
    (hok : ∀ a, LftLiveOpt Γ a → ok (ι.lft a)) {τx τ τx' : Ty} {P : List Proj} {Pi : PathElems}
    {α : Lifetime} {k : Capa} (hk : k = .noDerefShr) (hp : Ty.PlaceProj Γ τx P k τ Pi)
    (hw : Ty.Write τx Pi (.shrLoan (some (LftVar.free α)) τ) τx') (hf : τx.Formed D)
    (hv : Ty.ValidLifetimes Γ τx) :
    (∃ ix, ∀ r, TyCLS ok (ι.lft (some α)) w (shareIn ι τ) ix r (wpath P) (shareIn ι τx) (shareIn ι τx')) ∧
      τx'.shape = τx.shape := by
  unfold Ty.ValidLifetimes at hv
  induction hp using Ty.PlaceProj.rec generalizing τx' with
  | base hps hps' =>
    subst hps hps'
    rw [write_nil_inv hw]
    exact ⟨⟨[0], fun _ => by rw [shareIn_shrLoan]; exact .here⟩, by simp [Ty.shape]⟩
  | derefBox hv' hps hps' _ ih =>
    subst hv' hps hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' (by cases hf; assumption) (by simpa [Ty.allLifetimes] using hv)
    exact ⟨⟨0 :: ix, fun r => by
      simpa [shapeOf_eq e₂, wpath] using TyCLS.ptr (r := r) (fun h => by simp [Leaf.isRef] at h) (c _)⟩,
      by simp [e₂, Ty.shape]⟩
  | derefMutBorrow hv' hps hps' _ _ ih =>
    subst hv' hps hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv' hw
    simp only [Ty.allLifetimes] at hv
    obtain ⟨ha, -, hc⟩ := hv
    rcases ha with h | h
    · simp [LftVar.toFree?] at h
    have ha := hlv _ h
    have haok := hok _ h
    obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' (by cases hf; assumption) hc
    refine ⟨⟨0 :: ixUp ix, fun r => ?_⟩, by simp [e₂, Ty.shape]⟩
    simpa [shapeOf_eq e₂, layoutOf_eq e₂, wpath] using
      TyCLS.ptr (r := r) (fun _ => by simp [Share.hollow, ha]) (TyCLS.key ha haok (c false))
  | derefShrBorrow hv' _ hps' _ hk' ih =>
    subst hv' hps'
    subst hk
    rcases hk' with hk' | ⟨_, hk', _⟩ <;> cases hk'
  | enterMutLoan hv' hps' hd _ ih =>
    subst hv' hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv hw
    simp only [Ty.allLifetimes] at hv
    obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' (by cases hf; assumption) hv.2
    exact ⟨⟨ix, fun r => by simpa using TyCLS.loanR (hM.dead hd) (c r)⟩, by simp [e₂, Ty.shape]⟩
  | enterShrLoan hv' hps' _ _ ih =>
    subst hv' hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    simp only [Ty.allLifetimes] at hv
    obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' (by cases hf; assumption) hv.2
    exact ⟨⟨ix, fun r => by simpa [shareIn_shrLoan] using TyCLS.lendR (c r)⟩, by simp [e₂, Ty.shape]⟩
  | enterResLoan hv' hps' hl _ _ ih =>
    subst hv' hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv' hw
    simp only [Ty.allLifetimes] at hv
    cases hf with
    | resLoan _ _ _ hfc _ hsh =>
      obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' hfc hv.2.2.1
      refine ⟨⟨ixUp ix, fun r => ?_⟩, by simp [e₂, Ty.shape]⟩
      rw [shareIn_resLoan hsh, shareIn_resLoan (e₂.trans hsh)]
      exact TyCLS.own (hlv _ (by rw [toFree_bind_free']; exact hl))
        (hok _ (by rw [toFree_bind_free']; exact hl)) rfl (c false)
  | fieldTuple hv' hps hps' hi _ ih =>
    subst hv' hps hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_tuple_inv hi hw
    simp only [Ty.allLifetimes] at hv
    obtain ⟨⟨ix, c⟩, e₂⟩ := ih hk hw' (by cases hf; rename_i h; exact h _ (List.getElem_mem hi))
      (hv _ (List.getElem_mem hi))
    refine ⟨⟨0 :: ix, fun r => ?_⟩, by simp only [Ty.shape]; rw [map_set_getElem _ _ _ hi _ e₂]⟩
    simp only [shareIn_tuple, List.map_set, wpath]
    exact TyCLS.tuple (by simp [hi]) (c false)
  | fieldCons hv' hps hps' hf' _ ih =>
    subst hv' hps hps'
    obtain ⟨υ₁, rfl, hw'⟩ := write_cons_inv hf' hw
    simp only [Ty.allLifetimes] at hv
    obtain ⟨⟨ix, c⟩, -⟩ := ih hk hw' (by cases hf; rename_i h; exact h _ (List.getElem_mem hf'))
      (hv _ (List.getElem_mem hf'))
    refine ⟨⟨0 :: ix, fun r => ?_⟩, by simp [Ty.shape]⟩
    simp only [shareIn_cons, List.map_set, wpath]
    exact TyCLS.con (by simp [hf']) (c false)

theorem tyCLS_of_envPlace {ok : CAtom → Prop} {D : DeclCtx} {Γ : LftCtx} {w : W} (hM : Models ι.lft Γ w)
    (hlv : ∀ a, LftLiveOpt Γ a → dead w (ι.lft a) = false)
    (hok : ∀ a, LftLiveOpt Γ a → ok (ι.lft a)) {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path}
    {α : Lifetime} (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π)
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω') (hf : Env.Formed D Ω) {i : Nat} {τx : Ty}
    (hpos : Ω.pos p.var = some i) (hlk : Ω.lookup i = some τx) (hv : Ty.ValidLifetimes Γ τx) :
    ∃ τx' ix, Ω' = Ω.update i τx' ∧
      ∀ r, TyCLS ok (ι.lft (some α)) w (shareIn ι τ) ix r (wpath p.projs) (shareIn ι τx) (shareIn ι τx') := by
  obtain ⟨hpe, hπ, hpos', hlk', hpp⟩ := hp
  subst hpe hπ
  obtain ⟨hπ', hΩ', hlk'', hw'⟩ := hw
  cases hπ'
  rw [hpos'] at hpos; cases hpos
  rw [hlk'] at hlk; cases hlk
  rw [hlk'] at hlk''
  cases hlk''
  have hlk₀ := hlk'
  simp only [Env.lookup, Option.map_eq_some_iff] at hlk₀
  obtain ⟨⟨y, τy⟩, hm, e⟩ := hlk₀
  cases e
  obtain ⟨⟨ix, c⟩, -⟩ := tyCLS_of_place hM hlv hok rfl hpp hw' (hf y τy (List.mem_of_getElem? hm)) hv
  exact ⟨_, ix, hΩ', c⟩

end BC

end BorrowCheck.BL.RawI
