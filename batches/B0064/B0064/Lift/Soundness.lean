module

public import B0064.Lift.Construction
public import B0064.Basic.SolutionList

@[expose] public section

namespace B0064

open B0040

variable {r p m : ℕ} {L : LinList r} {S : LinSys p} {H : Type*} [Group H]
  {X : LiftVar L S → H} {J : H}

section

variable (hp : 2 ≤ p) (hr : 2 ≤ r) (hm : m = p * r)
include hp hr hm

theorem lift_comm (h : (liftSystem m L S).IsSol X J) (ρ : LiftRow L S) :
    ∀ x ∈ liftRow m ρ, ∀ y ∈ liftRow m ρ, Commute (X x.1) (X y.1) := by
  intro x hx y hy
  rw [← liftSystem_row hp hr hm ρ] at hx hy
  exact h.comm_row ρ x hx y hy

theorem lift_prod (h : (liftSystem m L S).IsSol X J) (ρ : LiftRow L S) :
    ((liftRow m ρ).map fun x => X x.1 ^ x.2.val).prod = J ^ (liftRhs m ρ).val := by
  have e : (((liftSystem m L S).row ρ).map fun x => X x.1 ^ x.2.val).prod =
      J ^ ((liftSystem m L S).rhs ρ).val := h.prod_row ρ
  rw [liftSystem_row hp hr hm ρ] at e
  exact e

theorem liftSystem_copy_isSol (h : (liftSystem m L S).IsSol X J) (d : Aux L) :
    S.IsSol (fun u => X (.copy d u)) (X (.aux d)) := by
  have hpm : p < m := by rw [hm]; nlinarith
  have hpv : ((p : ℕ) : ZMod m).val = p := ZMod.val_natCast_of_lt hpm
  have h1 : (1 : ZMod m).val = 1 := val_one_of (by omega)
  have hD : X (.aux d) ^ p = 1 := by
    have e := lift_prod hp hr hm h (.auxPow d)
    simpa [liftRow, liftRhs, hpv] using e
  refine ⟨fun u => ?_, hD, fun u => ?_, fun ρ x hx y hy => ?_, fun ρ => ?_⟩
  · have e := lift_prod hp hr hm h (.copyPow d u)
    simpa [liftRow, liftRhs, hpv] using e
  · exact lift_comm hp hr hm h (.link d u) (.copy d u, 1) (by simp [liftRow]) (.aux d, 1)
      (by simp [liftRow])
  · exact lift_comm hp hr hm h (.copyRow d ρ) _ (List.mem_append_left _ (List.mem_map_of_mem hx))
      _ (List.mem_append_left _ (List.mem_map_of_mem hy))
  · have e := lift_prod hp hr hm h (.copyRow d ρ)
    have : NeZero p := ⟨by omega⟩
    have hterm : (((S.row ρ).map fun x => (LiftVar.copy (L := L) d x.1, (x.2.val : ZMod m))).map
        fun x => X x.1 ^ x.2.val) = (S.row ρ).map fun x => X (.copy d x.1) ^ x.2.val := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      rw [ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hpm)]
    have hrhs : (liftRhs (L := L) (S := S) m (.copyRow d ρ)).val = 0 := by
      simp [liftRhs]
    rw [hrhs, pow_zero] at e
    show ((S.row ρ).map fun x => X (.copy d x.1) ^ x.2.val).prod = _
    by_cases hb : S.rhs ρ = 0
    · simp only [liftRow, hb, ite_true, List.append_nil, hterm] at e
      rw [e, hb, ZMod.val_zero, pow_zero]
    · simp only [liftRow, hb, ite_false, List.map_append, List.prod_append, hterm,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e
      have hb0 : 0 < (S.rhs ρ).val := Nat.pos_of_ne_zero fun e' => hb ((ZMod.val_eq_zero _).mp e')
      have hbm : (S.rhs ρ).val < m := (ZMod.val_lt _).trans hpm
      rw [val_neg_natCast hb0 hbm, pow_sub _ hbm.le,
        pow_eq_one_of_dvd (show p ∣ m from hm ▸ dvd_mul_right p r) hD, one_mul,
        mul_inv_eq_one] at e
      exact e

theorem liftSystem_sound (h : (liftSystem m L S).IsSol X J) (hd : ∀ d, X (.aux d) = 1) :
    LinList.IsSol L (fun v => X (.var v)) J := by
  have hrm : r < m := by rw [hm]; nlinarith
  have hrv : ((r : ℕ) : ZMod m).val = r := ZMod.val_natCast_of_lt hrm
  have h1 : (1 : ZMod m).val = 1 := val_one_of (by omega)
  have hn1 : (-1 : ZMod m).val = m - 1 := val_neg_one_of (by omega)
  have hocc : ∀ i k, X (.occ i k) = X (.var (consVar L.cons[i] k)) := by
    intro i k
    have e := lift_prod hp hr hm h (.occ i k)
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hd, one_pow, mul_one, h1, hn1, pow_one, ZMod.val_zero, pow_zero] at e
    exact eq_of_mul_pow_pred (by omega) (h.pow_X _) e
  have hvar : ∀ v, X (.var v) ^ r = 1 := by
    intro v
    have e := lift_prod hp hr hm h (.var v)
    simpa [liftRow, liftRhs, hd, hrv] using e
  have hJ : J ^ r = 1 := by
    have e := lift_prod hp hr hm h .root
    simp only [liftRow, liftRhs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hd, one_pow, mul_one, hrv] at e
    exact e.symm
  refine ⟨hvar, hJ, fun v => h.comm_j _, fun c hc => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hc
  have hcons := lift_prod hp hr hm h (.cons ⟨n, hn⟩)
  have hcomm := lift_comm hp hr hm h (.cons ⟨n, hn⟩)
  have hrhs := liftRhs_cons_val (S := S) hr hrm ⟨n, hn⟩
  rw [hrhs] at hcons
  have hocc' := hocc ⟨n, hn⟩
  simp only [liftRow] at hcons hcomm
  show (L.cons[(⟨n, hn⟩ : Fin L.cons.length)]).Holds _ _
  generalize L.cons[(⟨n, hn⟩ : Fin L.cons.length)] = c at hcons hcomm hocc' ⊢
  cases c with
  | zero x =>
    simp only [consPositions, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1,
      pow_one, mul_one, LinCons.rhs, Int.toNat_zero, pow_zero] at hcons
    show X (.var x) = 1
    have e0 : X (.occ ⟨n, hn⟩ 0) = X (.var x) := hocc' 0
    rw [← e0]
    exact hcons
  | tri x y z c =>
    simp only [consPositions, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1,
      pow_one, mul_one, LinCons.rhs, Int.toNat_natCast] at hcons
    have e0 : X (.occ ⟨n, hn⟩ 0) = X (.var x) := hocc' 0
    have e1 : X (.occ ⟨n, hn⟩ 1) = X (.var y) := hocc' 1
    have e2 : X (.occ ⟨n, hn⟩ 2) = X (.var z) := hocc' 2
    have c01 : Commute (X (.occ ⟨n, hn⟩ 0)) (X (.occ ⟨n, hn⟩ 1)) :=
      hcomm (.occ ⟨n, hn⟩ 0, 1) (by simp [consPositions])
      (.occ ⟨n, hn⟩ 1, 1) (by simp [consPositions])
    have c12 : Commute (X (.occ ⟨n, hn⟩ 1)) (X (.occ ⟨n, hn⟩ 2)) :=
      hcomm (.occ ⟨n, hn⟩ 1, 1) (by simp [consPositions])
      (.occ ⟨n, hn⟩ 2, 1) (by simp [consPositions])
    have c02 : Commute (X (.occ ⟨n, hn⟩ 0)) (X (.occ ⟨n, hn⟩ 2)) :=
      hcomm (.occ ⟨n, hn⟩ 0, 1) (by simp [consPositions])
      (.occ ⟨n, hn⟩ 2, 1) (by simp [consPositions])
    simp only [e0, e1, e2] at c01 c12 c02 hcons
    exact ⟨c01, c12, c02, by rw [mul_assoc]; exact hcons⟩

end

end B0064
