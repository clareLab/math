module

public import B0199.Moment.Local.SelectingFaces

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset
open scoped Pointwise

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Geometric

@[expose] noncomputable def geoSum (A : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (Φ : SpaceP D.p D.n)
    (n : ℕ) : SpaceP D.p D.n :=
  ∑ i ∈ range n, (A ^ i) Φ

theorem geoSum_zero (A : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (Φ : SpaceP D.p D.n) :
    geoSum A Φ 0 = 0 := by
  simp [geoSum]

theorem geoSum_one (A : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (Φ : SpaceP D.p D.n) :
    geoSum A Φ 1 = Φ := by
  simp [geoSum]

theorem geoSum_add (A : Module.End ℚ_[D.p] (SpaceP D.p D.n)) (Φ : SpaceP D.p D.n) (a b : ℕ) :
    geoSum A Φ (a + b) = geoSum A Φ a + (A ^ a) (geoSum A Φ b) := by
  unfold geoSum
  rw [sum_range_add, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp, ← pow_add]

theorem geoSum_mem {A : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (hA : ∀ y ∈ Lat D d.lattice, A y ∈ Lat D d.lattice) {Φ : SpaceP D.p D.n}
    (hΦ : Φ ∈ Lat D d.lattice) (n : ℕ) : geoSum A Φ n ∈ Lat D d.lattice := by
  have hpow : ∀ i : ℕ, (A ^ i) Φ ∈ Lat D d.lattice := by
    intro i
    induction i with
    | zero => simpa using hΦ
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hA _ ih
  unfold geoSum
  exact Submodule.sum_mem _ fun i _ => hpow i

theorem lam_sub_injective_of_ne (d : LowDatum D) {a : ℕ} (ha : (a : ZMod D.p) ≠ 0) :
    Function.Injective ⇑(D.Z ^ a - 1 : Module.End ℚ_[D.p] (SpaceP D.p D.n)) := by
  obtain ⟨P, -, -, hP⟩ := Z_pow_sub_one_dvd (d := d) (a := 1) ha
  intro x y hxy
  apply lam_injective
  have h1 : (D.Z ^ 1 - 1 : Module.End ℚ_[D.p] (SpaceP D.p D.n)) x =
      (D.Z ^ 1 - 1 : Module.End ℚ_[D.p] (SpaceP D.p D.n)) y := by
    rw [hP, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
  simpa [lam] using h1

theorem geoSum_period (a : ℕ) {Φ : SpaceP D.p D.n} (hΦ : Φ ∈ Lat D d.lattice) :
    geoSum (D.Z ^ a) Φ (D.p ^ (m + 1)) ∈ latPow D d.lattice (m + 1) := by
  by_cases ha : (a : ZMod D.p) = 0
  · have hZ : D.Z ^ a = 1 := by
      rw [Z_pow_congr (show (a : ZMod D.p) = ((0 : ℕ) : ZMod D.p) by rw [ha, Nat.cast_zero]),
        pow_zero]
    have e : geoSum (D.Z ^ a) Φ (D.p ^ (m + 1)) = (D.p ^ (m + 1) : ℕ) • Φ := by
      simp [geoSum, hZ]
    rw [e]
    exact pow_smul_latPow (m + 1) hΦ
  · have hsum : (D.Z ^ a - 1) (geoSum (D.Z ^ a) Φ (D.p ^ (m + 1))) = 0 := by
      have hp1 : (D.Z ^ a) ^ (D.p ^ (m + 1)) = 1 := by
        rw [← pow_mul, Z_pow_congr (show ((a * D.p ^ (m + 1) : ℕ) : ZMod D.p) =
          ((0 : ℕ) : ZMod D.p) by push_cast; simp), pow_zero]
      have e2 : (D.Z ^ a - 1) * ∑ i ∈ range (D.p ^ (m + 1)), (D.Z ^ a) ^ i = 0 := by
        rw [mul_geom_sum, hp1, sub_self]
      unfold geoSum
      rw [← LinearMap.sum_apply, ← mul_apply_eq_comp, e2, LinearMap.zero_apply]
    have h0 : geoSum (D.Z ^ a) Φ (D.p ^ (m + 1)) = 0 :=
      lam_sub_injective_of_ne d ha (by simp [hsum])
    rw [h0]
    exact zero_mem _

theorem geoSum_shift (a : ℕ) {Φ : SpaceP D.p D.n} (hΦ : Φ ∈ Lat D d.lattice) (n j : ℕ) :
    geoSum (D.Z ^ a) Φ (n + D.p ^ (m + 1) * j) - geoSum (D.Z ^ a) Φ n ∈
      latPow D d.lattice (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n + D.p ^ (m + 1) * (j + 1) = (n + D.p ^ (m + 1) * j) + D.p ^ (m + 1) by ring,
      geoSum_add]
    have h := latPow_map D d.lattice (lat_Z_pow D d.lattice _)
      (((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left a) (m + 1) _
      (geoSum_period (d := d) a hΦ)
    have h2 := latPow_map D d.lattice (fun y hy => by
      induction (n + D.p ^ (m + 1) * j) with
      | zero => simpa using hy
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp]
        exact lat_Z_pow D d.lattice _ _ ihk)
      (((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left a |>.pow_left
        (n + D.p ^ (m + 1) * j)) (m + 1) _ (geoSum_period (d := d) a hΦ)
    rw [add_sub_right_comm]
    exact add_mem ih h2

end Geometric

end B0199.Moment.Local
