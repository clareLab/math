module

public import B0174.Lattice.Scale
public import B0174.Lattice.Progression
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def fundamentalDomain (Bg : Basis ι ℝ (Fin r → ℝ)) (δ : ℕ) : Finset (Fin r → ℤ) :=
  (box δ).filter fun z => ∀ x, 0 ≤ Bg.repr (toReal z) x ∧ Bg.repr (toReal z) x < 1

def latticeFloor (Bg : Basis ι ℝ (Fin r → ℝ)) (z : Fin r → ℤ) (x : ι) : ℤ :=
  ⌊Bg.repr (toReal z) x⌋

def latticeReduce (Bg : Basis ι ℝ (Fin r → ℝ)) (g : ι → Fin r → ℤ) (z : Fin r → ℤ) :
    Fin r → ℤ :=
  z - ∑ x, latticeFloor Bg z x • g x

variable (Bg : Basis ι ℝ (Fin r → ℝ)) (g : ι → Fin r → ℤ) (hg : ∀ x, Bg x = toReal (g x))
include hg

theorem repr_toReal_lattice (z : Fin r → ℤ) (n : ι → ℤ) (x : ι) :
    Bg.repr (toReal (z + ∑ y, n y • g y)) x = Bg.repr (toReal z) x + n x := by
  rw [toReal_add, toReal_sum, map_add, map_sum, Finsupp.add_apply, Finset.sum_apply']
  congr 1
  simp only [toReal_zsmul, map_smul, ← hg, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

omit [DecidableEq ι] hg in
theorem latticeReduce_add (z : Fin r → ℤ) :
    z = latticeReduce Bg g z + ∑ x, latticeFloor Bg z x • g x := by
  rw [latticeReduce, sub_add_cancel]

theorem repr_latticeReduce (z : Fin r → ℤ) (x : ι) :
    Bg.repr (toReal (latticeReduce Bg g z)) x = Int.fract (Bg.repr (toReal z) x) := by
  have h := repr_toReal_lattice Bg g hg (latticeReduce Bg g z) (latticeFloor Bg z) x
  rw [← latticeReduce_add Bg g z] at h
  unfold latticeFloor at h
  rw [Int.fract]
  linarith

omit [DecidableEq ι] in
theorem nrm_le_of_repr_mem (M : ℕ) (hM : ∀ x, nrm (g x) ≤ M) (z : Fin r → ℤ)
    (hz : ∀ x, 0 ≤ Bg.repr (toReal z) x ∧ Bg.repr (toReal z) x < 1) :
    nrm z ≤ Fintype.card ι * M := by
  rw [nrm_le_iff]
  intro i
  have h := congrFun (Bg.sum_repr (toReal z)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg, toReal_apply] at h
  have hb : |(z i : ℝ)| ≤ Fintype.card ι * M := by
    rw [← h]
    calc |∑ x, Bg.repr (toReal z) x * (g x i : ℝ)|
        ≤ ∑ x, |Bg.repr (toReal z) x * (g x i : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ι, (M : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hz x).1]
        have h1 : |(g x i : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast (nrm_le_iff.mp (hM x)) i
        nlinarith [abs_nonneg (g x i : ℝ), (hz x).2]
      _ = Fintype.card ι * M := by rw [sum_const, card_univ, nsmul_eq_mul]
  have : ((z i).natAbs : ℝ) ≤ (Fintype.card ι * M : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    exact hb
  exact_mod_cast this

theorem latticeReduce_mem (M : ℕ) (hM : ∀ x, nrm (g x) ≤ M) (z : Fin r → ℤ) :
    latticeReduce Bg g z ∈ fundamentalDomain Bg (Fintype.card ι * M) := by
  have hrep : ∀ x, 0 ≤ Bg.repr (toReal (latticeReduce Bg g z)) x ∧
      Bg.repr (toReal (latticeReduce Bg g z)) x < 1 := fun x => by
    rw [repr_latticeReduce Bg g hg]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact mem_filter.mpr ⟨mem_box.mpr (nrm_le_of_repr_mem Bg g hg M hM _ hrep), hrep⟩

theorem eq_of_add_eq_add (δ : ℕ) {d d' : Fin r → ℤ} (hd : d ∈ fundamentalDomain Bg δ)
    (hd' : d' ∈ fundamentalDomain Bg δ) (n n' : ι → ℤ)
    (h : d + ∑ x, n x • g x = d' + ∑ x, n' x • g x) : d = d' ∧ n = n' := by
  have hn : n = n' := by
    ext x
    have e : Bg.repr (toReal (d + ∑ y, n y • g y)) x =
        Bg.repr (toReal (d' + ∑ y, n' y • g y)) x := by rw [h]
    rw [repr_toReal_lattice Bg g hg, repr_toReal_lattice Bg g hg] at e
    have h1 := ((mem_filter.mp hd).2 x)
    have h2 := ((mem_filter.mp hd').2 x)
    have h3 : |((n x - n' x : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    have h4 : |n x - n' x| < 1 := by exact_mod_cast h3
    rw [abs_lt] at h4
    omega
  refine ⟨?_, hn⟩
  rw [hn] at h
  exact add_right_cancel h

theorem latticeFloor_add (z : Fin r → ℤ) (n : ι → ℤ) (x : ι) :
    latticeFloor Bg (z + ∑ y, n y • g y) x = latticeFloor Bg z x + n x := by
  rw [latticeFloor, latticeFloor, repr_toReal_lattice Bg g hg, Int.floor_add_intCast]

theorem latticeReduce_add_lattice (z : Fin r → ℤ) (n : ι → ℤ) :
    latticeReduce Bg g (z + ∑ y, n y • g y) = latticeReduce Bg g z := by
  rw [latticeReduce, latticeReduce]
  simp only [latticeFloor_add Bg g hg, add_smul, sum_add_distrib]
  abel

open Classical in
theorem card_near_int_coord_le (M : ℕ) (hM : ∀ x, nrm (g x) ≤ M) (x₀ : ι) (e : Fin r → ℤ)
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (he : ∀ x, Bg.repr (toReal e) x = if x = x₀ then 1 / (ℓ : ℝ) else 0)
    (θ : ℝ) (hθ1 : 1 / (ℓ : ℝ) ≤ θ) (hθ2 : θ ≤ 1 / 8) :
    (((fundamentalDomain Bg (Fintype.card ι * M)).filter fun d =>
      ∃ n : ℤ, |Bg.repr (toReal d) x₀ - n| ≤ θ).card : ℝ) ≤
      24 * θ * (fundamentalDomain Bg (Fintype.card ι * M)).card := by
  classical
  set D := fundamentalDomain Bg (Fintype.card ι * M)
  have hrepD : ∀ d ∈ D, ∀ x, 0 ≤ Bg.repr (toReal d) x ∧ Bg.repr (toReal d) x < 1 :=
    fun d hd => (mem_filter.mp hd).2
  have hred : ∀ d x, Bg.repr (toReal (latticeReduce Bg g (d + e))) x =
      Bg.repr (toReal d) x + Bg.repr (toReal e) x -
        ⌊Bg.repr (toReal d) x + Bg.repr (toReal e) x⌋ := by
    intro d x
    rw [repr_latticeReduce Bg g hg, toReal_add, map_add, Finsupp.add_apply, Int.fract]
  refine card_near_int_le D (fun d => latticeReduce Bg g (d + e))
    (fun d _ => latticeReduce_mem Bg g hg M hM _) ?_ (fun d => Bg.repr (toReal d) x₀)
    (1 / (ℓ : ℝ)) θ (by positivity) (by rw [abs_of_pos (by positivity)]; exact hθ1) hθ2 ?_
  · intro d hd d' hd' h
    have h' : latticeReduce Bg g (d + e) = latticeReduce Bg g (d' + e) := h
    have hdd : ∀ x, Bg.repr (toReal d) x = Bg.repr (toReal d') x := by
      intro x
      have e1 : Bg.repr (toReal (latticeReduce Bg g (d + e))) x =
          Bg.repr (toReal (latticeReduce Bg g (d' + e))) x := by rw [h']
      rw [hred, hred] at e1
      have h1 := hrepD d hd x
      have h2 := hrepD d' hd' x
      have hf := Int.fract_eq_fract.mp (show Int.fract (Bg.repr (toReal d) x +
          Bg.repr (toReal e) x) = Int.fract (Bg.repr (toReal d') x + Bg.repr (toReal e) x) by
        rw [Int.fract, Int.fract]
        exact e1)
      obtain ⟨k, hk⟩ := hf
      have hk' : (k : ℝ) = Bg.repr (toReal d) x - Bg.repr (toReal d') x := by linarith
      have h3 : |(k : ℝ)| < 1 := by
        rw [hk', abs_lt]
        constructor <;> linarith
      have h4 : |k| < 1 := by exact_mod_cast h3
      have h5 : k = 0 := by rw [abs_lt] at h4; omega
      rw [h5, Int.cast_zero] at hk'
      linarith
    have : toReal d = toReal d' := Bg.repr.injective (Finsupp.ext hdd)
    exact toReal_injective this
  · intro d _
    refine ⟨-⌊Bg.repr (toReal d) x₀ + Bg.repr (toReal e) x₀⌋, ?_⟩
    show Bg.repr (toReal (latticeReduce Bg g (d + e))) x₀ = _
    rw [hred, he x₀, ite_eq_left rfl]
    push_cast
    ring

end

end B0174
