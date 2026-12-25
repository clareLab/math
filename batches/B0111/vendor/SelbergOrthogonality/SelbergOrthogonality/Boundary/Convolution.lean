module

public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.Boundary.LocalSeries
public import SelbergOrthogonality.Boundary.EulerFactor
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

noncomputable section

open Finset PowerSeries
open scoped ComplexConjugate

namespace Selberg.Boundary

def geom (a : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => a ^ n

theorem geom_mul (a : ℂ) : geom a * (1 - C a * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one]
  rcases n with _ | n
  · simp [geom, coeff_zero_eq_constantCoeff_apply]
  · rw [show geom a * (C a * X) = C a * (geom a * X) by ring, coeff_C_mul, coeff_succ_mul_X]
    simp [geom, pow_succ, mul_comm]

theorem inv_one_sub (a : ℂ) : (1 - C a * X)⁻¹ = geom a :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (geom_mul a)

theorem inv_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (one_mul 1)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

theorem coeff_geom (a : ℂ) (n : ℕ) : coeff n (geom a) = a ^ n := by
  simp [geom]

theorem coeff_prod_geom_bound {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (e : ℕ) :
    ‖coeff e (∏ i ∈ s, geom (a i))‖ ≤ ((e : ℝ) + 1) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split_ifs <;> simp
  | insert b s hb ih =>
    rw [prod_insert hb, card_insert_of_notMem hb, coeff_mul]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x ∈ antidiagonal e, ‖coeff x.1 (geom (a b)) *
        coeff x.2 (∏ i ∈ s, geom (a i))‖ ≤ ((e : ℝ) + 1) ^ s.card := by
      intro x hx
      rw [norm_mul]
      have h1 : ‖coeff x.1 (geom (a b))‖ ≤ 1 := by
        rw [coeff_geom, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (ha b (mem_insert_self b s))
      have h2 := ih (fun i hi => ha i (mem_insert_of_mem hi)) x.2
      have hx2 : (x.2 : ℝ) ≤ e := by
        have := mem_antidiagonal.mp hx
        exact_mod_cast (by omega : x.2 ≤ e)
      calc ‖coeff x.1 (geom (a b))‖ * ‖coeff x.2 (∏ i ∈ s, geom (a i))‖ ≤
            1 * ((x.2 : ℝ) + 1) ^ s.card := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ ≤ ((e : ℝ) + 1) ^ s.card := by
          rw [one_mul]
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
    push_cast
    ring

theorem coeff_zero_prod_geom {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    coeff 0 (∏ i ∈ s, geom (a i)) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_prod]
  simp [geom]

theorem antidiagonal_one : antidiagonal 1 = {(0, 1), (1, 0)} := by decide

theorem coeff_one_mul (f g : PowerSeries ℂ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, antidiagonal_one, sum_pair (by decide)]

theorem coeff_one_prod_geom {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    coeff 1 (∏ i ∈ s, geom (a i)) = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert b s hb ih =>
    rw [prod_insert hb, sum_insert hb, coeff_one_mul, ih, coeff_zero_prod_geom, coeff_geom,
      coeff_geom]
    ring

theorem unitFactor_eq {d : ℕ} (α : Fin d → ℂ) : unitFactor α = ∏ j, geom (α j) := by
  unfold unitFactor
  rw [inv_prod]
  exact prod_congr rfl fun j _ => inv_one_sub _

theorem unitFactor_growth {d : ℕ} {α : Fin d → ℂ} (hα : ∀ j, ‖α j‖ = 1) :
    CoeffGrowth d (fun e => coeff e (unitFactor α)) := by
  refine ⟨by dsimp only; rw [unitFactor_eq, coeff_zero_prod_geom], fun e => ?_⟩
  rw [unitFactor_eq]
  have := coeff_prod_geom_bound univ α (fun j _ => (hα j).le) e
  rwa [card_univ, Fintype.card_fin] at this

theorem unitFactor_coeff_one {d : ℕ} (α : Fin d → ℂ) : coeff 1 (unitFactor α) = ∑ j, α j := by
  rw [unitFactor_eq, coeff_one_prod_geom]

def rankinFactor {d : ℕ} (α β : Fin d → ℂ) : PowerSeries ℂ :=
  (∏ k, ∏ l, (1 - C (α k * conj (β l)) * X))⁻¹

theorem rankinFactor_eq {d : ℕ} (α β : Fin d → ℂ) :
    rankinFactor α β = ∏ x : Fin d × Fin d, geom (α x.1 * conj (β x.2)) := by
  unfold rankinFactor
  rw [Fintype.prod_prod_type, inv_prod]
  refine prod_congr rfl fun k _ => ?_
  rw [inv_prod]
  exact prod_congr rfl fun l _ => inv_one_sub _

theorem rankinFactor_growth {d : ℕ} {α β : Fin d → ℂ} (hα : ∀ j, ‖α j‖ = 1)
    (hβ : ∀ j, ‖β j‖ = 1) : CoeffGrowth (d * d) (fun e => coeff e (rankinFactor α β)) := by
  refine ⟨by dsimp only; rw [rankinFactor_eq, coeff_zero_prod_geom], fun e => ?_⟩
  rw [rankinFactor_eq]
  have := coeff_prod_geom_bound univ (fun x : Fin d × Fin d => α x.1 * conj (β x.2))
    (fun x _ => by rw [norm_mul, Complex.norm_conj, hα, hβ, one_mul]) e
  rwa [card_univ, Fintype.card_prod, Fintype.card_fin] at this

theorem rankinFactor_coeff_one {d : ℕ} (α β : Fin d → ℂ) :
    coeff 1 (rankinFactor α β) = (∑ j, α j) * conj (∑ j, β j) := by
  rw [rankinFactor_eq, coeff_one_prod_geom, map_sum, sum_mul_sum, ← Finset.univ_product_univ,
    sum_product]

theorem rankinSelberg_eq {d : ℕ} (α β : ℕ → Fin d → ℂ) :
    rankinSelberg α β = eulerCoeff fun p => rankinFactor (α p) (β p) := rfl

def pwFactor (A B : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun e => coeff e A * conj (coeff e B)

theorem pointwise_eulerCoeff (PA PB : ℕ → PowerSeries ℂ) :
    pointwise (eulerCoeff PA) (eulerCoeff PB) = eulerCoeff fun p => pwFactor (PA p) (PB p) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [pointwise]
  · change eulerCoeff PA n * conj (eulerCoeff PB n) = _
    rw [eulerCoeff_apply_of_ne_zero _ hn, eulerCoeff_apply_of_ne_zero _ hn,
      eulerCoeff_apply_of_ne_zero _ hn]
    simp only [Finsupp.prod, map_prod, ← prod_mul_distrib, pwFactor, coeff_mk]

theorem pwFactor_growth {K : ℕ} {A B : PowerSeries ℂ}
    (hA : CoeffGrowth K (fun e => coeff e A)) (hB : CoeffGrowth K (fun e => coeff e B)) :
    CoeffGrowth (K + K) (fun e => coeff e (pwFactor A B)) := by
  refine ⟨?_, fun e => ?_⟩
  · have h0A : coeff 0 A = 1 := hA.1
    have h0B : coeff 0 B = 1 := hB.1
    simp only [pwFactor, coeff_mk]
    rw [h0A, h0B]
    simp
  · simp only [pwFactor, coeff_mk]
    rw [norm_mul, Complex.norm_conj, pow_add]
    exact mul_le_mul (hA.2 e) (hB.2 e) (norm_nonneg _) (by positivity)

theorem pwFactor_coeff_one (A B : PowerSeries ℂ) :
    coeff 1 (pwFactor A B) = coeff 1 A * conj (coeff 1 B) := by
  simp [pwFactor]

theorem unitEuler_prime {d : ℕ} {a : Coeff} {α : ℕ → Fin d → ℂ} (h : UnitEuler d a α) {p : ℕ}
    (hp : p.Prime) : a p = ∑ j, α p j := by
  rw [h.2]
  have h1 : constantCoeff (unitFactor (α p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (unitFactor_growth (h.1 p hp).1).1
  have := eulerCoeff_prime_pow (fun q => unitFactor (α q)) hp h1 1
  rw [pow_one] at this
  rw [this, unitFactor_coeff_one]

end Selberg.Boundary
