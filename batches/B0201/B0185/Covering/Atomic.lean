module

public import B0185.Covering.Tests

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

open MeasureTheory
open scoped ENNReal NNReal

variable {A B : Type} [Fintype A] [Fintype B]

instance lawSpaceCompact : CompactSpace (LawSpace A B) :=
  isCompact_iff_compactSpace.mp (isCompact_laws _)

abbrev LawPair (A B : Type) [Fintype A] [Fintype B] := LawSpace A B × LawSpace A B

def marginalProduct (u : LawSpace A B) :=
  prodWeight (law u.val Prod.fst) (law u.val Prod.snd)

theorem marginalProduct_isProduct (u : LawSpace A B) : IsProductTable (marginalProduct u) := by
  have hp := isLaw_law u.property Prod.fst
  have hq := isLaw_law u.property Prod.snd
  refine ⟨isLaw_prodWeight hp hq, fun x y => ?_⟩
  unfold marginalProduct
  rw [law_fst_prod, law_snd_prod]
  simp only [prodWeight, ← sum_mul, ← mul_sum, hp.2, hq.2, one_mul, mul_one]

theorem continuous_marginalProduct (z : A × B) :
    Continuous (fun u : LawSpace A B => marginalProduct u z) := by
  unfold marginalProduct prodWeight law prob
  fun_prop

theorem integral_finite_sum {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] (ν : ι → Measure X)
    [∀ i, IsFiniteMeasure (ν i)] {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(∑ i, ν i)) = ∑ i, ∫ x, f x ∂(ν i) :=
  integral_finsetSum_measure fun _ _ =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace LabelModel

variable (m : LabelModel A B)

def U (i : m.Row) : LawSpace A B := ⟨m.row i, m.rowLaw i⟩
def V (j : m.Col) : LawSpace A B := ⟨m.col j, m.colLaw j⟩

def atoms (z : A × B) : FiniteMeasure (LawPair A B) :=
  ⟨∑ i, ∑ j, (m.α i * m.β j * m.K i j z).toNNReal • Measure.dirac (m.U i, m.V j),
    by infer_instance⟩

def total : Measure (LawPair A B) := ∑ z, (m.atoms z : Measure (LawPair A B))

instance finite_total : IsFiniteMeasure m.total := by unfold total; infer_instance

theorem integral_atoms (z : A × B) {f : LawPair A B → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(m.atoms z)) =
      ∑ i, ∑ j, m.α i * m.β j * m.K i j z * f (m.U i, m.V j) := by
  unfold atoms
  rw [FiniteMeasure.toMeasure_mk, integral_finite_sum _ hf]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finite_sum _ hf]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (m.left.1 i) (m.right.1 j))
      ((m.kernel i j).1 z))]

theorem integral_total {f : LawPair A B → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂m.total) = ∑ i, ∑ j, m.α i * m.β j * f (m.U i, m.V j) := by
  unfold total
  rw [integral_finite_sum _ hf]
  simp only [m.integral_atoms _ hf]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, ← mul_sum, (m.kernel _ _).2, mul_one]

theorem integral_left {φ : LawSpace A B → ℝ} (hφ : Continuous φ) :
    (∫ x, φ x.1 ∂m.total) = ∑ i, m.α i * φ (m.U i) := by
  rw [m.integral_total (f := fun x => φ x.1) (hφ.comp continuous_fst)]
  simp only [← sum_mul, ← mul_sum, m.right.2, mul_one]

theorem integral_right {ψ : LawSpace A B → ℝ} (hψ : Continuous ψ) :
    (∫ x, ψ x.2 ∂m.total) = ∑ j, m.β j * ψ (m.V j) := by
  rw [m.integral_total (f := fun x => ψ x.2) (hψ.comp continuous_snd), sum_comm]
  simp only [← sum_mul, m.left.2, one_mul]

theorem integral_independent {φ ψ : LawSpace A B → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) :
    (∫ x, φ x.1 * ψ x.2 ∂m.total) = (∫ x, φ x.1 ∂m.total) * ∫ x, ψ x.2 ∂m.total := by
  rw [m.integral_total (f := fun x => φ x.1 * ψ x.2)
    ((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)),
    m.integral_left hφ, m.integral_right hψ, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem atoms_left (z : A × B) {φ : LawSpace A B → ℝ} (hφ : Continuous φ) :
    (∫ x : LawPair A B, φ x.1 ∂(m.atoms z)) = ∑ i, m.α i * (m.row i z * φ (m.U i)) := by
  rw [m.integral_atoms z (f := fun x => φ x.1) (hφ.comp continuous_fst)]
  unfold row rowTable
  simp only [mul_assoc, ← mul_sum, sum_mul]

theorem atoms_right (z : A × B) {ψ : LawSpace A B → ℝ} (hψ : Continuous ψ) :
    (∫ x : LawPair A B, ψ x.2 ∂(m.atoms z)) = ∑ j, m.β j * (m.col j z * ψ (m.V j)) := by
  rw [m.integral_atoms z (f := fun x => ψ x.2) (hψ.comp continuous_snd), sum_comm]
  unfold col colTable
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem atoms_mass (z : A × B) : ((m.atoms z).mass : ℝ) = m.source z := by
  simpa [FiniteMeasure.mass, source] using m.atoms_left z (continuous_const (y := (1 : ℝ)))

theorem atoms_mass_le (z : A × B) : (m.atoms z).mass ≤ 1 := by
  change ((m.atoms z).mass : ℝ) ≤ 1
  rw [m.atoms_mass, source]
  refine (sum_le_sum fun i _ => mul_le_of_le_one_right (m.left.1 i) ?_).trans_eq m.left.2
  exact (single_le_sum (fun j _ => (m.rowLaw i).1 j) (mem_univ z)).trans_eq (m.rowLaw i).2

end LabelModel

end B0185
