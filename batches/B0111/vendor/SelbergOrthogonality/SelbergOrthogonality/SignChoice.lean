module

public import SelbergOrthogonality.SignHypercontractivity
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

open Finset

namespace Selberg

def extendSigns {N : ℕ} (ε : SignCube N) (n : ℕ) : Bool :=
  if h : n < N then ε ⟨n,h⟩ else false

@[simp] theorem extendSigns_fin {N : ℕ} (ε : SignCube N) (n : Fin N) :
    extendSigns ε n.val = ε n := by simp [extendSigns, n.isLt]

theorem cube_markov {N k : ℕ} (f : SignCube N → ℂ) {T E : ℝ} (hT : 0 < T)
    (hE : (∑ ε, ‖f ε‖^(2*k)) / (2:ℝ)^N ≤ E) :
    ((univ.filter fun ε => T < ‖f ε‖).card : ℝ) / (2:ℝ)^N ≤ E / T^(2*k) := by
  let S := univ.filter fun ε => T < ‖f ε‖
  have hsum : (S.card : ℝ) * T^(2*k) ≤ ∑ ε, ‖f ε‖^(2*k) := by
    calc
      _ = ∑ _ε ∈ S, T^(2*k) := by simp
      _ ≤ ∑ ε ∈ S, ‖f ε‖^(2*k) :=
        sum_le_sum fun ε hε => pow_le_pow_left₀ hT.le (mem_filter.mp hε).2.le _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)
  apply (le_div_iff₀ (pow_pos hT _)).2
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans hE

theorem exists_signs_of_bad_card {ι : Type*} (size : ι → ℕ)
    (good : (i : ι) → SignCube (size i) → Prop) (b : ι → ℝ)
    [∀ i, DecidablePred (good i)]
    (hbudget : ∀ U : Finset ι, ∑ i ∈ U, b i < 1)
    (hbad : ∀ i N, size i ≤ N →
      ((univ.filter fun ε : SignCube N => ¬good i (fun p => extendSigns ε p.val)).card : ℝ)
        / (2:ℝ)^N ≤ b i) :
    ∃ ε : ℕ → Bool, ∀ i, good i (fun p => ε p.val) := by
  classical
  let S (i : ι) : Set (ℕ → Bool) := {ε | good i (fun p => ε p.val)}
  have hclosed (i : ι) : IsClosed (S i) := by
    change IsClosed ((fun (ε : ℕ → Bool) (p : Fin (size i)) => ε p.val) ⁻¹' {e | good i e})
    exact (Set.toFinite _).isClosed.preimage (continuous_pi fun p => continuous_apply p.val)
  have hF (U : Finset ι) : (⋂ i ∈ U, S i).Nonempty := by
    let N := U.sup size
    let V (i : ι) := univ.filter (fun ε : SignCube N => ¬good i (fun p => extendSigns ε p.val))
    let W := U.biUnion V
    have hW : (W.card : ℝ) < (2:ℝ)^N := by
      have ht (i : ι) (hi : i ∈ U) : ((V i).card : ℝ) ≤ b i * (2:ℝ)^N :=
        (div_le_iff₀ (by positivity)).mp (hbad i N (le_sup hi))
      calc
        _ ≤ ∑ i ∈ U, ((V i).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ i ∈ U, b i * (2:ℝ)^N := sum_le_sum ht
        _ = (∑ i ∈ U, b i) * (2:ℝ)^N := by rw [sum_mul]
        _ < _ := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right (hbudget U) (pow_pos (by norm_num : (0:ℝ) < 2) N)
    have hne : W ≠ univ := by
      intro h
      simp [h] at hW
    obtain ⟨ε, hε⟩ : ∃ ε, ε ∉ W := by
      by_contra! hall
      exact hne (eq_univ_of_forall hall)
    refine ⟨extendSigns ε, Set.mem_iInter₂.mpr (fun i hi => ?_)⟩
    by_contra h
    exact hε (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  obtain ⟨ε,hε⟩ := CompactSpace.iInter_nonempty hclosed hF
  exact ⟨ε, Set.mem_iInter.mp hε⟩

structure SignCylinderProblem (ι : Type*) where
  size : ι → ℕ
  good : (i : ι) → SignCube (size i) → Prop
  bound : ι → ℝ
  nonneg : ∀ i, 0 ≤ bound i
  summable : Summable bound
  failure (i : ι) (N : ℕ) (hN : size i ≤ N) : by
    classical
    exact ((univ.filter fun ε : SignCube N => ¬good i (fun p => extendSigns ε p.val)).card : ℝ) /
      (2:ℝ)^N ≤ bound i

def SignCylinderProblem.Satisfied {ι : Type*} (P : SignCylinderProblem ι) (ε : ℕ → Bool) : Prop :=
  ∀ i, P.good i (fun p => ε p.val)

theorem SignCylinderProblem.exists_satisfied {ι : Type*} (P : SignCylinderProblem ι)
    (hbudget : (∑' i, P.bound i) < 1) : ∃ ε, P.Satisfied ε := by
  classical
  exact exists_signs_of_bad_card P.size P.good P.bound
    (fun U => (P.summable.sum_le_tsum U (fun i _ => P.nonneg i)).trans_lt hbudget)
    P.failure

end Selberg
