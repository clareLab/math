module

public import B0189.Haemers.Product
public import B0189.Haemers.Resolution
public import B0189.Matching.Ranks

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

attribute [local instance] matrixAlgebra

theorem commutingQuantumCohomomorphism_of_quantum {G H : Graph} (h : QuantumCohomomorphism G H) :
    CommutingQuantumCohomomorphism G H := by
  obtain ⟨d, hd, P, ⟨hs, hp, ho⟩, hP⟩ := h
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := ℂ)
  refine ⟨CStarMatrix (Fin d) (Fin d) ℂ, inferInstance, matrixTracialState scalarState d hd,
    fun v y => φ (P v y), ⟨fun v => ?_, fun v y z => ?_, fun v w y z hvw hyz => ?_⟩,
    fun v y => (hP v y).map φ⟩
  · rw [← map_sum, hs, map_one]
  · rw [← map_mul, hp]
    split <;> simp
  · rw [← map_mul, ho v w y z hvw hyz, map_zero]

theorem quantumIndependenceNumber_le (G : Graph) :
    independenceNumber QuantumCohomomorphism G ≤
      independenceNumber CommutingQuantumCohomomorphism G :=
  csSup_le_csSup (show BddAbove {m | CommutingQuantumCohomomorphism (edgeless m) G} from by
    refine ⟨⌈fractionalHaemersBound ℂ G⌉₊, ?_⟩
    rintro m ⟨A, _, τ, P, hP, _⟩
    exact_mod_cast (le_fractionalHaemersBound_of_resolution τ hP).trans (Nat.le_ceil _))
    (show {m | QuantumCohomomorphism (edgeless m) G}.Nonempty from by
      have : IsEmpty (Fin (edgeless 0).n) := Fin.isEmpty'
      exact ⟨0, 1, one_pos, fun v => isEmptyElim v,
        ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v⟩,
        fun v => isEmptyElim v⟩)
    (fun _ h => commutingQuantumCohomomorphism_of_quantum h)

def capacityValues (R : Graph → Graph → Prop) (G : Graph) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ x = (independenceNumber R (strongPower G n) : ℝ) ^ (n : ℝ)⁻¹}

theorem capacityValues_nonempty (R : Graph → Graph → Prop) (G : Graph) :
    (capacityValues R G).Nonempty :=
  ⟨_, 1, one_pos, rfl⟩

theorem le_fractionalHaemersBound_of_capacityValues {G : Graph} {x : ℝ}
    (hx : x ∈ capacityValues CommutingQuantumCohomomorphism G) :
    x ≤ fractionalHaemersBound ℂ G := by
  obtain ⟨n, hn, rfl⟩ := hx
  have h := (commutingQuantumIndependenceNumber_le (strongPower G n)).trans
    (fractionalHaemersBound_strongPower_le ℂ G n)
  exact (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (fractionalHaemersBound_nonneg _ _) hn.ne')

theorem commutingQuantumCapacity_le (G : Graph) :
    shannonCapacity CommutingQuantumCohomomorphism G ≤ fractionalHaemersBound ℂ G :=
  csSup_le (capacityValues_nonempty _ _) fun _ hx => le_fractionalHaemersBound_of_capacityValues hx

theorem quantumCapacity_le_commutingQuantumCapacity (G : Graph) :
    shannonCapacity QuantumCohomomorphism G ≤ shannonCapacity CommutingQuantumCohomomorphism G := by
  have hb : BddAbove (capacityValues CommutingQuantumCohomomorphism G) :=
    ⟨_, fun _ hx => le_fractionalHaemersBound_of_capacityValues hx⟩
  refine csSup_le (capacityValues_nonempty _ _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have h : (independenceNumber QuantumCohomomorphism (strongPower G n) : ℝ) ≤
      independenceNumber CommutingQuantumCohomomorphism (strongPower G n) := by
    exact_mod_cast quantumIndependenceNumber_le _
  exact (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans
    (le_csSup hb ⟨n, hn, rfl⟩)

end B0189

end
