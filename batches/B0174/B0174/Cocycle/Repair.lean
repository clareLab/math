module

public import B0174.Cocycle.Counting
public import B0174.Lattice.TilingExists

@[expose] public section

namespace B0174

open Finset Classical

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} (t : Fin r → Equiv.Perm X)
  (ht : ∀ i j, t i * t j = t j * t i) {θ η' : ℝ}
  (T : ∀ b : X, TilingData r (stabilizerLattice t ht b) θ η') {A : Type*} [CommGroup A]
  (w : Fin r → X → A)

def repairedStep (i : Fin r) (x : X) : X :=
  newPerm t ht (orbitBase t ht x) (T _) w i x

def repairedWeight (i : Fin r) (x : X) : A :=
  newWeight t ht (orbitBase t ht x) (T _) w i x

omit [DecidableEq X] in
theorem orbitBase_repairedStep (i : Fin r) (x : X) :
    orbitBase t ht (repairedStep t ht T w i x) = orbitBase t ht x := by
  have h := sameOrbit_newPerm t ht _ (T _) w i x (sameOrbit_orbitBase t ht x)
  exact (orbitBase_eq_of_sameOrbit t ht h).symm.trans (orbitBase_orbitBase t ht x)

omit [DecidableEq X] in
theorem repairedStep_injective (i : Fin r) : Function.Injective (repairedStep t ht T w i) := by
  intro x y he
  have hb : orbitBase t ht x = orbitBase t ht y :=
    (orbitBase_repairedStep t ht T w i x).symm.trans
      ((congrArg (orbitBase t ht) he).trans (orbitBase_repairedStep t ht T w i y))
  unfold repairedStep at he
  rw [hb] at he
  exact newPerm_injective t ht _ (T _) w i he

def repairedPerm (i : Fin r) : Equiv.Perm X :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (repairedStep_injective t ht T w i))

omit [DecidableEq X] in
theorem repairedPerm_comm (i j : Fin r) :
    repairedPerm t ht T w i * repairedPerm t ht T w j =
      repairedPerm t ht T w j * repairedPerm t ht T w i := by
  ext x
  change repairedStep t ht T w i (repairedStep t ht T w j x) =
    repairedStep t ht T w j (repairedStep t ht T w i x)
  conv_lhs => rw [repairedStep, orbitBase_repairedStep]
  conv_rhs => rw [repairedStep, orbitBase_repairedStep]
  exact newPerm_comm t ht _ (T _) w i j x

omit [DecidableEq X] in
theorem repairedWeight_cocycle (i j : Fin r) (x : X) :
    repairedWeight t ht T w i x * repairedWeight t ht T w j (repairedPerm t ht T w i x) =
      repairedWeight t ht T w j x * repairedWeight t ht T w i (repairedPerm t ht T w j x) := by
  change repairedWeight t ht T w i x * repairedWeight t ht T w j (repairedStep t ht T w i x) =
    repairedWeight t ht T w j x * repairedWeight t ht T w i (repairedStep t ht T w j x)
  unfold repairedWeight
  rw [orbitBase_repairedStep, orbitBase_repairedStep]
  exact newWeight_cocycle t ht _ (T _) w i j x

theorem card_repairedPerm (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hη : 0 ≤ η')
    {R : ℕ} (hR : ∀ b, (T b).δ + (T b).ρ ≤ R) (i : Fin r) :
    ((univ.filter fun x => (repairedPerm t ht T w i x, repairedWeight t ht T w i x) ≠
      (t i x, w i x)).card : ℝ) ≤ (r * (24 * θ) + η') * Fintype.card X +
        ((2 * R + 1) ^ r : ℕ) * ((badSet t w).card : ℝ) := by
  let U := defectNeighborhood t ht w R
  let S := univ.filter fun x => (repairedPerm t ht T w i x, repairedWeight t ht T w i x) ≠
    (t i x, w i x)
  have hs : S ⊆ S \ U ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  refine add_le_add ?_ (by exact_mod_cast card_defectNeighborhood t ht w R)
  rw [← card_univ]
  refine card_le_of_fiber_bound _ _ (orbitBase t ht) _ (subset_univ _) ?_
  intro b _
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (card_changes_on_orbit t ht b (T b) w hθ0 hθ hη (hR b) i)
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hx, hu⟩ := mem_sdiff.mp hx
  have hn := (mem_filter.mp hx).2
  change (repairedStep t ht T w i x, repairedWeight t ht T w i x) ≠ (t i x, w i x) at hn
  unfold repairedStep repairedWeight at hn
  rw [he] at hn
  exact mem_filter.mpr ⟨(mem_orbitFiber t ht b x).mpr he, hu, hn⟩

theorem exists_cocycle_repair (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Type) [CommGroup A]
      (t : Fin r → Equiv.Perm X) (w : Fin r → X → A), (∀ i j, t i * t j = t j * t i) →
      ((badSet t w).card : ℝ) ≤ β * Fintype.card X →
      ∃ (s : Fin r → Equiv.Perm X) (v : Fin r → X → A),
        (∀ i j, s i * s j = s j * s i) ∧
        (∀ i j x, v i x * v j (s i x) = v j x * v i (s j x)) ∧
        ∀ i, ((univ.filter fun x => (s i x, v i x) ≠ (t i x, w i x)).card : ℝ) ≤
          ε * Fintype.card X := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 < 1 / ε).trans hN
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hN0)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let R := tileDiameter r N (scale r N (r + 1)) + tileRadius r N (scale r N (r + 1))
  let C : ℝ := ((2 * R + 1) ^ r : ℕ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨1 / (3 * N) / C, by positivity, ?_⟩
  intro X _ _ A _ t w ht hbad
  choose T hT using fun b : X => exists_tilingData r N hr hN1 (stabilizerLattice t ht b)
    (stabilizerLattice_full t ht b)
  refine ⟨repairedPerm t ht T w, repairedWeight t ht T w, repairedPerm_comm t ht T w,
    repairedWeight_cocycle t ht T w, fun i => ?_⟩
  have ht8 : (1 : ℝ) / (72 * r * N) ≤ 1 / 8 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (card_repairedPerm t ht T w (by positivity) ht8 (by positivity) (R := R) hT i).trans ?_
  have h1 : (r : ℝ) * (24 * (1 / (72 * r * N))) = 1 / (3 * N) := by field_simp; ring
  have h2 : C * ((badSet t w).card : ℝ) ≤ 1 / (3 * N) * Fintype.card X := by
    apply (mul_le_mul_of_nonneg_left hbad hC.le).trans
    rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']
  rw [h1]
  have h3 : 1 / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hN0]
    linarith [(div_lt_iff₀ hε).mp hN]
  apply le_trans (add_le_add le_rfl h2)
  rw [← add_mul, show (1 : ℝ) / (3 * N) + 1 / (3 * N) + 1 / (3 * N) = 1 / N by
    field_simp; ring]
  exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)

end

end B0174
