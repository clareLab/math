module

public import B0155.Chain.Interchange

@[expose] public section

namespace B0155

open Matrix Finset SimpleGraph

noncomputable section

theorem sum_embedding_eq_sum_filter_injective {α β M : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [AddCommMonoid M] (F : (α → β) → M) :
    ∑ y : α ↪ β, F y = ∑ g ∈ univ.filter Function.Injective, F g := by
  calc ∑ y : α ↪ β, F y = ∑ g : {g : α → β // Function.Injective g}, F g :=
        (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding α β) _ _ fun _ => rfl).symm
    _ = ∑ g ∈ univ.filter Function.Injective, F g :=
        (Finset.sum_subtype (univ.filter Function.Injective) (fun g => by simp) F).symm

def cycleFourComponents (x : Fin 4 → Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  match (x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ), (x 3 : ℕ) with
  | 0, 1, 2, 3 => (8, 6, 8, 1)
  | 1, 0, 2, 3 | 0, 2, 1, 3 | 0, 1, 3, 2 | 3, 1, 2, 0 => (4, 0, -4, -1)
  | 1, 0, 3, 2 | 3, 2, 1, 0 => (2, -6, 2, 1)
  | 2, 3, 0, 1 => (-4, 6, -4, 1)
  | 1, 2, 0, 3 | 2, 0, 1, 3 | 1, 3, 2, 0 | 3, 0, 2, 1 => (-1, 0, -1, 1)
  | 2, 1, 3, 0 | 3, 1, 0, 2 | 0, 2, 3, 1 | 0, 3, 1, 2 => (-1, 0, -1, 1)
  | _, _, _, _ => (-2, 0, 2, -1)

def cycleFourEigenvalue : Fin 4 → ℤ := ![2, 4, 6, 8]

def cycleFourComponent (j : Fin 4) (x : Fin 4 → Fin 4) : ℤ :=
  match j with
  | 0 => (cycleFourComponents x).1
  | 1 => (cycleFourComponents x).2.1
  | 2 => (cycleFourComponents x).2.2.1
  | 3 => (cycleFourComponents x).2.2.2

theorem cycleFourComponent_eigen_fun : ∀ j : Fin 4, ∀ g : Fin 4 → Fin 4, Function.Injective g →
    ∑ a : Fin 4, ∑ b : Fin 4, (if a < b ∧ (cycleGraph 4).Adj a b then
      cycleFourComponent j g - cycleFourComponent j (Equiv.swap a b ∘ g)
      else 0) = cycleFourEigenvalue j * cycleFourComponent j g := by
  decide +kernel

theorem cycleFourComponent_sum_fun : ∀ g : Fin 4 → Fin 4, Function.Injective g →
    ∑ j, cycleFourComponent j g = if g = id then 23 else -1 := by
  decide +kernel

theorem cycleFourComponent_sum (x : Fin 4 ↪ Fin 4) :
    ∑ j, cycleFourComponent j x = if x = Function.Embedding.refl _ then 23 else -1 := by
  rw [cycleFourComponent_sum_fun x x.injective]
  refine if_congr ⟨fun h => DFunLike.coe_injective h, fun h => ?_⟩ rfl rfl
  rw [h]
  rfl

theorem cycleFourComponents_multiset :
    (univ.filter Function.Injective : Finset (Fin 4 → Fin 4)).val.map cycleFourComponents =
      Multiset.replicate 1 (8, 6, 8, 1) + Multiset.replicate 4 (4, 0, -4, -1) +
      Multiset.replicate 8 (-2, 0, 2, -1) + Multiset.replicate 2 (2, -6, 2, 1) +
      Multiset.replicate 1 (-4, 6, -4, 1) + Multiset.replicate 8 (-1, 0, -1, 1) := by
  decide +kernel

abbrev cycleFourRates : Matrix (Fin 4) (Fin 4) ℝ := unitRates (cycleGraph 4)

theorem cycleFour_interchange_eigen (j : Fin 4) :
    generator (interchangeRates 4 cycleFourRates) *ᵥ
        (fun x : Fin 4 ↪ Fin 4 => (cycleFourComponent j x : ℝ)) =
      (cycleFourEigenvalue j : ℝ) • fun x : Fin 4 ↪ Fin 4 => (cycleFourComponent j x : ℝ) :=
  generator_interchange_unitRates_mulVec_int _ (fun x => cycleFourComponent j x) _
    fun x => cycleFourComponent_eigen_fun j x x.injective

theorem exp_neg_four_mul (t : ℝ) : Real.exp (-4 * t) = Real.exp (-2 * t) ^ 2 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem exp_neg_six_mul (t : ℝ) : Real.exp (-6 * t) = Real.exp (-2 * t) ^ 3 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem exp_neg_eight_mul (t : ℝ) : Real.exp (-8 * t) = Real.exp (-2 * t) ^ 4 := by
  rw [← Real.exp_nat_mul]
  ring_nf

theorem transitionMatrix_symm_apply {S : Type} [Fintype S] [DecidableEq S] {q : S → S → ℝ}
    (hq : IsReversibleRates q) (t : ℝ) (x y : S) :
    transitionMatrix (generator q) t x y = transitionMatrix (generator q) t y x :=
  ((transitionMatrix_isSymm (generator_isSymm hq.1) t).apply x y).symm

theorem cycleFour_interchange_row (t : ℝ) (y : Fin 4 ↪ Fin 4) :
    transitionMatrix (generator (interchangeRates 4 cycleFourRates)) t
        (Function.Embedding.refl _) y =
      (1 + ∑ j, Real.exp (-(cycleFourEigenvalue j : ℝ) * t) * (cycleFourComponent j y : ℝ)) /
        24 := by
  have hδ : (fun z : Fin 4 ↪ Fin 4 => if z = Function.Embedding.refl _ then (24 : ℝ) else 0) =
      (fun _ => (1 : ℝ)) + ∑ j, fun z : Fin 4 ↪ Fin 4 => (cycleFourComponent j z : ℝ) := by
    funext z
    have h := congrArg (fun m : ℤ => (m : ℝ)) (cycleFourComponent_sum z)
    simp only [Int.cast_sum] at h
    rw [Pi.add_apply, Finset.sum_apply, h]
    split_ifs <;> norm_num
  have hP : transitionMatrix (generator (interchangeRates 4 cycleFourRates)) t *ᵥ
      (fun z : Fin 4 ↪ Fin 4 => if z = Function.Embedding.refl _ then (24 : ℝ) else 0) =
      (fun _ => (1 : ℝ)) + ∑ j, Real.exp (-(cycleFourEigenvalue j : ℝ) * t) •
        fun z : Fin 4 ↪ Fin 4 => (cycleFourComponent j z : ℝ) := by
    rw [hδ, Matrix.mulVec_add, Matrix.mulVec_sum, transitionMatrix_mulVec_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => transitionMatrix_mulVec (cycleFour_interchange_eigen j) t
  have hy := congrFun hP y
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
  rw [transitionMatrix_symm_apply (isReversibleRates_interchange_unitRates 4 (cycleGraph 4)) t
    (Function.Embedding.refl _) y]
  linarith

theorem card_embedding_fin_four : Fintype.card (Fin 4 ↪ Fin 4) = 24 := by
  rw [Fintype.card_embedding_eq]
  rfl

def cycleFourDensityTerm (u : ℝ) (c : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  |u * c.1 + u ^ 2 * c.2.1 + u ^ 3 * c.2.2.1 + u ^ 4 * c.2.2.2|

theorem cycleFour_interchange_distance (t : ℝ) :
    worstCaseDistance (generator (interchangeRates 4 cycleFourRates)) t =
      (∑ y : Fin 4 ↪ Fin 4, cycleFourDensityTerm (Real.exp (-2 * t)) (cycleFourComponents y)) /
        48 := by
  rw [worstCaseDistance_interchange, card_embedding_fin_four]
  unfold totalVariation
  have key : ∀ X : ℝ, |(1 + X) / 24 - 1 / ((24 : ℕ) : ℝ)| = |X| / 24 := fun X => by
    rw [show (1 + X) / 24 - 1 / ((24 : ℕ) : ℝ) = X / 24 by push_cast; ring, abs_div]
    norm_num
  have hterm : ∀ y : Fin 4 ↪ Fin 4,
      |transitionMatrix (generator (interchangeRates 4 cycleFourRates)) t
          (Function.Embedding.refl _) y - 1 / ((24 : ℕ) : ℝ)| =
        cycleFourDensityTerm (Real.exp (-2 * t)) (cycleFourComponents y) / 24 := by
    intro y
    rw [cycleFour_interchange_row, Fin.sum_univ_four, key]
    have e0 : cycleFourEigenvalue 0 = 2 := rfl
    have e1 : cycleFourEigenvalue 1 = 4 := rfl
    have e2 : cycleFourEigenvalue 2 = 6 := rfl
    have e3 : cycleFourEigenvalue 3 = 8 := rfl
    rw [e0, e1, e2, e3]
    simp only [cycleFourComponent, Int.cast_ofNat, exp_neg_four_mul, exp_neg_six_mul,
      exp_neg_eight_mul]
    rfl
  simp only [hterm, ← Finset.sum_div]
  ring

theorem cycleFour_interchange_formula {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    (∑ y : Fin 4 ↪ Fin 4, cycleFourDensityTerm u (cycleFourComponents y)) / 48 =
      7 / 6 * u - u ^ 2 / 4 - u ^ 3 / 6 - u ^ 4 / 24 := by
  have hsum : ∑ y : Fin 4 ↪ Fin 4, cycleFourDensityTerm u (cycleFourComponents y) =
      (((univ.filter Function.Injective : Finset (Fin 4 → Fin 4)).val.map
        cycleFourComponents).map (cycleFourDensityTerm u)).sum := by
    rw [sum_embedding_eq_sum_filter_injective
      (fun g : Fin 4 → Fin 4 => cycleFourDensityTerm u (cycleFourComponents g)), Multiset.map_map]
    rfl
  rw [hsum, cycleFourComponents_multiset]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have h2 := pow_pos hu 2
  have h3 := pow_pos hu 3
  have h4 := pow_pos hu 4
  have e1 : cycleFourDensityTerm u (8, 6, 8, 1) = 8 * u + 6 * u ^ 2 + 8 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by positivity)]
    ring
  have e2 : cycleFourDensityTerm u (4, 0, -4, -1) = 4 * u - 4 * u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by nlinarith)]
    ring
  have e3 : cycleFourDensityTerm u (-2, 0, 2, -1) = 2 * u - 2 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  have e4 : cycleFourDensityTerm u (2, -6, 2, 1) = 2 * u - 6 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_pos (by nlinarith)]
    ring
  have e5 : cycleFourDensityTerm u (-4, 6, -4, 1) = 4 * u - 6 * u ^ 2 + 4 * u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  have e6 : cycleFourDensityTerm u (-1, 0, -1, 1) = u + u ^ 3 - u ^ 4 := by
    unfold cycleFourDensityTerm
    push_cast
    rw [abs_of_neg (by nlinarith)]
    ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast
  ring

def cycleFourWalkFunction : Fin 3 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![2, 0, -2, 0], ![1, -1, 1, -1]]

def cycleFourWalkEigenvalue : Fin 3 → ℤ := ![0, 2, 4]

def cycleFourAgreement : Fin 4 → ℕ := ![2, 1, 0, 1]

def cycleFourDisagreement : Fin 4 → ℕ := ![0, 1, 2, 1]

theorem cycleFourWalkFunction_eigen_int : ∀ j : Fin 3, ∀ i : Fin 4,
    ∑ r : Fin 4, (if (cycleGraph 4).Adj i r then
      cycleFourWalkFunction j i - cycleFourWalkFunction j r else 0) =
      cycleFourWalkEigenvalue j * cycleFourWalkFunction j i := by
  decide +kernel

theorem cycleFourWalkFunction_sum : ∀ i : Fin 4,
    ∑ j, cycleFourWalkFunction j i = if i = 0 then 4 else 0 := by
  decide +kernel

theorem cycleFour_walk_eigen (j : Fin 3) :
    generator cycleFourRates *ᵥ (fun i => (cycleFourWalkFunction j i : ℝ)) =
      (cycleFourWalkEigenvalue j : ℝ) • fun i => (cycleFourWalkFunction j i : ℝ) :=
  generator_unitRates_mulVec_int _ _ _ (cycleFourWalkFunction_eigen_int j)

theorem cycleFour_walk_row (k : ℕ) (t : ℝ) (y : Fin k → Fin 4) :
    transitionMatrix (generator (independentWalksRates k cycleFourRates)) t 0 y =
      (∏ ν, ((1 + Real.exp (-2 * t)) ^ cycleFourAgreement (y ν) *
        (1 - Real.exp (-2 * t)) ^ cycleFourDisagreement (y ν))) / 4 ^ k := by
  have hs : ∀ i : Fin 4, ∑ j, (cycleFourWalkFunction j i : ℝ) = if i = 0 then 4 else 0 := by
    intro i
    have h := congrArg (fun m : ℤ => (m : ℝ)) (cycleFourWalkFunction_sum i)
    simp only [Int.cast_sum] at h
    rw [h]
    split_ifs <;> norm_num
  have hδ : (fun z : Fin k → Fin 4 => ∏ ν, ∑ j, (cycleFourWalkFunction j (z ν) : ℝ)) =
      fun z => if z = 0 then (4 : ℝ) ^ k else 0 := by
    funext z
    simp only [hs]
    rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hz : z = 0
    · subst hz
      simp
    · rw [ite_eq_right hz, ite_eq_right]
      intro h
      exact hz (funext fun ν => h ν (Finset.mem_univ ν))
  have hP := transitionMatrix_independentWalksRates_mulVec_prod_sum (k := k) cycleFourRates
    (fun j i => (cycleFourWalkFunction j i : ℝ)) (fun j => (cycleFourWalkEigenvalue j : ℝ))
    cycleFour_walk_eigen t
  rw [hδ] at hP
  have hy := congrFun hP y
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hy
  rw [transitionMatrix_symm_apply (isReversibleRates_independentWalks_unitRates k (cycleGraph 4)) t
    0 y, eq_div_iff (by positivity), hy]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fin.sum_univ_three]
  have e0 : cycleFourWalkEigenvalue 0 = 0 := rfl
  have e1 : cycleFourWalkEigenvalue 1 = 2 := rfl
  have e2 : cycleFourWalkEigenvalue 2 = 4 := rfl
  rw [e0, e1, e2]
  push_cast
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, exp_neg_four_mul]
  generalize Real.exp (-2 * t) = u
  generalize y ν = i
  fin_cases i <;>
    simp [cycleFourWalkFunction, cycleFourAgreement, cycleFourDisagreement] <;> ring

theorem independentWalksRates_cycleFour_add {k : ℕ} (c y z : Fin k → Fin 4) :
    independentWalksRates k cycleFourRates (y + c) (z + c) =
      independentWalksRates k cycleFourRates y z := by
  unfold independentWalksRates
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hadj : ∀ i j c : Fin 4, (cycleGraph 4).Adj (i + c) (j + c) ↔ (cycleGraph 4).Adj i j := by
    decide
  simp only [Pi.add_apply, add_left_inj, cycleFourRates, unitRates_apply, hadj]

theorem cycleFour_walk_distance (k : ℕ) (t : ℝ) :
    worstCaseDistance (generator (independentWalksRates k cycleFourRates)) t =
      (∑ y : Fin k → Fin 4, |(1 + Real.exp (-2 * t)) ^ (∑ ν, cycleFourAgreement (y ν)) *
        (1 - Real.exp (-2 * t)) ^ (∑ ν, cycleFourDisagreement (y ν)) - 1|) / (2 * 4 ^ k) := by
  rw [worstCaseDistance_eq_of_transitive 0 (fun x => ⟨Equiv.addRight x, by simp,
    fun y z => independentWalksRates_cycleFour_add x y z⟩)]
  unfold totalVariation
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have key : ∀ X : ℝ, X / 4 ^ k - 1 / ((4 ^ k : ℕ) : ℝ) = (X - 1) / 4 ^ k := fun X => by
    push_cast
    ring
  have hterm : ∀ y : Fin k → Fin 4,
      |transitionMatrix (generator (independentWalksRates k cycleFourRates)) t 0 y -
          1 / ((4 ^ k : ℕ) : ℝ)| =
        |(1 + Real.exp (-2 * t)) ^ (∑ ν, cycleFourAgreement (y ν)) *
          (1 - Real.exp (-2 * t)) ^ (∑ ν, cycleFourDisagreement (y ν)) - 1| / 4 ^ k := by
    intro y
    rw [cycleFour_walk_row, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]
  simp only [hterm, ← Finset.sum_div, div_div]
  ring

def walkTerm (u : ℝ) (p : ℕ × ℕ) : ℝ := |(1 + u) ^ p.1 * (1 - u) ^ p.2 - 1|

theorem cycleFour_walk_multiset_four :
    (Finset.univ : Finset (Fin 4 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) =
      Multiset.replicate 1 (0, 8) + Multiset.replicate 8 (1, 7) + Multiset.replicate 28 (2, 6) +
      Multiset.replicate 56 (3, 5) + Multiset.replicate 70 (4, 4) + Multiset.replicate 56 (5, 3) +
      Multiset.replicate 28 (6, 2) + Multiset.replicate 8 (7, 1) + Multiset.replicate 1 (8, 0) := by
  decide +kernel

theorem cycleFour_walk_multiset_three :
    (Finset.univ : Finset (Fin 3 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) =
      Multiset.replicate 1 (0, 6) + Multiset.replicate 6 (1, 5) + Multiset.replicate 15 (2, 4) +
      Multiset.replicate 20 (3, 3) + Multiset.replicate 15 (4, 2) + Multiset.replicate 6 (5, 1) +
      Multiset.replicate 1 (6, 0) := by
  decide +kernel

theorem walkTerm_of_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) {j l : ℕ} (hjl : j ≤ l) :
    walkTerm u (j, l) = 1 - (1 + u) ^ j * (1 - u) ^ l := by
  unfold walkTerm
  have h : (1 + u) ^ j * (1 - u) ^ l = ((1 + u) * (1 - u)) ^ j * (1 - u) ^ (l - j) := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjl]
  have h1 : (1 + u) ^ j * (1 - u) ^ l ≤ 1 := by
    rw [h]
    calc ((1 + u) * (1 - u)) ^ j * (1 - u) ^ (l - j) ≤ 1 * (1 - u) ^ (l - j) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by nlinarith) (by nlinarith))
            (pow_nonneg (by linarith) _)
      _ ≤ 1 := by
          rw [one_mul]
          exact pow_le_one₀ (by linarith) (by linarith)
  simp only
  rw [abs_of_nonpos (by linarith)]
  ring

theorem walkTerm_of_one_lt {u : ℝ} {j l : ℕ} (h : 1 < (1 + u) ^ j * (1 - u) ^ l) :
    walkTerm u (j, l) = (1 + u) ^ j * (1 - u) ^ l - 1 := by
  unfold walkTerm
  simp only
  rw [abs_of_pos (by linarith)]

theorem walk_step {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (j l : ℕ) :
    (1 + u) ^ j * (1 - u) ^ (l + 1) ≤ (1 + u) ^ (j + 1) * (1 - u) ^ l := by
  have h : (1 + u) ^ (j + 1) * (1 - u) ^ l - (1 + u) ^ j * (1 - u) ^ (l + 1) =
      (1 + u) ^ j * (1 - u) ^ l * (2 * u) := by ring
  have : 0 ≤ (1 + u) ^ j * (1 - u) ^ l * (2 * u) := by
    have : 0 ≤ 1 - u := by linarith
    positivity
  linarith

theorem walk_five_three {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    1 < (1 + u) ^ 5 * (1 - u) ^ 3 := by
  have h : (1 + u) ^ 5 * (1 - u) ^ 3 - 1 =
      u * ((2 - 2 * u - 6 * u ^ 2) + u ^ 4 * (6 + 2 * u - 2 * u ^ 2 - u ^ 3)) := by ring
  have hA : 0 < 2 - 2 * u - 6 * u ^ 2 := by nlinarith
  have hB : 0 ≤ u ^ 4 * (6 + 2 * u - 2 * u ^ 2 - u ^ 3) := by
    have : 0 ≤ 6 + 2 * u - 2 * u ^ 2 - u ^ 3 := by nlinarith
    positivity
  nlinarith [mul_pos hu (add_pos_of_pos_of_nonneg hA hB)]

theorem walk_four_two {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    1 < (1 + u) ^ 4 * (1 - u) ^ 2 := by
  have h : (1 + u) ^ 4 * (1 - u) ^ 2 - 1 =
      u * ((2 - u - 4 * u ^ 2 - u ^ 3) + u ^ 4 * (2 + u)) := by ring
  have hA : 0 < 2 - u - 4 * u ^ 2 - u ^ 3 := by nlinarith
  have hB : 0 ≤ u ^ 4 * (2 + u) := by positivity
  nlinarith [mul_pos hu (add_pos_of_pos_of_nonneg hA hB)]

theorem cycleFour_walk_formula_four {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    (∑ y : Fin 4 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) / (2 * 4 ^ 4) =
      (280 * u + 140 * u ^ 2 - 280 * u ^ 3 - 210 * u ^ 4 + 168 * u ^ 5 + 140 * u ^ 6
        - 40 * u ^ 7 - 35 * u ^ 8) / 256 := by
  have hsum : ∑ y : Fin 4 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)) =
      (((Finset.univ : Finset (Fin 4 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)))).map
          (walkTerm u)).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, cycleFour_walk_multiset_four]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have hu1 : u ≤ 1 := by linarith
  have p5 := walk_five_three hu hu3
  have p6 := (walk_step hu.le hu1 5 2).trans_lt' p5
  have p7 := (walk_step hu.le hu1 6 1).trans_lt' p6
  have p8 := (walk_step hu.le hu1 7 0).trans_lt' p7
  rw [walkTerm_of_le hu.le hu1 (by norm_num : 0 ≤ 8),
    walkTerm_of_le hu.le hu1 (by norm_num : 1 ≤ 7),
    walkTerm_of_le hu.le hu1 (by norm_num : 2 ≤ 6), walkTerm_of_le hu.le hu1 (by norm_num : 3 ≤ 5),
    walkTerm_of_le hu.le hu1 (by norm_num : 4 ≤ 4), walkTerm_of_one_lt p5, walkTerm_of_one_lt p6,
    walkTerm_of_one_lt p7, walkTerm_of_one_lt p8]
  push_cast
  ring

theorem cycleFour_walk_formula_three {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 1 / 3) :
    (∑ y : Fin 3 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν))) / (2 * 4 ^ 3) =
      (60 * u + 30 * u ^ 2 - 40 * u ^ 3 - 30 * u ^ 4 + 12 * u ^ 5 + 10 * u ^ 6) / 64 := by
  have hsum : ∑ y : Fin 3 → Fin 4, walkTerm u
        (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)) =
      (((Finset.univ : Finset (Fin 3 → Fin 4)).val.map
        (fun y => (∑ ν, cycleFourAgreement (y ν), ∑ ν, cycleFourDisagreement (y ν)))).map
          (walkTerm u)).sum := by
    rw [Multiset.map_map]
    rfl
  rw [hsum, cycleFour_walk_multiset_three]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul]
  have hu1 : u ≤ 1 := by linarith
  have p4 := walk_four_two hu hu3
  have p5 := (walk_step hu.le hu1 4 1).trans_lt' p4
  have p6 := (walk_step hu.le hu1 5 0).trans_lt' p5
  rw [walkTerm_of_le hu.le hu1 (by norm_num : 0 ≤ 6),
    walkTerm_of_le hu.le hu1 (by norm_num : 1 ≤ 5),
    walkTerm_of_le hu.le hu1 (by norm_num : 2 ≤ 4), walkTerm_of_le hu.le hu1 (by norm_num : 3 ≤ 3),
    walkTerm_of_one_lt p4, walkTerm_of_one_lt p5, walkTerm_of_one_lt p6]
  push_cast
  ring

end

end B0155
