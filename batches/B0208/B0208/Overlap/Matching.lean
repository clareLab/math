module

public import B0208.Overlap.Moved

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208

theorem sum_mul_prod_erase_add_prod_le {α : Type*} [DecidableEq α] (F : Finset α)
    {β γ : α → ℝ} (hβ : ∀ j, 0 ≤ β j) (hγ : ∀ j, 0 ≤ γ j) :
    ∑ k ∈ F, β k * ∏ j ∈ F.erase k, γ j + ∏ j ∈ F, γ j ≤ ∏ j ∈ F, (β j + γ j) := by
  refine Finset.induction_on F (by simp) ?_
  intro a F ha ih
  have hsum : ∑ k ∈ insert a F, β k * ∏ j ∈ (insert a F).erase k, γ j =
      β a * ∏ j ∈ F, γ j + γ a * ∑ k ∈ F, β k * ∏ j ∈ F.erase k, γ j := by
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : a ≠ k := fun h => ha (h ▸ hk)
    rw [Finset.erase_insert_of_ne hka,
      Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
    ring
  rw [hsum, Finset.prod_insert ha, Finset.prod_insert ha]
  have hP : ∏ j ∈ F, γ j ≤ ∏ j ∈ F, (β j + γ j) :=
    Finset.prod_le_prod₀ (fun j _ => hγ j) fun j _ => le_add_of_nonneg_left (hβ j)
  have h1 := mul_le_mul_of_nonneg_left hP (hβ a)
  have h2 := mul_le_mul_of_nonneg_left ih (hγ a)
  nlinarith

theorem eight_mul_max_sq_le (m : ℕ) : 8 * (max 1 m) ^ 2 ≤ 9 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have h1 : max 1 (k + 1) = k + 1 := max_eq_right (by omega)
      have h2 : max 1 k = k := max_eq_right (by omega)
      rw [h1]
      rw [h2] at ih
      rw [pow_succ]
      have h3 : 2 * k + 1 ≤ k ^ 2 := by nlinarith [Nat.mul_le_mul_right k h]
      calc 8 * (k + 1) ^ 2 = 8 * k ^ 2 + 8 * (2 * k + 1) := by ring
        _ ≤ 8 * k ^ 2 + 8 * k ^ 2 := by gcongr
        _ = 2 * (8 * k ^ 2) := by ring
        _ ≤ 2 * (9 * 2 ^ k) := by gcongr
        _ = 9 * (2 ^ k * 2) := by ring

theorem max_sq_mul_half_pow_le (m : ℕ) :
    ((max 1 m : ℕ) : ℝ) ^ 2 * (1 / 2) ^ m ≤ 9 / 8 := by
  have h : ((8 * (max 1 m) ^ 2 : ℕ) : ℝ) ≤ ((9 * 2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast eight_mul_max_sq_le m
  push_cast at h ⊢
  have h2 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hp, h2]

variable {n r : ℕ}

def rowMovedSet (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n)) (i : Fin r) : Finset (Fin r) :=
  univ.filter fun j => ι (i, j) ∈ movedSet π

def rowFixedSet (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n)) (i : Fin r) : Finset (Fin r) :=
  univ.filter fun j => ι (i, j) ∉ movedSet π

def rowConfigurations (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n)) (i : Fin r) :
    Finset (Fin r → Fin 2) :=
  univ.filter fun w => ∀ j, w j = 1 → ι (i, j) ∈ movedSet π

def configurationSet (ι : Fin r × Fin r → Fin n) (z : Fin r → Fin r → Fin 2) : Finset (Fin n) :=
  (univ.filter fun p : Fin r × Fin r => z p.1 p.2 = 1).image ι

noncomputable def rowEntry (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (i : Fin r)
    (w : Fin r → Fin 2) (k : Fin r) : ℂ :=
  ξ i k * ∏ j, (if ι (i, j) ∈ movedSet π then (if (w j = 1 ↔ k = j) then 1 else 0)
    else fixedValue (H (ι (i, j))) (if k = j then 1 else 0))

theorem mem_configurationSet {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (z : Fin r → Fin r → Fin 2) (p : Fin r × Fin r) :
    ι p ∈ configurationSet ι z ↔ z p.1 p.2 = 1 := by
  simp only [configurationSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← hι h]
    exact ha
  · intro h
    exact ⟨p, h, rfl⟩

theorem ite_eq_one_iff_fin_two (b : Prop) [Decidable b] :
    ((if b then 1 else 0 : Fin 2) = 1) ↔ b := by
  by_cases h : b <;> simp [h]

theorem fixedSiteMatrix_configurationSet {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) (π : Perm (Fin n)) (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ξ : Fin r → Fin r → ℂ) (z : Fin r → Fin r → Fin 2) (i k : Fin r) :
    fixedSiteMatrix ι π H ξ (configurationSet ι z) i k = rowEntry ι π H ξ i (z i) k := by
  simp only [fixedSiteMatrix, Matrix.of_apply, rowEntry]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hm : ι (i, j) ∈ movedSet π
  · simp only [siteFactor, hm, ↓reduceIte, mem_configurationSet hι z (i, j),
      ite_eq_one_iff_fin_two]
  · simp only [siteFactor, hm, ↓reduceIte]

theorem sum_powerset_eq_sum_piFinset {ι : Fin r × Fin r → Fin n} (hι : Function.Injective ι)
    (π : Perm (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ T ∈ (movedSet π ∩ univ.image ι).powerset, f T =
      ∑ z ∈ Fintype.piFinset (rowConfigurations ι π), f (configurationSet ι z) := by
  symm
  refine Finset.sum_nbij' (configurationSet ι) (fun T i j => if ι (i, j) ∈ T then 1 else 0)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Fintype.mem_piFinset, rowConfigurations, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz
    rw [Finset.mem_powerset]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter] at hp
    exact Finset.mem_inter.mpr ⟨hz p.1 p.2 hp.2, Finset.mem_image_of_mem ι (Finset.mem_univ p)⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    simp only [Fintype.mem_piFinset, rowConfigurations, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro i j
    split_ifs with h
    · exact fun _ => (Finset.mem_inter.mp (hT h)).1
    · intro h'
      exact absurd h' (by decide)
  · intro z _
    funext i j
    simp only [mem_configurationSet hι z (i, j)]
    rcases Fin.exists_fin_two.mp ⟨z i j, rfl⟩ with h | h <;> simp [h]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_one_iff_fin_two] at hp
      exact hp
    · intro hq
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hT hq)).2
      rw [mem_configurationSet hι]
      simp only [ite_eq_one_iff_fin_two]
      exact hq
  · intro z _
    rfl

theorem rowEntry_eq_zero_of_mem_rowMovedSet (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (i : Fin r)
    {k : Fin r} (hk : ι (i, k) ∈ movedSet π) {w : Fin r → Fin 2}
    (hw : w ∈ rowConfigurations ι π i) (hne : w ≠ Pi.single k 1) :
    rowEntry ι π H ξ i w k = 0 := by
  simp only [rowConfigurations, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ (Pi.single k 1 : Fin r → Fin 2) j := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hne (funext hc)
  rw [rowEntry]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  by_cases hjk : j = k
  · subst hjk
    have h0 : w j ≠ 1 := by simpa using hj
    simp [hk, h0]
  · have h1 : w j = 1 := by
      rcases Fin.exists_fin_two.mp ⟨w j, rfl⟩ with h | h
      · exact absurd h (by simpa [Pi.single_apply, hjk] using hj)
      · exact h
    have hm := hw j h1
    simp [hm, h1, Ne.symm hjk]

theorem rowEntry_eq_zero_of_mem_rowFixedSet (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin r → Fin r → ℂ) (i : Fin r)
    {k : Fin r} (hk : ι (i, k) ∉ movedSet π) {w : Fin r → Fin 2}
    (hw : w ∈ rowConfigurations ι π i) (hne : w ≠ 0) :
    rowEntry ι π H ξ i w k = 0 := by
  simp only [rowConfigurations, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := not_forall.mp fun h => hne (funext h)
  have h1 : w j = 1 := by
    rcases Fin.exists_fin_two.mp ⟨w j, rfl⟩ with h | h
    · exact absurd h hj
    · exact h
  have hm := hw j h1
  have hjk : k ≠ j := by
    rintro rfl
    exact hk hm
  rw [rowEntry]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  simp [hm, h1, hjk]

theorem norm_sq_rowEntry_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1)
    (i : Fin r) (w : Fin r → Fin 2) (k : Fin r) :
    ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤ ∏ j, ‖if ι (i, j) ∈ movedSet π then
      (if (w j = 1 ↔ k = j) then (1 : ℂ) else 0)
        else fixedValue (H (ι (i, j))) (if k = j then 1 else 0)‖ ^ 2 := by
  rw [rowEntry, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  have h1 : ‖ξ i k‖ ^ 2 ≤ 1 := by nlinarith [hξ i k, norm_nonneg (ξ i k)]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => sq_nonneg _) h1

theorem norm_sq_rowEntry_single_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1)
    (i : Fin r) {k : Fin r} (hk : ι (i, k) ∈ movedSet π) :
    ‖rowEntry ι π H ξ i (Pi.single k 1) k‖ ^ 2 ≤
      ∏ j ∈ rowFixedSet ι π i, ‖fixedValue (H (ι (i, j))) 0‖ ^ 2 := by
  refine (norm_sq_rowEntry_le ι π H hξ i _ k).trans (le_of_eq ?_)
  rw [rowFixedSet, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hm : ι (i, j) ∈ movedSet π
  · by_cases hjk : j = k
    · subst hjk
      simp [hm]
    · simp [hm, hjk, Ne.symm hjk]
  · have hjk : k ≠ j := by
      rintro rfl
      exact hm hk
    simp [hm, hjk]

theorem norm_sq_rowEntry_zero_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    (H : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1)
    (i : Fin r) {k : Fin r} (hk : k ∈ rowFixedSet ι π i) :
    ‖rowEntry ι π H ξ i 0 k‖ ^ 2 ≤ ‖fixedValue (H (ι (i, k))) 1‖ ^ 2 *
      ∏ j ∈ (rowFixedSet ι π i).erase k, ‖fixedValue (H (ι (i, j))) 0‖ ^ 2 := by
  refine (norm_sq_rowEntry_le ι π H hξ i 0 k).trans (le_of_eq ?_)
  have hk' : ι (i, k) ∉ movedSet π := (Finset.mem_filter.mp hk).2
  have e : ∀ j, ‖if ι (i, j) ∈ movedSet π then
      (if ((0 : Fin r → Fin 2) j = 1 ↔ k = j) then (1 : ℂ) else 0)
        else fixedValue (H (ι (i, j))) (if k = j then 1 else 0)‖ ^ 2 =
      if j ∈ rowFixedSet ι π i then ‖fixedValue (H (ι (i, j))) (if k = j then 1 else 0)‖ ^ 2
        else 1 := by
    intro j
    by_cases hm : ι (i, j) ∈ movedSet π
    · have hjk : k ≠ j := by
        rintro rfl
        exact hk' hm
      simp [rowFixedSet, hm, hjk]
    · simp [rowFixedSet, hm]
  simp only [e]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_prod_erase _ _ hk]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjk : k ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
  simp [hjk]

theorem sum_rowConfigurations_le (ι : Fin r × Fin r → Fin n) (π : Perm (Fin n))
    {H : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hrow : ∀ q a, ∑ c, ‖H q a c‖ ^ 2 ≤ 1)
    {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1) (i : Fin r) :
    ∑ w ∈ rowConfigurations ι π i, ∑ k, ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤
      ((max 1 (rowMovedSet ι π i).card : ℕ) : ℝ) := by
  set F := rowFixedSet ι π i
  set a := ∏ j ∈ F, ‖fixedValue (H (ι (i, j))) 0‖ ^ 2
  have hβ : ∀ j, 0 ≤ ‖fixedValue (H (ι (i, j))) 1‖ ^ 2 := fun j => sq_nonneg _
  have hγ : ∀ j, 0 ≤ ‖fixedValue (H (ι (i, j))) 0‖ ^ 2 := fun j => sq_nonneg _
  have ha0 : 0 ≤ a := Finset.prod_nonneg fun j _ => hγ j
  have hprod : ∏ j ∈ F, (‖fixedValue (H (ι (i, j))) 1‖ ^ 2 +
      ‖fixedValue (H (ι (i, j))) 0‖ ^ 2) ≤ 1 :=
    prod_le_one_of_nonneg_of_le (fun j _ => add_nonneg (hβ j) (hγ j)) fun j _ => by
      rw [add_comm]
      exact norm_sq_fixedValue_add_le_of_sum_norm_sq_row_le (hrow _)
  have hS := sum_mul_prod_erase_add_prod_le F hβ hγ
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ k ∈ F, ‖fixedValue (H (ι (i, k))) 1‖ ^ 2 *
        ∏ j ∈ F.erase k, ‖fixedValue (H (ι (i, j))) 0‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hβ k) (Finset.prod_nonneg fun j _ => hγ j)
    linarith
  rw [Finset.sum_comm]
  have hmoved : ∀ k ∈ rowMovedSet ι π i,
      ∑ w ∈ rowConfigurations ι π i, ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤ a := by
    intro k hk
    have hk' : ι (i, k) ∈ movedSet π := (Finset.mem_filter.mp hk).2
    have hmem : (Pi.single k 1 : Fin r → Fin 2) ∈ rowConfigurations ι π i := by
      simp only [rowConfigurations, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      by_cases hjk : j = k
      · rw [hjk]
        exact hk'
      · simp [hjk] at hj
    rw [Finset.sum_eq_single_of_mem _ hmem fun w hw hne => by
      rw [rowEntry_eq_zero_of_mem_rowMovedSet ι π H ξ i hk' hw hne, norm_zero]
      norm_num]
    exact norm_sq_rowEntry_single_le ι π H hξ i hk'
  have hfixed : ∀ k ∈ F,
      ∑ w ∈ rowConfigurations ι π i, ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤
        ‖fixedValue (H (ι (i, k))) 1‖ ^ 2 *
          ∏ j ∈ F.erase k, ‖fixedValue (H (ι (i, j))) 0‖ ^ 2 := by
    intro k hk
    have hk' : ι (i, k) ∉ movedSet π := (Finset.mem_filter.mp hk).2
    have hmem : (0 : Fin r → Fin 2) ∈ rowConfigurations ι π i := by
      simp [rowConfigurations]
    rw [Finset.sum_eq_single_of_mem _ hmem fun w hw hne => by
      rw [rowEntry_eq_zero_of_mem_rowFixedSet ι π H ξ i hk' hw hne, norm_zero]
      norm_num]
    exact norm_sq_rowEntry_zero_le ι π H hξ i hk
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin r))
    (fun k => ι (i, k) ∈ movedSet π)
    (fun k => ∑ w ∈ rowConfigurations ι π i, ‖rowEntry ι π H ξ i w k‖ ^ 2)
  rw [← hsplit]
  have h1 : ∑ k ∈ univ.filter (fun k => ι (i, k) ∈ movedSet π),
      ∑ w ∈ rowConfigurations ι π i, ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤
        (rowMovedSet ι π i).card * a := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hmoved
  have h2 : ∑ k ∈ univ.filter (fun k => ¬ ι (i, k) ∈ movedSet π),
      ∑ w ∈ rowConfigurations ι π i, ‖rowEntry ι π H ξ i w k‖ ^ 2 ≤ 1 - a := by
    refine (Finset.sum_le_sum hfixed).trans ?_
    linarith
  rcases Nat.eq_zero_or_pos (rowMovedSet ι π i).card with h0 | hpos
  · rw [h0] at h1 ⊢
    simp only [CharP.cast_eq_zero, zero_mul] at h1
    norm_num
    linarith
  · have hm1 : max 1 (rowMovedSet ι π i).card = (rowMovedSet ι π i).card := max_eq_right hpos
    rw [hm1]
    have hc : (1 : ℝ) ≤ (rowMovedSet ι π i).card := by exact_mod_cast hpos
    nlinarith

end B0208
