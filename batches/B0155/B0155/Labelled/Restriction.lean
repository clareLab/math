module

public import B0155.Labelled.PermutationRepresentation
public import B0155.Labelled.LabelSide

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n k : ℕ}

theorem filter_val_lt_eq_map (hkn : k ≤ n) :
    (univ.filter fun a : Fin n => (a : ℕ) < k) = univ.map (Fin.castLEEmb hkn) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    exact ⟨⟨a, h⟩, Fin.ext rfl⟩
  · rintro ⟨a', rfl⟩
    exact a'.2

theorem sum_ite_val_lt (hkn : k ≤ n) (G : Fin n → ℝ) :
    ∑ a : Fin n, (if (a : ℕ) < k then G a else 0) = ∑ a' : Fin k, G (Fin.castLE hkn a') := by
  rw [← Finset.sum_filter, filter_val_lt_eq_map hkn, Finset.sum_map]
  rfl

def restrictedRates (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if a ≠ b ∧ (a : ℕ) < k ∧ (b : ℕ) < k then (n : ℝ) / k else 0

theorem isEdgeRates_restrictedRates : IsEdgeRates (restrictedRates n k) := by
  refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a => by simp [restrictedRates], fun a b => ?_⟩
  · unfold restrictedRates
    refine if_congr ⟨fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩, fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
      rfl rfl
  · unfold restrictedRates
    split_ifs <;> positivity

theorem sum_mul_generator_completeRates (x : Fin n → ℝ) :
    ∑ a, x a * (generator (completeRates n) *ᵥ x) a = n * ∑ a, x a ^ 2 - (∑ a, x a) ^ 2 := by
  have h : ∀ a, (generator (completeRates n) *ᵥ x) a = n * x a - ∑ b, x b := by
    intro a
    rw [generator_mulVec_apply_rates]
    have : ∀ b, completeRates n a b * (x a - x b) = x a - x b := by
      intro b
      unfold completeRates
      split_ifs with h
      · subst h
        ring
      · ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have e : ∀ a, x a * (generator (completeRates n) *ᵥ x) a = n * x a ^ 2 - (∑ b, x b) * x a :=
    fun a => by rw [h]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem card_filter_val_lt (hkn : k ≤ n) :
    ((univ.filter fun a : Fin n => (a : ℕ) < k).card : ℝ) = k := by
  rw [filter_val_lt_eq_map hkn, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem sum_mul_generator_restrictedRates (hk : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    ∑ a, x a * (generator (restrictedRates n k) *ᵥ x) a =
      n * ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), x a ^ 2 -
        n / k * (∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), x a) ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  have hA := card_filter_val_lt hkn
  have h : ∀ a, (generator (restrictedRates n k) *ᵥ x) a =
      if (a : ℕ) < k then n / k * (k * x a -
        ∑ b ∈ univ.filter (fun b : Fin n => (b : ℕ) < k), x b) else 0 := by
    intro a
    rw [generator_mulVec_apply_rates]
    have : ∀ b, restrictedRates n k a b * (x a - x b) =
        if (a : ℕ) < k then (if (b : ℕ) < k then n / k * (x a - x b) else 0) else 0 := by
      intro b
      unfold restrictedRates
      by_cases hab : a = b
      · subst hab
        simp
      · by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k <;> simp [hab, ha, hb]
    simp only [this]
    split_ifs with ha
    · rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hA]
    · simp
  simp only [h, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have e : ∀ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k),
      x a * (n / k * (k * x a - ∑ b ∈ univ.filter (fun b : Fin n => (b : ℕ) < k), x b)) =
        n * x a ^ 2 - n / k * (x a * ∑ b ∈ univ.filter (fun b : Fin n => (b : ℕ) < k), x b) := by
    intro a _
    field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

theorem sq_add_le_of_sq_le {k m α β s : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hcs : β ^ 2 ≤ m * s) (hm0 : m = 0 → β = 0) :
    (α + β) ^ 2 ≤ (k + m) * s + (k + m) / k * α ^ 2 := by
  rcases hm.eq_or_lt with h0 | h0
  · rw [hm0 h0.symm, ← h0]
    simp only [add_zero]
    rw [div_self hk.ne', one_mul]
    nlinarith [mul_nonneg hk.le hs]
  · have h3 : 0 ≤ k * m * ((k + m) * s + (k + m) / k * α ^ 2 - (α + β) ^ 2) := by
      have e : k * m * ((k + m) * s + (k + m) / k * α ^ 2 - (α + β) ^ 2) =
          (k + m) * k * (m * s) + (k + m) * m * α ^ 2 - k * m * (α + β) ^ 2 := by
        field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (k + m) * k),
        sq_nonneg (m * α - k * β)]
    have h4 : 0 ≤ (k + m) * s + (k + m) / k * α ^ 2 - (α + β) ^ 2 :=
      nonneg_of_mul_nonneg_right h3 (by positivity : (0 : ℝ) < k * m)
    linarith

theorem restrictedRates_quadratic_le (hk : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    ∑ a, x a * (generator (restrictedRates n k) *ᵥ x) a ≤
      ∑ a, x a * (generator (completeRates n) *ᵥ x) a := by
  rw [sum_mul_generator_restrictedRates hk hkn, sum_mul_generator_completeRates]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum := Finset.sum_filter_add_sum_filter_not univ (fun a : Fin n => (a : ℕ) < k) x
  have hsq := Finset.sum_filter_add_sum_filter_not univ (fun a : Fin n => (a : ℕ) < k)
    fun a => x a ^ 2
  have hcard : ((univ.filter fun a : Fin n => (a : ℕ) < k).card : ℝ) +
      (univ.filter fun a : Fin n => ¬ (a : ℕ) < k).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (fun a : Fin n => (a : ℕ) < k)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [card_filter_val_lt hkn] at hcard
  have hcs : (∑ a ∈ univ.filter (fun a : Fin n => ¬ (a : ℕ) < k), x a) ^ 2 ≤
      (univ.filter fun a : Fin n => ¬ (a : ℕ) < k).card *
        ∑ a ∈ univ.filter (fun a : Fin n => ¬ (a : ℕ) < k), x a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (univ.filter fun a : Fin n => ¬ (a : ℕ) < k)
      (fun _ => (1 : ℝ)) x
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hm0 : ((univ.filter fun a : Fin n => ¬ (a : ℕ) < k).card : ℝ) = 0 →
      ∑ a ∈ univ.filter (fun a : Fin n => ¬ (a : ℕ) < k), x a = 0 := by
    intro h
    have : (univ.filter fun a : Fin n => ¬ (a : ℕ) < k) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact_mod_cast h
    rw [this, Finset.sum_empty]
  have key := sq_add_le_of_sq_le (α := ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), x a)
    hkR (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg (x a)) hcs hm0
  rw [← hsum, ← hsq, ← hcard]
  nlinarith [key]

theorem labelEnergy_le (hk : 1 ≤ k) (hkn : k ≤ n) (F : Equiv.Perm (Fin n) → ℝ) :
    (n : ℝ) / k * ∑ a : Fin k, ∑ b : Fin k, ∑ σ, F σ * (F σ -
        F (σ * Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b))) ≤
      146 * rightEnergy (completeRates n) F := by
  have hv := isEdgeRates_restrictedRates (n := n) (k := k)
  have hpsd := posSemidef_laplacian_sub hv isEdgeRates_completeRates
    (restrictedRates_quadratic_le hk hkn)
  have h1 := pairEnergy_le (rightMultiplication n) hv isEdgeRates_completeRates hpsd F
  rw [pairEnergy_rightMultiplication hv.1, pairEnergy_rightMultiplication
    isEdgeRates_completeRates.1] at h1
  have h2 : rightEnergy (restrictedRates n k) F = (n : ℝ) / k * ∑ a : Fin k, ∑ b : Fin k,
      ∑ σ, F σ * (F σ - F (σ * Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b))) := by
    unfold rightEnergy
    have e : ∀ a : Fin n, ∑ b : Fin n, restrictedRates n k a b *
        ∑ σ, F σ * (F σ - F (σ * Equiv.swap a b)) =
        if (a : ℕ) < k then ∑ b : Fin n, (if (b : ℕ) < k then (n : ℝ) / k *
          ∑ σ, F σ * (F σ - F (σ * Equiv.swap a b)) else 0) else 0 := by
      intro a
      split_ifs with ha
      · refine Finset.sum_congr rfl fun b _ => ?_
        unfold restrictedRates
        by_cases hab : a = b
        · subst hab
          simp only [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, sub_self, mul_zero,
            Finset.sum_const_zero]
          simp
        · by_cases hb : (b : ℕ) < k <;> simp [hab, ha, hb]
      · refine Finset.sum_eq_zero fun b _ => ?_
        unfold restrictedRates
        simp [ha]
    simp only [e]
    rw [sum_ite_val_lt hkn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_ite_val_lt hkn, Finset.mul_sum]
  rw [h2] at h1
  linarith

def restriction (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) : Fin k ↪ Fin n :=
  (Fin.castLEEmb hkn).trans σ.toEmbedding

theorem restriction_mul (hkn : k ≤ n) (π σ : Equiv.Perm (Fin n)) :
    restriction hkn (π * σ) = (restriction hkn σ).trans π.toEmbedding := by
  ext i
  rfl

theorem restriction_mul_swap (hkn : k ≤ n) (σ : Equiv.Perm (Fin n)) (a b : Fin k) :
    restriction hkn (σ * Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b)) =
      (Equiv.swap a b).toEmbedding.trans (restriction hkn σ) := by
  refine Function.Embedding.ext fun i => ?_
  show σ (Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b) (Fin.castLE hkn i)) =
    σ (Fin.castLE hkn (Equiv.swap a b i))
  rw [(Fin.castLE_injective hkn).swap_apply]

open Classical in
theorem exists_restriction_eq (hkn : k ≤ n) (x : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), restriction hkn σ = x := by
  let e : Set.range (Fin.castLEEmb hkn) ≃ Set.range x :=
    (Equiv.ofInjective _ (Fin.castLEEmb hkn).injective).symm.trans
      (Equiv.ofInjective _ x.injective)
  refine ⟨e.extendSubtype, Function.Embedding.ext fun i => ?_⟩
  show e.extendSubtype (Fin.castLEEmb hkn i) = x i
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  show ((Equiv.ofInjective _ x.injective) ((Equiv.ofInjective _ (Fin.castLEEmb hkn).injective).symm
    ⟨Fin.castLEEmb hkn i, ⟨i, rfl⟩⟩) : Fin n) = x i
  rw [Equiv.ofInjective_symm_apply]
  rfl

theorem card_restriction_fibre (hkn : k ≤ n) (x : Fin k ↪ Fin n) :
    (univ.filter fun σ => restriction hkn σ = x).card =
      (univ.filter fun σ => restriction hkn σ = restriction hkn 1).card := by
  obtain ⟨σx, hσx⟩ := exists_restriction_eq hkn x
  have h : (univ.filter fun σ => restriction hkn σ = x) =
      (univ.filter fun σ => restriction hkn σ = restriction hkn 1).map
        (Equiv.mulLeft σx).toEmbedding := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_mulLeft]
    constructor
    · intro hσ
      refine ⟨σx⁻¹ * σ, ?_, by group⟩
      rw [restriction_mul, hσ, ← hσx, ← restriction_mul, inv_mul_cancel]
    · rintro ⟨τ, hτ, rfl⟩
      rw [restriction_mul, hτ, ← restriction_mul, mul_one, hσx]
  rw [h, Finset.card_map]

theorem sum_restriction (hkn : k ≤ n) (G : (Fin k ↪ Fin n) → ℝ) :
    ∑ σ, G (restriction hkn σ) =
      (univ.filter fun σ => restriction hkn σ = restriction hkn 1).card * ∑ x, G x := by
  rw [← Finset.sum_fiberwise univ (restriction hkn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const,
    card_restriction_fibre, nsmul_eq_mul]

theorem card_restriction_fibre_pos (hkn : k ≤ n) :
    0 < (univ.filter fun σ => restriction hkn σ = restriction hkn 1).card :=
  Finset.card_pos.2 ⟨1, by simp⟩

theorem sum_mul_generator_interchangeRates_eq (w : Matrix (Fin n) (Fin n) ℝ) (hw : w.IsSymm)
    (f : (Fin k ↪ Fin n) → ℝ) :
    ∑ x, f x * (generator (interchangeRates k w) *ᵥ f) x =
      (∑ i, ∑ j, w i j * ∑ x, f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding))) / 2 := by
  have h1 : ∑ x, f x * (generator (interchangeRates k w) *ᵥ f) x =
      ∑ x, ∑ i, ∑ j, f x * (if i < j then
        w i j * (f x - f (x.trans (Equiv.swap i j).toEmbedding)) else 0) := by
    simp only [generator_interchangeRates_mulVec, Finset.mul_sum]
  have h2 : ∑ x, ∑ i, ∑ j, f x * (if i < j then
      w i j * (f x - f (x.trans (Equiv.swap i j).toEmbedding)) else 0) =
      ∑ i, ∑ j, ∑ x, f x * (if i < j then
        w i j * (f x - f (x.trans (Equiv.swap i j).toEmbedding)) else 0) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have h3 : ∀ i j, ∑ x, f x * (if i < j then
      w i j * (f x - f (x.trans (Equiv.swap i j).toEmbedding)) else 0) =
      if i < j then w i j * ∑ x, f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding))
        else 0 := by
    intro i j
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    · simp
  rw [h1, h2]
  simp only [h3]
  refine sum_lt_eq_half (fun i j => w i j * ∑ x, f x * (f x -
    f (x.trans (Equiv.swap i j).toEmbedding))) (fun i j => ?_) fun i => ?_
  · simp only [hw.apply i j, Equiv.swap_comm]
  · have : ∀ x : Fin k ↪ Fin n, x.trans (Equiv.swap i i).toEmbedding = x := fun x => by
      ext a
      simp
    simp

theorem sum_mul_generator_labelRates_eq (f : (Fin k ↪ Fin n) → ℝ) :
    ∑ x, f x * (generator (labelRates n k) *ᵥ f) x =
      (∑ a, ∑ b, ∑ x, f x * (f x - f ((Equiv.swap a b).toEmbedding.trans x))) / 2 := by
  have h1 : ∑ x, f x * (generator (labelRates n k) *ᵥ f) x =
      ∑ x, ∑ a, ∑ b, f x * (if a < b then
        f x - f ((Equiv.swap a b).toEmbedding.trans x) else 0) := by
    simp only [generator_labelRates_mulVec, Finset.mul_sum]
  have h2 : ∑ x, ∑ a, ∑ b, f x * (if a < b then
      f x - f ((Equiv.swap a b).toEmbedding.trans x) else 0) =
      ∑ a, ∑ b, ∑ x, f x * (if a < b then
        f x - f ((Equiv.swap a b).toEmbedding.trans x) else 0) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have h3 : ∀ a b : Fin k, ∑ x, f x * (if a < b then
      f x - f ((Equiv.swap a b).toEmbedding.trans x) else 0) =
      if a < b then ∑ x, f x * (f x - f ((Equiv.swap a b).toEmbedding.trans x)) else 0 := by
    intro a b
    split_ifs
    · rfl
    · simp
  rw [h1, h2]
  simp only [h3]
  refine sum_lt_eq_half (fun a b => ∑ x, f x * (f x -
    f ((Equiv.swap a b).toEmbedding.trans x))) (fun a b => ?_) fun a => ?_
  · simp only [Equiv.swap_comm]
  · have : ∀ x : Fin k ↪ Fin n, (Equiv.swap a a).toEmbedding.trans x = x := fun x => by
      ext i
      simp
    simp

theorem labelRates_le_interchangeRates {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) (hk : 1 ≤ k) (hkn : k ≤ n)
    (f : (Fin k ↪ Fin n) → ℝ) :
    spectralGap w / (146 ^ 2 * k) * ∑ x, f x * (generator (labelRates n k) *ᵥ f) x ≤
      ∑ x, f x * (generator (interchangeRates k w) *ᵥ f) x := by
  obtain ⟨c, hcd⟩ : ∃ c : ℝ,
      c = ((univ.filter fun σ => restriction hkn σ = restriction hkn 1).card : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcd]
    exact_mod_cast card_restriction_fibre_pos hkn
  have hγ := (spectralGap_pos hw hn hc).le
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hL : leftEnergy w (fun σ => f (restriction hkn σ)) =
      2 * c * ∑ x, f x * (generator (interchangeRates k w) *ᵥ f) x := by
    rw [sum_mul_generator_interchangeRates_eq w hw.1]
    unfold leftEnergy
    have e : ∀ i j, ∑ σ, f (restriction hkn σ) * (f (restriction hkn σ) -
        f (restriction hkn (Equiv.swap i j * σ))) =
        c * ∑ x, f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding)) := by
      intro i j
      simp only [restriction_mul]
      rw [hcd]
      exact sum_restriction hkn fun x => f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding))
    simp only [e]
    have e2 : ∀ i j, w i j * (c * ∑ x, f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding))) =
        c * (w i j * ∑ x, f x * (f x - f (x.trans (Equiv.swap i j).toEmbedding))) :=
      fun i j => by ring
    simp only [e2, ← Finset.mul_sum]
    ring
  have hR : ∑ a : Fin k, ∑ b : Fin k, ∑ σ, f (restriction hkn σ) * (f (restriction hkn σ) -
      f (restriction hkn (σ * Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b)))) =
      2 * c * ∑ x, f x * (generator (labelRates n k) *ᵥ f) x := by
    rw [sum_mul_generator_labelRates_eq]
    have e : ∀ a b : Fin k, ∑ σ, f (restriction hkn σ) * (f (restriction hkn σ) -
        f (restriction hkn (σ * Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b)))) =
        c * ∑ x, f x * (f x - f ((Equiv.swap a b).toEmbedding.trans x)) := by
      intro a b
      simp only [restriction_mul_swap]
      rw [hcd]
      exact sum_restriction hkn fun x => f x * (f x - f ((Equiv.swap a b).toEmbedding.trans x))
    simp only [e, ← Finset.mul_sum]
    ring
  have h1 := spectralGap_mul_rightEnergy_le hn hw hc fun σ => f (restriction hkn σ)
  have h2 := labelEnergy_le hk hkn fun σ => f (restriction hkn σ)
  rw [hR] at h2
  rw [hL] at h1
  have h3 : spectralGap w / n * ((n : ℝ) / k * (2 * c * ∑ x, f x *
      (generator (labelRates n k) *ᵥ f) x)) ≤ spectralGap w / n * (146 *
        rightEnergy (completeRates n) fun σ => f (restriction hkn σ)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : spectralGap w / n * ((n : ℝ) / k * (2 * c * ∑ x, f x *
      (generator (labelRates n k) *ᵥ f) x)) = 2 * c * (146 ^ 2 * (spectralGap w / (146 ^ 2 * k) *
        ∑ x, f x * (generator (labelRates n k) *ᵥ f) x)) := by
    field_simp
  rw [h4] at h3
  have h5 : 2 * c * (146 ^ 2 * (spectralGap w / (146 ^ 2 * k) *
      ∑ x, f x * (generator (labelRates n k) *ᵥ f) x)) ≤
      2 * c * (146 ^ 2 * ∑ x, f x * (generator (interchangeRates k w) *ᵥ f) x) := by
    nlinarith [h1, h3]
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  nlinarith [h6]

end

end B0155
