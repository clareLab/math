module

public import B0167.Field.ColourRestriction
public import B0167.Field.Connectivity
public import B0167.Field.ThreePoint
public import B0167.Exclusion.LowerBound
public import B0167.Exclusion.StepBound

@[expose] public section

namespace B0167

open Finset Real B0118

noncomputable section

def FieldLogSobolevBound (L C : ℝ) : Prop :=
  ∀ (n s : ℕ) (k : Fin s → ℕ), 2 ≤ s → (∀ a, 1 ≤ k a) → ∑ a, k a = n →
    ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → IsConnectedWeight w →
    ∀ A : Fin n → Fin s → ℝ, (∀ x a, 1 ≤ A x a ∧ A x a ≤ L) →
    ∀ f : (Fin n → Fin s) → ℝ, ent (fieldLaw k A) (fun σ => f σ ^ 2) ≤
      C * truncatedProfile w (minCount k) * fieldDirichletForm k A w f

variable {n s : ℕ}

theorem ent_eq_zero_of_subsingleton {Ω : Type} [Fintype Ω] [Subsingleton Ω] {p : Ω → ℝ}
    (hp : ∑ ω, p ω = 1) (F : Ω → ℝ) : ent p F = 0 := by
  by_cases h : Nonempty Ω
  · obtain ⟨ω₀⟩ := h
    have h1 : p ω₀ = 1 := by
      rw [Fintype.sum_subsingleton _ ω₀] at hp
      exact hp
    unfold ent
    rw [Fintype.sum_subsingleton _ ω₀, Fintype.sum_subsingleton _ ω₀, h1]
    ring_nf
  · have : IsEmpty Ω := not_nonempty_iff.1 h
    unfold ent
    simp

theorem isWeight_reducedWeight {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) : IsWeight (reducedWeight w B hb) := by
  have hs : ∀ i j, reducedWeight w B hb i j = reducedWeight w B hb j i := fun i j =>
    (isWeight_kronReduction hw B).1.apply _ _
  exact ⟨Matrix.IsSymm.ext fun i j => hs j i, fun i => (isWeight_kronReduction hw B).2.1 _,
    fun i j => (isWeight_kronReduction hw B).2.2 _ _⟩

theorem sum_counts_eq {b : ℕ} {r : Fin s → ℕ} {ρ : Fin b → Fin s} (hρ : ρ ∈ colourings r) :
    ∑ a, r a = b := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin b))) (t := univ)
    (f := ρ) fun x _ => mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact (h.trans (Finset.sum_congr rfl fun a _ => (mem_filter.1 hρ).2 a)).symm

theorem sum_liftedCounts {r : Fin s → ℕ} {t : ℕ} (hP : (positiveColours r).card = t) :
    ∑ j, liftedCounts r (positiveColours r) hP j = ∑ a, r a := by
  unfold liftedCounts
  rw [sum_orderEmbOfFin_eq hP (fun a => r a)]
  unfold positiveColours
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · omega

theorem one_le_liftedCounts {r : Fin s → ℕ} {t : ℕ} (hP : (positiveColours r).card = t)
    (j : Fin t) : 1 ≤ liftedCounts r (positiveColours r) hP j :=
  (mem_filter.1 ((positiveColours r).orderEmbOfFin_mem hP j)).2

theorem ent_condLaw_le_of_good {L C : ℝ} (hbound : FieldLogSobolevBound L C) (hC : 0 ≤ C)
    {k : Fin s → ℕ} (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (hc : IsConnectedWeight w)
    {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ L) {B : Finset (Fin n)}
    {τ : Fin n → Fin s} (hne : (fibre k B τ).Nonempty)
    (hgood : minCount k ^ 2 ≤ n ∨ ∀ a, k a ≤ 2 * restrictedCounts k B τ a)
    (f : (Fin n → Fin s) → ℝ) :
    ent (condLaw (fieldLaw k A) (fibre k B τ)) (fun σ => f σ ^ 2) ≤
      C * (127800 * truncatedProfile w (minCount k)) *
        ∑ x, ∑ y, (if x < y then kronReduction w B x y *
          ((∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y))) / 2) else 0) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hn := two_le_of_sum hs hk1 hk
  obtain ⟨a₀, ha₀, hmin⟩ := exists_minCount hs k
  have hk₀n : 2 * minCount k ≤ n := by
    rw [← ha₀]
    exact two_mul_minCount_le hs hk hmin
  have hk₀1 : 1 ≤ minCount k := by
    rw [← ha₀]
    exact hk1 a₀
  have hR0 : 0 ≤ truncatedProfile w (minCount k) :=
    truncatedProfile_nonneg hw hc (by omega) hn
  set b := B.card with hbdef
  have hb : B.card = b := rfl
  rw [ent_condLaw_fieldLaw hb hA0 hne, sum_kronReduction_condLaw_eq hb hA0 hne hw f]
  set r := restrictedCounts k B τ with hr
  obtain ⟨σ₀, hσ₀⟩ := hne
  have hrsum : ∑ a, r a = b := sum_counts_eq (restrictOn_mem hb hσ₀)
  set P := positiveColours r with hPdef
  set t := P.card with htdef
  have hP : P.card = t := rfl
  rw [ent_fieldLaw_liftColours hP, fieldDirichletForm_liftColours hP]
  have hk''sum : ∑ j, liftedCounts r P hP j = b := by rw [sum_liftedCounts hP, hrsum]
  have hA''' : ∀ i j, 1 ≤ liftedField (restrictedField A B hb) P hP i j ∧
      liftedField (restrictedField A B hb) P hP i j ≤ L := fun i j => hA _ _
  have hA'''0 : ∀ i j, 0 < liftedField (restrictedField A B hb) P hP i j := fun i j =>
    lt_of_lt_of_le one_pos (hA''' i j).1
  have hv := isWeight_reducedWeight hw hb
  have hE0 := fieldDirichletForm_nonneg (k := liftedCounts r P hP) hv.2.2 hA'''0
    (fun ρ => f (extendOn B hb τ (liftColours P hP ρ)))
  by_cases ht : t ≤ 1
  · have : Subsingleton (Fin t) := Fin.subsingleton_iff_le_one.2 ht
    rw [ent_eq_zero_of_subsingleton (isLaw_fieldLaw hA'''0 hk''sum).2]
    exact mul_nonneg (mul_nonneg hC (mul_nonneg (by norm_num) hR0)) hE0
  have ht2 : 2 ≤ t := by omega
  have hb2 : 2 ≤ b := by
    have h1 : ∑ _j : Fin t, 1 ≤ ∑ j, liftedCounts r P hP j :=
      Finset.sum_le_sum fun j _ => one_le_liftedCounts hP j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hk''sum] at h1
    omega
  have hvc := isConnectedWeight_reducedWeight hw hc hb (by omega)
  have hIH := hbound b t (liftedCounts r P hP) ht2 (one_le_liftedCounts hP) hk''sum
    (reducedWeight w B hb) hv hvc _ hA''' (fun ρ => f (extendOn B hb τ (liftColours P hP ρ)))
  obtain ⟨j₀, hj₀, hjmin⟩ := exists_minCount ht2 (liftedCounts r P hP)
  obtain ⟨k', hk'def⟩ : ∃ k', k' = minCount (liftedCounts r P hP) := ⟨_, rfl⟩
  rw [← hk'def] at hIH
  have hk'1 : 1 ≤ k' := by
    rw [hk'def, ← hj₀]
    exact one_le_liftedCounts hP j₀
  have hk'b : k' ≤ b := by
    rw [hk'def, ← hj₀, ← hk''sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ j₀)
  have hbn : b ≤ n := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fin] at this
    exact this
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk₀R : (1 : ℝ) ≤ minCount k := by exact_mod_cast hk₀1
  have hk'R : (1 : ℝ) ≤ k' := by exact_mod_cast hk'1
  have hbR : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have h2k : (2 : ℝ) * minCount k ≤ n := by exact_mod_cast hk₀n
  have hMM : (b : ℝ) / k' ≤ ((n : ℝ) / minCount k) ^ 2 := by
    rw [div_le_iff₀ (by linarith), div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have ha : (b : ℝ) * (minCount k : ℝ) ^ 2 ≤ n * (minCount k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbR (sq_nonneg _)
    rcases hgood with hg | hg
    · have hg' : ((minCount k : ℕ) : ℝ) ^ 2 ≤ n := by exact_mod_cast hg
      have hb' : (n : ℝ) * (minCount k : ℝ) ^ 2 ≤ n * n := mul_le_mul_of_nonneg_left hg' hnR.le
      have hc' : (n : ℝ) ^ 2 * 1 ≤ n ^ 2 * k' := mul_le_mul_of_nonneg_left hk'R (sq_nonneg _)
      nlinarith
    · have hj : k (P.orderEmbOfFin hP j₀) ≤ 2 * r (P.orderEmbOfFin hP j₀) := hg _
      have hkj : minCount k ≤ k (P.orderEmbOfFin hP j₀) := minCount_le k _
      have h2 : (minCount k : ℝ) ≤ 2 * k' := by
        rw [hk'def, ← hj₀]
        unfold liftedCounts
        exact_mod_cast hkj.trans hj
      have hb' : (n : ℝ) * minCount k * minCount k ≤ n * minCount k * (2 * k') :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hc' : 2 * (minCount k : ℝ) * (n * k') ≤ n * (n * k') :=
        mul_le_mul_of_nonneg_right h2k (by positivity)
      nlinarith
  have hprof := truncatedProfile_reduced_le hw hc hk₀1 hk₀n hb hb2 hk'1 hk'b hMM
  refine hIH.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprof hC) hE0

end

end B0167
