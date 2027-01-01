module

public import B0185.Arrays.Limit

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real

section Product

variable {L : Type} [Fintype L] {k : ℕ}

theorem sum_prod_label (α : L → ℝ) (H : Fin k → L → ℝ) :
    ∑ ρ : Fin k → L, ∏ i, (α (ρ i) * H i (ρ i)) = ∏ i, ∑ c, α c * H i c :=
  (Fintype.prod_sum fun i c => α c * H i c).symm

theorem sum_prod_single {α : L → ℝ} (hα : IsLaw α) (i₀ : Fin k) (h : L → ℝ) :
    ∑ ρ : Fin k → L, (∏ i, α (ρ i)) * h (ρ i₀) = ∑ c, α c * h c := by
  have e := sum_prod_label α (fun i c => if i = i₀ then h c else 1)
  have e1 : ∀ ρ : Fin k → L, ∏ i, (α (ρ i) * (if i = i₀ then h (ρ i) else 1)) =
      (∏ i, α (ρ i)) * h (ρ i₀) := by
    intro ρ
    rw [prod_mul_distrib, prod_ite_eq']
    simp
  simp only [e1] at e
  rw [e, Fintype.prod_eq_single i₀ fun i hi => by simp [hi, hα.2]]
  simp

theorem sum_prod_pair {α : L → ℝ} (hα : IsLaw α) {i₁ i₂ : Fin k} (h12 : i₁ ≠ i₂)
    (h₁ h₂ : L → ℝ) :
    ∑ ρ : Fin k → L, (∏ i, α (ρ i)) * (h₁ (ρ i₁) * h₂ (ρ i₂)) =
      (∑ c, α c * h₁ c) * ∑ c, α c * h₂ c := by
  have e := sum_prod_label α (fun i c => if i = i₁ then h₁ c else if i = i₂ then h₂ c else 1)
  have e1 : ∀ ρ : Fin k → L, ∏ i, (α (ρ i) *
      (if i = i₁ then h₁ (ρ i) else if i = i₂ then h₂ (ρ i) else 1)) =
      (∏ i, α (ρ i)) * (h₁ (ρ i₁) * h₂ (ρ i₂)) := by
    intro ρ
    rw [prod_mul_distrib, Fintype.prod_eq_mul (f := fun i => if i = i₁ then h₁ (ρ i) else
      if i = i₂ then h₂ (ρ i) else 1) i₁ i₂ h12 fun i hi => by simp [hi.1, hi.2]]
    simp [Ne.symm h12]
  simp only [e1] at e
  rw [e, Fintype.prod_eq_mul i₁ i₂ h12 fun i hi => by simp [hi.1, hi.2, hα.2]]
  simp [Ne.symm h12]

end Product

variable {L N A B : Type} [Fintype L] [Fintype N] [Fintype A] [Fintype B] {k : ℕ}

def labelWeight (α : L → ℝ) (β : N → ℝ) (K : L → N → A × B → ℝ) (k : ℕ) (g : Grid A B k) :
    ℝ :=
  ∑ ρ : Fin k → L, ∑ κ : Fin k → N,
    (∏ i, α (ρ i)) * (∏ j, β (κ j)) * ∏ i, ∏ j, K (ρ i) (κ j) (g i j)

theorem sum_grid_prod (h : Fin k → Fin k → A × B → ℝ) :
    ∑ g : Grid A B k, ∏ i, ∏ j, h i j (g i j) = ∏ i, ∏ j, ∑ z, h i j z := by
  rw [← Fintype.prod_sum (fun i (row : Fin k → A × B) => ∏ j, h i j (row j))]
  exact prod_congr rfl fun i _ => (Fintype.prod_sum fun j z => h i j z).symm

theorem labelWeight_prod (α : L → ℝ) (β : N → ℝ) (K : L → N → A × B → ℝ)
    (F : Fin k → Fin k → A × B → ℝ) :
    ∑ g, labelWeight α β K k g * ∏ i, ∏ j, F i j (g i j) =
      ∑ ρ : Fin k → L, ∑ κ : Fin k → N, (∏ i, α (ρ i)) * (∏ j, β (κ j)) *
        ∏ i, ∏ j, ∑ z, K (ρ i) (κ j) z * F i j z := by
  unfold labelWeight
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_grid_prod, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  simp only [← prod_mul_distrib]

variable {α : L → ℝ} {β : N → ℝ} {K : L → N → A × B → ℝ}

theorem labelWeight_nonneg (hα : IsLaw α) (hβ : IsLaw β) (hK : ∀ c d, IsLaw (K c d))
    (g : Grid A B k) : 0 ≤ labelWeight α β K k g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
    (prod_nonneg fun _ _ => hα.1 _) (prod_nonneg fun _ _ => hβ.1 _))
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hK _ _).1 _)

theorem isLaw_labelWeight (hα : IsLaw α) (hβ : IsLaw β) (hK : ∀ c d, IsLaw (K c d)) :
    IsLaw (labelWeight α β K k) := by
  refine ⟨labelWeight_nonneg hα hβ hK, ?_⟩
  have h := labelWeight_prod (k := k) α β K (fun _ _ _ => (1 : ℝ))
  simp only [mul_one, prod_const_one, fun c d => (hK c d).2] at h
  rw [h, ← sum_mul_sum, ← Fintype.prod_sum (fun _ c => α c),
    ← Fintype.prod_sum (fun _ d => β d)]
  simp [hα.2, hβ.2]

def rowTable (β : N → ℝ) (K : L → N → A × B → ℝ) (c : L) (z : A × B) : ℝ :=
  ∑ d, β d * K c d z

def colTable (α : L → ℝ) (K : L → N → A × B → ℝ) (d : N) (z : A × B) : ℝ :=
  ∑ c, α c * K c d z

theorem sum_mul_indic_eq {S : Type} [Fintype S] (f : S → ℝ) (a : S) :
    ∑ z, f z * indic (z = a) = f a := by
  rw [Fintype.sum_eq_single a fun z hz => by rw [indic_of_not hz, mul_zero], indic_of rfl,
    mul_one]

theorem sum_line_indic (v : Fin k → A × B) (Φ : (Fin k → A × B) → ℝ) :
    Φ v = ∑ u : Fin k → A × B, Φ u * ∏ t, indic (v t = u t) := by
  rw [Fintype.sum_eq_single v fun u hu => ?_]
  · rw [prod_eq_one fun t _ => indic_of rfl, mul_one]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hu
    rw [prod_eq_zero (mem_univ t) (indic_of_not (Ne.symm ht)), mul_zero]

def rowSelector (i₀ : Fin k) (u : Fin k → A × B) (i j : Fin k) (z : A × B) : ℝ :=
  if i = i₀ then indic (z = u j) else 1

def colSelector (j₀ : Fin k) (u : Fin k → A × B) (i j : Fin k) (z : A × B) : ℝ :=
  if j = j₀ then indic (z = u i) else 1

theorem row_law (hα : IsLaw α) (hK : ∀ c d, IsLaw (K c d)) (i₀ : Fin k)
    (Φ : (Fin k → A × B) → ℝ) :
    ∑ g, labelWeight α β K k g * Φ (g i₀) =
      ∑ c, α c * ∑ u : Fin k → A × B, (∏ t, rowTable β K c (u t)) * Φ u := by
  have h1 : ∀ g : Grid A B k, labelWeight α β K k g * Φ (g i₀) =
      ∑ u : Fin k → A × B, Φ u * (labelWeight α β K k g *
        ∏ i, ∏ j, rowSelector i₀ u i j (g i j)) := by
    intro g
    rw [sum_line_indic (g i₀) Φ, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have e : ∏ i, ∏ j, rowSelector i₀ u i j (g i j) = ∏ t, indic (g i₀ t = u t) := by
      rw [Fintype.prod_eq_single i₀ fun i hi => by simp [rowSelector, hi]]
      simp [rowSelector]
    rw [e]
    ring
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ u : Fin k → A × B, ∑ g, Φ u * (labelWeight α β K k g *
      ∏ i, ∏ j, rowSelector i₀ u i j (g i j)) =
      Φ u * ∑ c, α c * ∏ t, rowTable β K c (u t) := by
    intro u
    rw [← mul_sum, labelWeight_prod]
    congr 1
    have e1 : ∀ (ρ : Fin k → L) (κ : Fin k → N), ∏ i, ∏ j, ∑ z, K (ρ i) (κ j) z *
        rowSelector i₀ u i j z = ∏ j, K (ρ i₀) (κ j) (u j) := by
      intro ρ κ
      rw [Fintype.prod_eq_single i₀ fun i hi => prod_eq_one fun j _ => by
        simp only [rowSelector, hi, ↓reduceIte, mul_one]
        exact (hK _ _).2]
      refine prod_congr rfl fun j _ => ?_
      simp only [rowSelector, ↓reduceIte]
      exact sum_mul_indic_eq _ _
    simp only [e1]
    have e2 : ∀ ρ : Fin k → L, ∑ κ : Fin k → N, (∏ i, α (ρ i)) * (∏ j, β (κ j)) *
        ∏ j, K (ρ i₀) (κ j) (u j) = (∏ i, α (ρ i)) * ∏ j, rowTable β K (ρ i₀) (u j) := by
      intro ρ
      have e3 : ∀ κ : Fin k → N, (∏ i, α (ρ i)) * (∏ j, β (κ j)) * ∏ j, K (ρ i₀) (κ j) (u j) =
          (∏ i, α (ρ i)) * ∏ j, (β (κ j) * K (ρ i₀) (κ j) (u j)) := by
        intro κ
        rw [prod_mul_distrib]
        ring
      simp only [e3, ← mul_sum]
      congr 1
      exact sum_prod_label β (fun j d => K (ρ i₀) d (u j))
    simp only [e2]
    exact sum_prod_single hα i₀ (fun c => ∏ j, rowTable β K c (u j))
  simp only [h2]
  simp only [mul_sum]
  exact sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun u _ => by ring)

theorem col_law (hβ : IsLaw β) (hK : ∀ c d, IsLaw (K c d)) (j₀ : Fin k)
    (Φ : (Fin k → A × B) → ℝ) :
    ∑ g, labelWeight α β K k g * Φ (fun i => g i j₀) =
      ∑ d, β d * ∑ u : Fin k → A × B, (∏ t, colTable α K d (u t)) * Φ u := by
  have h1 : ∀ g : Grid A B k, labelWeight α β K k g * Φ (fun i => g i j₀) =
      ∑ u : Fin k → A × B, Φ u * (labelWeight α β K k g *
        ∏ i, ∏ j, colSelector j₀ u i j (g i j)) := by
    intro g
    rw [sum_line_indic (fun i => g i j₀) Φ, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have e : ∏ i, ∏ j, colSelector j₀ u i j (g i j) = ∏ t, indic (g t j₀ = u t) := by
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_eq_single j₀ fun j hj => by simp [colSelector, hj]]
      simp [colSelector]
    rw [e]
    ring
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ u : Fin k → A × B, ∑ g, Φ u * (labelWeight α β K k g *
      ∏ i, ∏ j, colSelector j₀ u i j (g i j)) =
      Φ u * ∑ d, β d * ∏ t, colTable α K d (u t) := by
    intro u
    rw [← mul_sum, labelWeight_prod]
    congr 1
    have e1 : ∀ (ρ : Fin k → L) (κ : Fin k → N), ∏ i, ∏ j, ∑ z, K (ρ i) (κ j) z *
        colSelector j₀ u i j z = ∏ i, K (ρ i) (κ j₀) (u i) := by
      intro ρ κ
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.prod_eq_single j₀ fun j hj => by
        simp only [colSelector, hj, ↓reduceIte, mul_one]
        exact (hK _ _).2]
      simp only [colSelector, ↓reduceIte]
      exact sum_mul_indic_eq _ _
    simp only [e1]
    rw [sum_comm]
    have e2 : ∀ κ : Fin k → N, ∑ ρ : Fin k → L, (∏ i, α (ρ i)) * (∏ j, β (κ j)) *
        ∏ i, K (ρ i) (κ j₀) (u i) = (∏ j, β (κ j)) * ∏ i, colTable α K (κ j₀) (u i) := by
      intro κ
      have e3 : ∀ ρ : Fin k → L, (∏ i, α (ρ i)) * (∏ j, β (κ j)) * ∏ i, K (ρ i) (κ j₀) (u i) =
          (∏ j, β (κ j)) * ∏ i, (α (ρ i) * K (ρ i) (κ j₀) (u i)) := by
        intro ρ
        rw [prod_mul_distrib]
        ring
      simp only [e3, ← mul_sum]
      congr 1
      exact sum_prod_label α (fun i c => K c (κ j₀) (u i))
    simp only [e2]
    exact sum_prod_single hβ j₀ (fun d => ∏ i, colTable α K d (u i))
  simp only [h2]
  simp only [mul_sum]
  exact sum_comm.trans (sum_congr rfl fun d _ => sum_congr rfl fun u _ => by ring)

theorem iid_prod (q : A × B → ℝ) (f : Fin k → A × B → ℝ) :
    ∑ u : Fin k → A × B, (∏ t, q (u t)) * ∏ t, f t (u t) = ∏ t, ∑ z, q z * f t z := by
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum fun t z => q z * f t z).symm

def pairSelector (i j i' j' : Fin k) (z z' : A × B) (a b : Fin k) (x : A × B) : ℝ :=
  (if a = i ∧ b = j then indic (x = z) else 1) * (if a = i' ∧ b = j' then indic (x = z') else 1)

omit [Fintype A] [Fintype B] in
theorem pairSelector_first {i j i' j' : Fin k} (hi : i ≠ i') (z z' x : A × B) :
    pairSelector i j i' j' z z' i j x = indic (x = z) := by
  simp [pairSelector, hi]

omit [Fintype A] [Fintype B] in
theorem pairSelector_second {i j i' j' : Fin k} (hi : i ≠ i') (z z' x : A × B) :
    pairSelector i j i' j' z z' i' j' x = indic (x = z') := by
  simp [pairSelector, Ne.symm hi]

omit [Fintype A] [Fintype B] in
theorem pairSelector_other {i j i' j' a b : Fin k} (h1 : (a, b) ≠ (i, j)) (h2 : (a, b) ≠ (i', j'))
    (z z' x : A × B) : pairSelector i j i' j' z z' a b x = 1 := by
  have n1 : ¬ (a = i ∧ b = j) := fun e => h1 (by rw [e.1, e.2])
  have n2 : ¬ (a = i' ∧ b = j') := fun e => h2 (by rw [e.1, e.2])
  simp [pairSelector, n1, n2]

omit [Fintype A] [Fintype B] in
theorem prod_two_cells {i j i' j' : Fin k} (hi : i ≠ i') (h : Fin k → Fin k → ℝ)
    (hz : ∀ a b, (a, b) ≠ (i, j) → (a, b) ≠ (i', j') → h a b = 1) :
    ∏ a, ∏ b, h a b = h i j * h i' j' := by
  rw [← Fintype.prod_prod_type' h, Fintype.prod_eq_mul (i, j) (i', j')
    (fun e => hi (Prod.mk.inj e).1) fun p hp => hz p.1 p.2 hp.1 hp.2]

theorem pair_law (hα : IsLaw α) (hβ : IsLaw β) (hK : ∀ c d, IsLaw (K c d)) {i j i' j' : Fin k}
    (hi : i ≠ i') (hj : j ≠ j') (z z' : A × B) :
    ∑ g, labelWeight α β K k g * (indic (g i j = z) * indic (g i' j' = z')) =
      (∑ c, α c * rowTable β K c z) * ∑ c, α c * rowTable β K c z' := by
  have e0 : ∀ g : Grid A B k, indic (g i j = z) * indic (g i' j' = z') =
      ∏ a, ∏ b, pairSelector i j i' j' z z' a b (g a b) := by
    intro g
    rw [prod_two_cells hi (fun a b => pairSelector i j i' j' z z' a b (g a b))
      fun a b h1 h2 => pairSelector_other (j := j) (j' := j') h1 h2 z z' _,
      pairSelector_first hi,
      pairSelector_second hi]
  simp only [e0, labelWeight_prod]
  have e1 : ∀ (ρ : Fin k → L) (κ : Fin k → N), ∏ a, ∏ b, ∑ x, K (ρ a) (κ b) x *
      pairSelector i j i' j' z z' a b x = K (ρ i) (κ j) z * K (ρ i') (κ j') z' := by
    intro ρ κ
    have v1 : ∑ x, K (ρ i) (κ j) x * pairSelector i j i' j' z z' i j x = K (ρ i) (κ j) z :=
      calc ∑ x, K (ρ i) (κ j) x * pairSelector i j i' j' z z' i j x =
            ∑ x, K (ρ i) (κ j) x * indic (x = z) :=
              sum_congr rfl fun x _ => by rw [pairSelector_first hi]
        _ = K (ρ i) (κ j) z := sum_mul_indic_eq _ _
    have v2 : ∑ x, K (ρ i') (κ j') x * pairSelector i j i' j' z z' i' j' x =
        K (ρ i') (κ j') z' :=
      calc ∑ x, K (ρ i') (κ j') x * pairSelector i j i' j' z z' i' j' x =
            ∑ x, K (ρ i') (κ j') x * indic (x = z') :=
              sum_congr rfl fun x _ => by rw [pairSelector_second hi]
        _ = K (ρ i') (κ j') z' := sum_mul_indic_eq _ _
    rw [prod_two_cells hi (fun a b => ∑ x, K (ρ a) (κ b) x * pairSelector i j i' j' z z' a b x)
      fun a b h1 h2 => by
        simp only [pairSelector_other (j := j) (j' := j') h1 h2, mul_one]; exact (hK _ _).2]
    exact congrArg₂ (· * ·) v1 v2
  simp only [e1]
  have e2 : ∀ ρ : Fin k → L, ∑ κ : Fin k → N, (∏ a, α (ρ a)) * (∏ b, β (κ b)) *
      (K (ρ i) (κ j) z * K (ρ i') (κ j') z') =
      (∏ a, α (ρ a)) * (rowTable β K (ρ i) z * rowTable β K (ρ i') z') := by
    intro ρ
    simp only [mul_assoc, ← mul_sum]
    congr 1
    exact sum_prod_pair hβ hj (fun d => K (ρ i) d z) (fun d => K (ρ i') d z')
  simp only [e2]
  exact sum_prod_pair hα hi (fun c => rowTable β K c z) (fun c => rowTable β K c z')

end B0185
