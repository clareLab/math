module

public import B0184.Rigidity.Product

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {Ω Ω' K α β γ : Type} [Fintype Ω] [Fintype Ω']

def glue (μ : Ω → ℝ) (f : Ω → K) (ν : Ω' → ℝ) (g : Ω' → K) (ω : Ω × Ω') : ℝ :=
  if f ω.1 = g ω.2 then μ ω.1 * ν ω.2 / law ν g (g ω.2) else 0

theorem law_congr_support {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {F G : Ω → α}
    (h : ∀ ω, 0 < μ ω → F ω = G ω) (a : α) : law μ F a = law μ G a := by
  rw [law_eq_sum_pos hμ, law_eq_sum_pos hμ]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω h2) ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω h2).symm ▸ h1, h2⟩

theorem law_law [Fintype α] (μ : Ω → ℝ) (F : Ω → α) (φ : α → β) :
    law (law μ F) φ = law μ (fun ω => φ (F ω)) := by
  funext b
  rw [law_comp_fintype μ F φ b, law_def]

theorem entropy_law [Fintype α] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (F : Ω → α) (φ : α → β) :
    entropy (law μ F) φ = entropy μ (fun ω => φ (F ω)) :=
  entropy_eq_of_law_eq (law_nonneg hμ F) hμ _ _ fun b => by rw [law_law]

section Glue

variable {μ : Ω → ℝ} {ν : Ω' → ℝ} {f : Ω → K} {g : Ω' → K}

omit [Fintype Ω] in
theorem glue_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω) (ω : Ω × Ω') :
    0 ≤ glue μ f ν g ω := by
  unfold glue
  split_ifs
  · exact div_nonneg (mul_nonneg (hμ _) (hν _)) (law_nonneg hν _ _)
  · exact le_rfl

omit [Fintype Ω] in
theorem glue_support {ω : Ω × Ω'} (h : 0 < glue μ f ν g ω) : f ω.1 = g ω.2 := by
  unfold glue at h
  split_ifs at h with h'
  · exact h'
  · exact absurd h (lt_irrefl 0)

theorem sum_glue_fst (hμ : ∀ ω, 0 ≤ μ ω)
    (hfg : ∀ k, law μ f k = law ν g k) (i : Ω) : ∑ j, glue μ f ν g (i, j) = μ i := by
  have h1 : ∀ j, glue μ f ν g (i, j) =
      if g j = f i then μ i * ν j / law ν g (f i) else 0 := by
    intro j
    unfold glue
    by_cases h : f i = g j
    · simp [h]
    · simp [h, Ne.symm h]
  have e : ∑ j, glue μ f ν g (i, j) = μ i * law ν g (f i) / law ν g (f i) := by
    simp_rw [h1]
    rw [← sum_filter, ← sum_div, ← mul_sum]
    rfl
  rw [e]
  rcases (hμ i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_div]
  · rw [← hfg, mul_div_assoc, div_self (law_pos hμ f h0).ne', mul_one]

theorem sum_glue_snd (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (j : Ω') : ∑ i, glue μ f ν g (i, j) = ν j := by
  have h1 : ∀ i, glue μ f ν g (i, j) =
      if f i = g j then ν j * μ i / law ν g (g j) else 0 := by
    intro i
    unfold glue
    by_cases h : f i = g j
    · simp only [h, ite_true]
      ring
    · simp [h]
  have e : ∑ i, glue μ f ν g (i, j) = ν j * law μ f (g j) / law ν g (g j) := by
    simp_rw [h1]
    rw [← sum_filter, ← sum_div, ← mul_sum]
    rfl
  rw [e]
  rcases (hν j).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_div]
  · rw [hfg, mul_div_assoc, div_self (law_pos hν g h0).ne', mul_one]

theorem law_glue_fst (hμ : ∀ ω, 0 ≤ μ ω) (_hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (F : Ω → α) (a : α) :
    law (glue μ f ν g) (fun ω => F ω.1) a = law μ F a := by
  rw [law_def, law_def, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : F i = a
  · simp only [h, ite_true]
    exact sum_glue_fst hμ hfg i
  · simp [h]

theorem law_glue_snd (_hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (G : Ω' → β) (b : β) :
    law (glue μ f ν g) (fun ω => G ω.2) b = law ν G b := by
  rw [law_def, law_def, sum_filter, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : G j = b
  · simp only [h, ite_true]
    exact sum_glue_snd hν hfg j
  · simp [h]

theorem isLaw_glue (hμ : IsLaw μ) (hν : IsLaw ν) (hfg : ∀ k, law μ f k = law ν g k) :
    IsLaw (glue μ f ν g) := by
  refine ⟨glue_nonneg hμ.1 hν.1, ?_⟩
  have h := law_glue_fst hμ.1 hν.1 hfg (fun _ => ()) ()
  simp only [law_def] at h
  simpa [hμ.2] using h

theorem law_glue_snd_pair (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (G : Ω' → β) (x : β × K) :
    law (glue μ f ν g) (fun ω => (G ω.2, f ω.1)) x = law ν (fun j => (G j, g j)) x := by
  rw [law_congr_support (glue_nonneg hμ hν) (G := fun ω => (G ω.2, g ω.2))
    (fun ω h => by rw [glue_support h])]
  exact law_glue_snd hμ hν hfg (fun j => (G j, g j)) x

theorem law_glue (F : Ω → α) (G : Ω' → β)
    (a : α) (b : β) (k : K) :
    law (glue μ f ν g) (fun ω => (F ω.1, G ω.2, f ω.1)) (a, b, k) =
      law μ (fun i => (F i, f i)) (a, k) * law ν (fun j => (G j, g j)) (b, k) / law ν g k := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, glue]
  rw [sum_mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp_all

theorem condMutualInfo_glue_markov (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (F : Ω → α) (G : Ω' → β) :
    condMutualInfo (glue μ f ν g) (fun ω => F ω.1) (fun ω => G ω.2) (fun ω => f ω.1) = 0 := by
  have hg := glue_nonneg (f := f) (g := g) hμ hν
  refine condMutualInfo_eq_zero_of_factor hg _ _ _
    (fun k a => law μ (fun i => (F i, f i)) (a, k) / law μ f k) ?_ ?_
  · intro a b k
    rw [law_glue, law_glue_snd_pair hμ hν hfg G (b, k), ← hfg k]
    ring
  · intro a k
    have e1 : law (glue μ f ν g) (fun ω => (F ω.1, f ω.1)) (a, k) =
        law μ (fun i => (F i, f i)) (a, k) :=
      law_glue_fst hμ hν hfg (fun i => (F i, f i)) (a, k)
    have e2 : law (glue μ f ν g) (fun ω => f ω.1) k = law μ f k := law_glue_fst hμ hν hfg f k
    rw [e1, e2]
    rcases (law_nonneg hμ f k).eq_or_lt with h0 | h0
    · have : law μ (fun i => (F i, f i)) (a, k) = 0 :=
        le_antisymm (h0 ▸ law_le_law hμ fun ω e => (Prod.mk.inj e).2) (law_nonneg hμ _ _)
      rw [this, ← h0]
      simp
    · field_simp

theorem entropy_glue_fst (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (F : Ω → α) :
    entropy (glue μ f ν g) (fun ω => F ω.1) = entropy μ F :=
  entropy_eq_of_law_eq (glue_nonneg hμ hν) hμ _ _ (law_glue_fst hμ hν hfg F)

theorem condMutualInfo_glue_fst (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (F : Ω → α) (G : Ω → β) (H : Ω → γ) :
    condMutualInfo (glue μ f ν g) (fun ω => F ω.1) (fun ω => G ω.1) (fun ω => H ω.1) =
      condMutualInfo μ F G H := by
  simp only [condMutualInfo]
  rw [entropy_glue_fst hμ hν hfg (fun i => (F i, H i)),
    entropy_glue_fst hμ hν hfg (fun i => (G i, H i)), entropy_glue_fst hμ hν hfg H,
    entropy_glue_fst hμ hν hfg (fun i => (F i, G i, H i))]

theorem mutualInfo_glue_fst (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hfg : ∀ k, law μ f k = law ν g k) (F : Ω → α) (G : Ω → β) :
    mutualInfo (glue μ f ν g) (fun ω => F ω.1) (fun ω => G ω.1) = mutualInfo μ F G := by
  simp only [mutualInfo]
  rw [entropy_glue_fst hμ hν hfg F, entropy_glue_fst hμ hν hfg G,
    entropy_glue_fst hμ hν hfg (fun i => (F i, G i))]

end Glue

end B0201
