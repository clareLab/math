module

public import B0184.Finite.Basic

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω Ω' α β γ δ : Type} [Fintype Ω] [Fintype Ω']

theorem mem_supportImage_iff {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → α} {x : α} :
    x ∈ supportImage μ f ↔ 0 < law μ f x := by
  refine ⟨law_pos_of_mem hμ, fun h => ?_⟩
  by_contra hx
  rw [law_eq_zero_of_notMem hμ hx] at h
  exact lt_irrefl _ h

theorem entropy_eq_sum_support {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) :
    entropy μ f = ∑ x ∈ supportImage μ f, negMulLog (law μ f x) := by
  rw [entropy]
  symm
  apply sum_subset
  · intro s hs
    obtain ⟨ω, -, rfl⟩ := mem_supportImage.1 hs
    exact mem_image_of_mem f (mem_univ ω)
  · intro s _ hs
    simp [law_eq_zero_of_notMem hμ hs]

theorem entropy_eq_of_law_eq {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (f : Ω → α) (g : Ω' → α) (h : ∀ x, law μ f x = law ν g x) :
    entropy μ f = entropy ν g := by
  rw [entropy_eq_sum_support hμ, entropy_eq_sum_support hν]
  have e : supportImage μ f = supportImage ν g := by
    ext x
    rw [mem_supportImage_iff hμ, mem_supportImage_iff hν, h]
  rw [e]
  exact sum_congr rfl fun x _ => by rw [h]

theorem law_comp (μ : Ω → ℝ) (f : Ω → α) (φ : α → β) (b : β) :
    law μ (fun ω => φ (f ω)) b = ∑ a ∈ (univ.image f).filter (fun a => φ a = b), law μ f a := by
  rw [law_def]
  simp_rw [law_def]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => φ (f ω) = b)
    (t := (univ.image f).filter (fun a => φ a = b)) (g := f)]
  · refine sum_congr rfl fun a ha => sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨h ▸ ha.2, h⟩
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact ⟨mem_image_of_mem f (mem_univ ω), hω⟩

theorem law_comp_fintype [Fintype α] (μ : Ω → ℝ) (f : Ω → α) (φ : α → β) (b : β) :
    law μ (fun ω => φ (f ω)) b = ∑ a ∈ univ.filter (fun a => φ a = b), law μ f a := by
  rw [law_comp]
  apply sum_subset
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ha.2
  · intro a ha ha'
    simp only [mem_filter, mem_univ, true_and, mem_image] at ha ha'
    rw [law_def]
    apply sum_eq_zero
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    exact absurd ⟨⟨ω, hω⟩, ha⟩ ha'

theorem law_sum (μ : Ω → ℝ) (f : Ω → α) [Fintype α] : ∑ a, law μ f a = ∑ ω, μ ω := by
  simp_rw [law_def]
  exact sum_fiberwise univ f μ

theorem isLaw_law {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α) [Fintype α] : IsLaw (law μ f) :=
  ⟨fun _ => law_nonneg hμ.1 _ _, by rw [law_sum, hμ.2]⟩

theorem law_eq_sum_pair [Fintype β] (μ : Ω → ℝ) (f : Ω → α) (g : Ω → β) (a : α) :
    law μ f a = ∑ b, law μ (fun ω => (f ω, g ω)) (a, b) := by
  rw [law_def, ← sum_fiberwise (univ.filter fun ω => f ω = a) g μ]
  refine sum_congr rfl fun b _ => ?_
  rw [law_def, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp [Prod.ext_iff]

theorem law_eq_sum_pair' [Fintype α] (μ : Ω → ℝ) (f : Ω → α) (g : Ω → β) (b : β) :
    law μ g b = ∑ a, law μ (fun ω => (f ω, g ω)) (a, b) := by
  rw [law_def, ← sum_fiberwise (univ.filter fun ω => g ω = b) f μ]
  refine sum_congr rfl fun a _ => ?_
  rw [law_def, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp [Prod.ext_iff, and_comm]

theorem law_fst_pair [Fintype α] [Fintype β] (μ : Ω → ℝ) (f : Ω → α) (g : Ω → β) (a : α) :
    law μ f a = ∑ b, law μ (fun ω => (f ω, g ω)) (a, b) := by
  have := law_comp_fintype (α := α × β) μ (fun ω => (f ω, g ω)) Prod.fst a
  rw [show (fun ω => (f ω, g ω).1) = f from rfl] at this
  rw [this, ← univ_product_univ, sum_filter, sum_product]
  simp only
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single a]
  · simp
  · intro a' _ h
    simp [h]
  · simp

theorem law_snd_pair [Fintype α] [Fintype β] (μ : Ω → ℝ) (f : Ω → α) (g : Ω → β) (b : β) :
    law μ g b = ∑ a, law μ (fun ω => (f ω, g ω)) (a, b) := by
  have := law_comp_fintype (α := α × β) μ (fun ω => (f ω, g ω)) Prod.snd b
  rw [show (fun ω => (f ω, g ω).2) = g from rfl] at this
  rw [this, ← univ_product_univ, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single b]
  · simp
  · intro b' _ h
    simp [h]
  · simp

def IndepPair (μ : Ω → ℝ) (f : Ω → α) (g : Ω → β) : Prop :=
  ∀ a b, law μ (fun ω => (f ω, g ω)) (a, b) = law μ f a * law μ g b

theorem entropy_pair_of_indep {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → α} {g : Ω → β}
    (h : IndepPair μ f g) :
    entropy μ (fun ω => (f ω, g ω)) = entropy μ f + entropy μ g := by
  rw [entropy_eq hμ, entropy_eq hμ, entropy_eq hμ, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hμ ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [h, Real.log_mul (law_pos hμ f h0).ne' (law_pos hμ g h0).ne']
    ring

theorem indepPair_comp [Fintype α] [Fintype β] {μ : Ω → ℝ} {f : Ω → α} {g : Ω → β}
    (h : IndepPair μ f g) (φ : α → γ) (ψ : β → δ) :
    IndepPair μ (fun ω => φ (f ω)) (fun ω => ψ (g ω)) := by
  intro c d
  have e := law_comp_fintype (α := α × β) μ (fun ω => (f ω, g ω))
    (fun p => (φ p.1, ψ p.2)) (c, d)
  simp only at e
  rw [e, law_comp_fintype μ f φ c, law_comp_fintype μ g ψ d, sum_mul_sum]
  simp only [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : φ a = c
  · simp only [Prod.mk.injEq, ha, true_and, ite_true]
    refine sum_congr rfl fun b _ => ?_
    rw [h a b]
  · simp [ha]

def prodWeight (μ : Ω → ℝ) (ν : Ω' → ℝ) (ω : Ω × Ω') : ℝ := μ ω.1 * ν ω.2

theorem isLaw_prodWeight {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) :
    IsLaw (prodWeight μ ν) := by
  refine ⟨fun ω => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  unfold prodWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, hν.2, mul_one, hμ.2]

theorem law_prodWeight_pair {μ : Ω → ℝ} {ν : Ω' → ℝ} (f : Ω → α) (g : Ω' → β) (a : α)
    (b : β) : law (prodWeight μ ν) (fun ω => (f ω.1, g ω.2)) (a, b) = law μ f a * law ν g b := by
  simp only [law_def, sum_filter, prodWeight, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

theorem law_prodWeight_fst {μ : Ω → ℝ} {ν : Ω' → ℝ} (hν : IsLaw ν) (f : Ω → α) (a : α) :
    law (prodWeight μ ν) (fun ω => f ω.1) a = law μ f a := by
  simp only [law_def, sum_filter, prodWeight, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = a <;> simp [hx, ← mul_sum, hν.2]

theorem law_prodWeight_snd {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (g : Ω' → β) (b : β) :
    law (prodWeight μ ν) (fun ω => g ω.2) b = law ν g b := by
  simp only [law_def, sum_filter, prodWeight, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : g y = b <;> simp [hy, ← sum_mul, hμ.2]

theorem entropy_prodWeight_fst {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Ω → α) : entropy (prodWeight μ ν) (fun ω => f ω.1) = entropy μ f :=
  entropy_eq_of_law_eq (isLaw_prodWeight hμ hν).1 hμ.1 _ _ (law_prodWeight_fst hν f)

theorem entropy_prodWeight_snd {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (g : Ω' → β) : entropy (prodWeight μ ν) (fun ω => g ω.2) = entropy ν g :=
  entropy_eq_of_law_eq (isLaw_prodWeight hμ hν).1 hν.1 _ _ (law_prodWeight_snd hμ g)

theorem entropy_prodWeight_pair {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Ω → α) (g : Ω' → β) :
    entropy (prodWeight μ ν) (fun ω => (f ω.1, g ω.2)) = entropy μ f + entropy ν g := by
  rw [entropy_pair_of_indep (isLaw_prodWeight hμ hν).1 (f := fun ω => f ω.1)
    (g := fun ω => g ω.2), entropy_prodWeight_fst hμ hν, entropy_prodWeight_snd hμ hν]
  intro a b
  rw [law_prodWeight_pair, law_prodWeight_fst hν, law_prodWeight_snd hμ]

theorem entropy_prodWeight_split {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (F : Ω × Ω' → γ) (f : Ω → α) (g : Ω' → β)
    (h : ∀ ω ω', F ω = F ω' ↔ f ω.1 = f ω'.1 ∧ g ω.2 = g ω'.2) :
    entropy (prodWeight μ ν) F = entropy μ f + entropy ν g := by
  rw [← entropy_prodWeight_pair hμ hν]
  exact entropy_congr (isLaw_prodWeight hμ hν).1 fun ω ω' _ _ => by
    rw [h, Prod.mk.injEq]

end B0184
