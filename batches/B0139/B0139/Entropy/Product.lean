module

public import B0139.Sofic.Entropy

@[expose] public section

namespace B0139

open Finset Real

section Reindex

variable {Ω Ω' β : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq β]

theorem law_comp_equiv (e : Ω ≃ Ω') (P : Ω' → ℝ) (f : Ω' → β) (y : β) :
    law (fun ω => P (e ω)) (fun ω => f (e ω)) y = law P f y := by
  unfold law
  exact Finset.sum_equiv e (by simp) (by simp)

theorem entropyNats_comp_equiv [Fintype β] (e : Ω ≃ Ω') (P : Ω' → ℝ) (f : Ω' → β) :
    entropyNats (fun ω => P (e ω)) (fun ω => f (e ω)) = entropyNats P f := by
  unfold entropyNats
  exact sum_congr rfl fun y _ => by rw [law_comp_equiv]

end Reindex

section Pair

variable {Ω₁ Ω₂ β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

omit [Fintype β] [Fintype γ] in
theorem law_pair_prod (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) (f : Ω₁ → β) (g : Ω₂ → γ) (a : β) (b : γ) :
    law (fun ω : Ω₁ × Ω₂ => P₁ ω.1 * P₂ ω.2) (fun ω => (f ω.1, g ω.2)) (a, b) =
      law P₁ f a * law P₂ g b := by
  unfold law
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp [Prod.ext_iff]

theorem entropyNats_pair_prod {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ} (h₁ : IsLaw P₁) (h₂ : IsLaw P₂)
    (f : Ω₁ → β) (g : Ω₂ → γ) :
    entropyNats (fun ω : Ω₁ × Ω₂ => P₁ ω.1 * P₂ ω.2) (fun ω => (f ω.1, g ω.2)) =
      entropyNats P₁ f + entropyNats P₂ g := by
  rw [entropyNats_eq_sum, entropyNats_eq_sum P₁, entropyNats_eq_sum P₂]
  have hterm : ∀ ω : Ω₁ × Ω₂, P₁ ω.1 * P₂ ω.2 *
      -log (law (fun ω : Ω₁ × Ω₂ => P₁ ω.1 * P₂ ω.2) (fun ω => (f ω.1, g ω.2))
        (f ω.1, g ω.2)) =
      P₂ ω.2 * (P₁ ω.1 * -log (law P₁ f (f ω.1))) +
        P₁ ω.1 * (P₂ ω.2 * -log (law P₂ g (g ω.2))) := by
    intro ω
    rw [law_pair_prod]
    rcases (h₁.1 ω.1).eq_or_lt with ha | ha
    · rw [← ha]
      ring
    rcases (h₂.1 ω.2).eq_or_lt with hb | hb
    · rw [← hb]
      ring
    rw [log_mul (law_pos h₁.1 f ha).ne' (law_pos h₂.1 g hb).ne']
    ring
  rw [sum_congr rfl fun ω _ => hterm ω, sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  have e1 : ∑ x, ∑ y, P₂ y * (P₁ x * -log (law P₁ f (f x))) = ∑ x, P₁ x * -log (law P₁ f (f x)) :=
    sum_congr rfl fun x _ => by rw [← sum_mul, h₂.2, one_mul]
  have e2 : ∑ x, ∑ y, P₁ x * (P₂ y * -log (law P₂ g (g y))) =
      ∑ y, P₂ y * -log (law P₂ g (g y)) := by
    simp_rw [← mul_sum]
    rw [← sum_mul, h₁.2, one_mul]
  rw [e1, e2]

end Pair

section Product

variable {J B β : Type*} [Fintype J] [DecidableEq J] [Fintype B]

def prodLaw (ν : J → B → ℝ) (ω : J → B) : ℝ := ∏ j, ν j (ω j)

theorem sum_prod_apply (F : J → B → ℝ) : ∑ ω : J → B, ∏ j, F j (ω j) = ∏ j, ∑ b, F j b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem isLaw_prodLaw {ν : J → B → ℝ} (h : ∀ j, IsLaw (ν j)) : IsLaw (prodLaw ν) :=
  ⟨fun ω => prod_nonneg fun j _ => (h j).1 _, by
    unfold prodLaw
    rw [sum_prod_apply]
    exact prod_eq_one fun j _ => (h j).2⟩

theorem law_prodLaw [DecidableEq β] (ν : J → B → ℝ) (g : J → B → β) (z : J → β) :
    law (prodLaw ν) (fun ω j => g j (ω j)) z = ∏ j, law (ν j) (g j) (z j) := by
  unfold law prodLaw
  rw [Finset.prod_univ_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp [Fintype.mem_piFinset, funext_iff]

theorem sum_prodLaw_mul_apply {ν : J → B → ℝ} (hν : ∀ j, IsLaw (ν j)) (i : J) (F : B → ℝ) :
    ∑ ω, prodLaw ν ω * F (ω i) = ∑ b, ν i b * F b := by
  have h : ∀ ω : J → B, prodLaw ν ω * F (ω i) =
      ∏ j, (fun j b => ν j b * if j = i then F b else 1) j (ω j) := by
    intro ω
    show prodLaw ν ω * F (ω i) = ∏ j, ν j (ω j) * (if j = i then F (ω j) else 1)
    rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ i)]
    rfl
  rw [sum_congr rfl fun ω _ => h ω, sum_prod_apply (fun j b => ν j b * if j = i then F b else 1),
    ← mul_prod_erase univ _ (mem_univ i), prod_eq_one, mul_one]
  · simp
  · intro j hj
    simp [ne_of_mem_erase hj, (hν j).2]

omit [DecidableEq J] in
theorem prodLaw_pos_apply {ν : J → B → ℝ} (hν : ∀ j, IsLaw (ν j)) {ω : J → B}
    (hω : 0 < prodLaw ν ω) (j : J) : 0 < ν j (ω j) :=
  lt_of_le_of_ne ((hν j).1 _) (Ne.symm ((prod_ne_zero_iff.1 hω.ne') j (mem_univ j)))

theorem entropyNats_prodLaw [Fintype β] [DecidableEq β] {ν : J → B → ℝ} (hν : ∀ j, IsLaw (ν j))
    (g : J → B → β) :
    entropyNats (prodLaw ν) (fun ω j => g j (ω j)) = ∑ j, entropyNats (ν j) (g j) := by
  rw [entropyNats_eq_sum]
  have hterm : ∀ ω : J → B, prodLaw ν ω *
      -log (law (prodLaw ν) (fun ω j => g j (ω j)) (fun j => g j (ω j))) =
      ∑ j, prodLaw ν ω * -log (law (ν j) (g j) (g j (ω j))) := by
    intro ω
    rw [law_prodLaw]
    rcases ((isLaw_prodLaw hν).1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    rw [log_prod fun j _ => (law_pos (hν j).1 (g j) (prodLaw_pos_apply hν h0 j)).ne',
      ← sum_neg_distrib, mul_sum]
  rw [sum_congr rfl fun ω _ => hterm ω, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_prodLaw_mul_apply hν j fun b => -log (law (ν j) (g j) (g j b)), entropyNats_eq_sum]

theorem entropyNats_prodLaw_split [Fintype β] [DecidableEq β] {γ : Type*} [Fintype γ]
    [DecidableEq γ] {ν : J → B → ℝ} (hν : ∀ j, IsLaw (ν j)) (p : J → Prop) [DecidablePred p]
    (f : ({j // p j} → B) → β) (g : ({j // ¬ p j} → B) → γ) :
    entropyNats (prodLaw ν) (fun ω => (f fun j => ω j, g fun j => ω j)) =
      entropyNats (prodLaw fun j : {j // p j} => ν j) f +
        entropyNats (prodLaw fun j : {j // ¬ p j} => ν j) g := by
  set e := Equiv.piEquivPiSubtypeProd p (fun _ : J => B)
  have hP : ∀ ω, prodLaw ν ω = (fun z : ({j // p j} → B) × ({j // ¬ p j} → B) =>
      prodLaw (fun j : {j // p j} => ν j) z.1 * prodLaw (fun j : {j // ¬ p j} => ν j) z.2)
        (e ω) := by
    intro ω
    simp only [prodLaw, e, Equiv.piEquivPiSubtypeProd_apply]
    exact (Fintype.prod_subtype_mul_prod_subtype p fun j => ν j (ω j)).symm
  have hF : (fun ω : J → B => (f fun j => ω j, g fun j => ω j)) =
      fun ω => (fun z : ({j // p j} → B) × ({j // ¬ p j} → B) => (f z.1, g z.2)) (e ω) := rfl
  rw [hF, funext hP, entropyNats_comp_equiv e
    (fun z : ({j // p j} → B) × ({j // ¬ p j} → B) =>
      prodLaw (fun j : {j // p j} => ν j) z.1 * prodLaw (fun j : {j // ¬ p j} => ν j) z.2)
    (fun z => (f z.1, g z.2))]
  exact entropyNats_pair_prod (isLaw_prodLaw fun j : {j // p j} => hν j)
    (isLaw_prodLaw fun j : {j // ¬ p j} => hν j) f g

end Product

end B0139
