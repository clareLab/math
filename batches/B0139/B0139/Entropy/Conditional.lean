module

public import B0139.Entropy.Product

@[expose] public section

namespace B0139

open Finset Real

section General

variable {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem entropyNats_pair_sub_eq {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → β) (g : Ω → γ) :
    entropyNats P (fun ω => (f ω, g ω)) - entropyNats P g =
      ∑ b, law P g b * ∑ a, negMulLog (law P (fun ω => (f ω, g ω)) (a, b) / law P g b) := by
  unfold entropyNats
  rw [Fintype.sum_prod_type, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (law_nonneg hP g b).eq_or_lt with h0 | h0
  · have hz : ∀ a, law P (fun ω => (f ω, g ω)) (a, b) = 0 := fun a => by
      have h1 : law P (fun ω => (f ω, g ω)) (a, b) ≤
          ∑ a', law P (fun ω => (f ω, g ω)) (a', b) :=
        single_le_sum (f := fun a' => law P (fun ω => (f ω, g ω)) (a', b))
          (fun a' _ => law_nonneg hP _ _) (mem_univ a)
      rw [sum_law_fst, ← h0] at h1
      exact le_antisymm h1 (law_nonneg hP _ _)
    simp [hz, ← h0]
  have hsplit : ∀ a, law P (fun ω => (f ω, g ω)) (a, b) =
      law P g b * (law P (fun ω => (f ω, g ω)) (a, b) / law P g b) := fun a => by
    rw [mul_div_cancel₀ _ h0.ne']
  have hs : ∑ a, law P (fun ω => (f ω, g ω)) (a, b) / law P g b = 1 := by
    rw [← sum_div, sum_law_fst, div_self h0.ne']
  calc ∑ a, negMulLog (law P (fun ω => (f ω, g ω)) (a, b)) - negMulLog (law P g b)
      = ∑ a, negMulLog (law P g b * (law P (fun ω => (f ω, g ω)) (a, b) / law P g b)) -
          negMulLog (law P g b) := by
        congr 1
        exact sum_congr rfl fun a _ => by rw [← hsplit]
    _ = law P g b * ∑ a, negMulLog (law P (fun ω => (f ω, g ω)) (a, b) / law P g b) := by
        simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, hs, one_mul, ← mul_sum]
        ring

end General

section Product

variable {J 𝒰 𝒟 T : Type*} [Fintype J] [DecidableEq J] [Fintype 𝒰] [DecidableEq 𝒰]
  [Fintype 𝒟] [DecidableEq 𝒟] [Fintype T] [DecidableEq T]

def marginalLaw (ρ : 𝒰 × 𝒟 → ℝ) (e : 𝒟) : ℝ := ∑ u, ρ (u, e)

noncomputable def conditionalLaw (ρ : 𝒰 × 𝒟 → ℝ) (e : 𝒟) (u : 𝒰) : ℝ :=
  ρ (u, e) / marginalLaw ρ e

omit [DecidableEq 𝒰] in
theorem law_snd_eq_marginalLaw (ρ : 𝒰 × 𝒟 → ℝ) (e : 𝒟) :
    law ρ Prod.snd e = marginalLaw ρ e := by
  unfold law marginalLaw
  rw [sum_filter, Fintype.sum_prod_type]
  simp

omit [DecidableEq 𝒰] [Fintype T] in
theorem law_pair_prodLaw (ρ : 𝒰 × 𝒟 → ℝ) (Φ : (J → 𝒰) → T) (t : T) (δ : J → 𝒟) :
    law (prodLaw fun _ : J => ρ) (fun ω => (Φ fun j => (ω j).1, fun j => (ω j).2)) (t, δ) =
      ∑ x ∈ univ.filter (fun x => Φ x = t), ∏ j, ρ (x j, δ j) := by
  unfold law prodLaw
  refine sum_nbij' (fun ω j => (ω j).1) (fun x j => (x j, δ j)) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω ⊢
    exact hω.1
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp [hx]
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, funext_iff] at hω
    funext j
    exact Prod.ext rfl (hω.2 j).symm
  · intro x _
    rfl
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, funext_iff] at hω
    refine prod_congr rfl fun j _ => ?_
    rw [← hω.2 j]

omit [DecidableEq 𝒰] in
theorem law_snd_prodLaw (ρ : 𝒰 × 𝒟 → ℝ) (δ : J → 𝒟) :
    law (prodLaw fun _ : J => ρ) (fun ω j => (ω j).2) δ = ∏ j, marginalLaw ρ (δ j) := by
  rw [law_prodLaw (fun _ : J => ρ) (fun _ => Prod.snd) δ]
  exact prod_congr rfl fun j _ => law_snd_eq_marginalLaw ρ (δ j)

omit [DecidableEq 𝒰] in
theorem entropyNats_pair_prodLaw {ρ : 𝒰 × 𝒟 → ℝ} (hρ : IsLaw ρ) (Φ : (J → 𝒰) → T) :
    entropyNats (prodLaw fun _ : J => ρ) (fun ω => (Φ fun j => (ω j).1, fun j => (ω j).2)) -
        entropyNats (prodLaw fun _ : J => ρ) (fun ω j => (ω j).2) =
      ∑ δ : J → 𝒟, (∏ j, marginalLaw ρ (δ j)) *
        entropyNats (prodLaw fun j => conditionalLaw ρ (δ j)) Φ := by
  have hP := (isLaw_prodLaw fun _ : J => hρ).1
  rw [entropyNats_pair_sub_eq hP]
  refine sum_congr rfl fun δ _ => ?_
  rw [law_snd_prodLaw]
  by_cases hm : ∀ j, 0 < marginalLaw ρ (δ j)
  · congr 1
    unfold entropyNats
    refine sum_congr rfl fun t _ => ?_
    congr 1
    rw [law_pair_prodLaw]
    unfold law prodLaw
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [div_eq_iff (prod_pos fun j _ => hm j).ne', ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold conditionalLaw
    rw [div_mul_cancel₀ _ (hm j).ne']
  · push Not at hm
    obtain ⟨j, hj⟩ := hm
    have hj0 : marginalLaw ρ (δ j) = 0 :=
      le_antisymm hj (sum_nonneg fun u _ => hρ.1 _)
    have hprod : ∏ j, marginalLaw ρ (δ j) = 0 := prod_eq_zero (mem_univ j) hj0
    rw [hprod, zero_mul, zero_mul]

end Product

end B0139
