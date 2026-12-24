module

public import B0073.Matrix.Normalization
public import B0073.Field.Embedding

@[expose] public section

universe u

namespace B0073

open Finset Matrix

namespace Network

variable (N : Network) {J : Type*} [Fintype J] [DecidableEq J] (owner : J → N.S)

theorem rank_flowFamily_inl {T : ℕ} (edge : Fin T → N.E) (σ : Fin T → ℂ)
    (Y X : Matrix (Fin T) J ℂ) (e : N.E) :
    (N.flowFamily owner edge σ Y X (.inl e)).rank ≤ (univ.filter fun i => edge i = e).card := by
  classical
  simp only [flowFamily]
  rw [← Matrix.neg_mul, ← Matrix.neg_mul]
  refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
  rw [rank_diagonal, Fintype.card_subtype]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra h
  simp [h] at hi

theorem rank_flowFamily_inr {T : ℕ} (edge : Fin T → N.E) (σ : Fin T → ℂ)
    (Y X : Matrix (Fin T) J ℂ) (s : N.S) :
    (N.flowFamily owner edge σ Y X (.inr s)).rank = (univ.filter fun j => owner j = s).card := by
  classical
  simp only [flowFamily]
  rw [rank_diagonal, Fintype.card_subtype]
  congr 1
  ext j
  simp

end Network

theorem weighted_girth_bound : Statements.WeightedGirthBound.{u} := by
  intro N F _ _ J _ _ owner C hC l γ hl hγ hcyc
  obtain ⟨Y, hY⟩ := hC.exists_circulation
  obtain ⟨Y', X', hc⟩ := N.exists_complex_circulation owner _ _ Y _ hY
  set M := N.flowFamily owner (fun i => C[i].edge)
    (Network.orientationSign ℂ fun i => C[i].forward) Y' X'
  have hA₀ : ∑ a ∈ univ.map Function.Embedding.inr, ((l a : ℂ) • M a) =
      diagonal fun j => ((l (.inr (owner j)) : ℝ) : ℂ) := by
    rw [Finset.sum_map]
    ext i k
    rw [Matrix.sum_apply]
    by_cases hik : i = k
    · subst hik
      simp [M, Network.flowFamily, diagonal_apply_eq]
    · simp [M, Network.flowFamily, diagonal_apply_ne _ hik]
  have h := card_le_sum_rank hl hγ hcyc hc _ _ (fun j => hl _) hA₀
  refine h.trans ?_
  rw [Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun s _ => ?_)
  · rw [div_mul_eq_mul_div, mul_comm (l _), mul_comm (l _)]
    refine div_le_div_of_nonneg_right ?_ (hγ _).le
    refine mul_le_mul_of_nonneg_right ?_ (hl _).le
    rw [Network.load_eq_card]
    exact_mod_cast N.rank_flowFamily_inl owner _ _ _ _ e
  · rw [div_mul_eq_mul_div, mul_comm (l _), mul_comm (l _), N.rank_flowFamily_inr]

theorem girth_bound : Statements.GirthBound.{u} := by
  intro N F _ _ J _ _ owner C hC g hg
  rcases Nat.lt_or_ge g 2 with hg2 | hg2
  · have : g - 1 = 0 := by omega
    rw [this, zero_mul]
    exact Nat.zero_le _
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have h := weighted_girth_bound N F J owner C hC (fun _ => 1) (fun _ => (g : ℝ))
    (fun _ => one_pos) (fun _ => hgpos) (fun n c v hcv _ => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hg n c v hcv)
  simp only [one_mul] at h
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, le_div_iff₀ hgpos] at h
  have hsum : ∑ i : N.S, ((univ.filter fun j => owner j = i).card : ℝ) = Fintype.card J := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ _)]
    rfl
  rw [hsum] at h
  have h2 : ((g - 1) * Fintype.card J : ℕ) ≤ (∑ e, N.load C e : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    linarith
  exact_mod_cast h2

end B0073
