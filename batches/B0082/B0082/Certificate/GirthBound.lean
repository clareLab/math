module

public import B0082.Certificate.Circulation
public import B0073.GirthBound

@[expose] public section

universe u

namespace B0082

open B0073 B0073.Network

open Finset Matrix

theorem certificate_weighted_girth_bound : Statements.CertificateWeightedGirthBound.{u} := by
  intro N K _ _ k n ⟨C⟩ l γ hl hγ hcyc
  obtain ⟨Y, X, hc⟩ := C.exists_circulation
  obtain ⟨Y', X', hc'⟩ := N.exists_complex_circulation Prod.fst _ _ Y X hc
  set M := N.flowFamily Prod.fst (fun t => (N.slot n t).1)
    (Network.orientationSign ℂ fun _ => true) Y' X'
  have hA₀ : ∑ a ∈ univ.map Function.Embedding.inr, ((l a : ℂ) • M a) =
      diagonal fun j : N.S × Fin k => ((l (.inr j.1) : ℝ) : ℂ) := by
    rw [Finset.sum_map]
    ext i i'
    rw [Matrix.sum_apply]
    by_cases hii : i = i'
    · subst hii
      simp [M, Network.flowFamily, diagonal_apply_eq]
    · simp [M, Network.flowFamily, diagonal_apply_ne _ hii]
  have h := card_le_sum_rank hl hγ hcyc hc' _ _ (fun j => hl _) hA₀
  have hcard : (Fintype.card (N.S × Fin k) : ℝ) = (k : ℝ) * Fintype.card N.S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at h
  refine h.trans ?_
  rw [Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun s _ => ?_)
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hl _).le) (hγ _).le
    have hr := N.rank_flowFamily_inl Prod.fst (fun t => (N.slot n t).1)
      (Network.orientationSign ℂ fun _ => true) Y' X' e
    rw [N.card_slot_edge n e] at hr
    exact_mod_cast hr
  · rw [div_mul_eq_mul_div, N.rank_flowFamily_inr, N.card_filter_fst]

theorem certificate_girth_bound (N : Network) (K : Type u) [Field K] [CharZero K] (k n : ℕ)
    (hN : N.CertifiesRate K k n) (g : ℕ)
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) :
    (g - 1) * (k * Fintype.card N.S) ≤ n * ∑ e, N.cap e := by
  rcases Nat.lt_or_ge g 2 with hg2 | hg2
  · rw [show g - 1 = 0 by omega, zero_mul]
    exact Nat.zero_le _
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have h := certificate_weighted_girth_bound N K k n hN (fun _ => 1) (fun _ => (g : ℝ))
    (fun _ => one_pos) (fun _ => hgpos) (fun m c v hcv _ => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hg m c v hcv)
  simp only [one_mul] at h
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, le_div_iff₀ hgpos, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at h
  have h2 : (((g - 1) * (k * Fintype.card N.S) : ℕ) : ℝ) ≤ ((n * ∑ e, N.cap e : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    nlinarith
  exact_mod_cast h2

end B0082
