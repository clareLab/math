module

public import B0105.Multilinear.Columns

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators

noncomputable section

theorem exists_zero_pattern_fin {m Cin : ℕ} (hIn : InnerApproxWith m Cin) {K V ι H : Type}
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module K H] [Fintype H] (I : Finset ι) (hI : I.card = m) {r : ℕ}
    (B : Fin r → (ι → V) → H) (hB : ∀ i, IsMultiaffine K I (B i)) (e : ℕ) :
    ∃ (h : H →ₗ[K] (Fin (r + (e + r + 1)) → K)) (G : Finset ((ι → V) → K)) (P : Set (ι → V)),
      G.card ≤ polyBound Cin (r + (e + r + 1)) + r * (r + (e + r + 1)) ∧
      (∀ f ∈ G, IsMultiaffine K I f) ∧ IsSaturated G P ∧
      #{x | x ∈ P} * Fintype.card K ^ e ≤ Fintype.card (ι → V) ∧
      ∀ x, x ∉ P → ∀ μ : Fin r → K, (∑ i, μ i • B i x = 0 ↔ h (∑ i, μ i • B i x) = 0) := by
  obtain ⟨F₂, hF₂card, hF₂m, hF₂μ⟩ := hIn K V ι H I r B (e + r + 1) hI hB
  choose D hDs hDZ hDerr using hF₂μ
  obtain ⟨h, hh⟩ := exists_outer_approximation (K := K) (H := H) B (e + r + 1)
  let τ : Fin r × Fin (r + (e + r + 1)) → (ι → V) → K := fun p x => h (B p.1 x) p.2
  let F₃ : Finset ((ι → V) → K) := univ.image τ
  let Good : (ι → V) → Prop := fun x => ∀ μ, x ∈ D μ ↔ h (∑ i, μ i • B i x) = 0
  have hF₃ : ∀ x x', (∀ f ∈ F₂ ∪ F₃, f x = f x') → ∀ μ : Fin r → K,
      h (∑ i, μ i • B i x) = h (∑ i, μ i • B i x') := by
    intro x x' hxx' μ
    have hi : ∀ i, h (B i x) = h (B i x') := fun i => funext fun j =>
      hxx' (τ (i, j)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    simp only [map_sum, map_smul, hi]
  have hDiff : ∀ x x', (∀ f ∈ F₂ ∪ F₃, f x = f x') → ∀ μ, x ∈ D μ ↔ x' ∈ D μ :=
    fun x x' hxx' μ =>
      ⟨hDs μ x x' fun f hf => hxx' f (mem_union_left _ hf),
        hDs μ x' x fun f hf => (hxx' f (mem_union_left _ hf)).symm⟩
  have hGood : ∀ x x', (∀ f ∈ F₂ ∪ F₃, f x = f x') → (Good x ↔ Good x') := fun x x' hxx' =>
    forall_congr' fun μ => by rw [hDiff x x' hxx' μ, hF₃ x x' hxx' μ]
  refine ⟨h, F₂ ∪ F₃, {x | ¬Good x}, ?_, ?_, ?_, ?_, ?_⟩
  · have c3 : F₃.card ≤ r * (r + (e + r + 1)) := card_image_le.trans (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    exact (card_union_le _ _).trans (Nat.add_le_add hF₂card c3)
  · intro f hf
    rcases mem_union.1 hf with hf | hf
    · exact hF₂m f hf
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hf
      exact (hB p.1).linearMap_comp ((LinearMap.proj p.2).comp h)
  · intro x x' hxx' hx
    exact fun hg => hx ((hGood x x' hxx').2 hg)
  · have hsub : ∀ x, ¬Good x → ∃ μ : Fin r → K,
        (∑ i, μ i • B i x ≠ 0 ∧ h (∑ i, μ i • B i x) = 0) ∨
          (∑ i, μ i • B i x = 0 ∧ x ∉ D μ) := by
      intro x hx
      obtain ⟨μ, hμ⟩ := not_forall.1 hx
      refine ⟨μ, ?_⟩
      by_cases hD : x ∈ D μ
      · exact absurd (iff_of_true hD (by rw [hDZ μ x hD, map_zero])) hμ
      · by_cases h0 : ∑ i, μ i • B i x = 0
        · exact Or.inr ⟨h0, hD⟩
        · refine Or.inl ⟨h0, ?_⟩
          by_contra hne
          exact hμ (iff_of_false hD hne)
    let O : (Fin r → K) → Finset (ι → V) := fun μ =>
      univ.filter fun x => ∑ i, μ i • B i x ≠ 0 ∧ h (∑ i, μ i • B i x) = 0
    let P : (Fin r → K) → Finset (ι → V) := fun μ =>
      univ.filter fun x => ∑ i, μ i • B i x = 0 ∧ x ∉ D μ
    have h2 : ∀ μ, (#(O μ) + #(P μ)) * Fintype.card K ^ (e + r + 1) ≤
        2 * Fintype.card (ι → V) := fun μ => by
      have a1 : #(O μ) * Fintype.card K ^ (e + r + 1) ≤ Fintype.card (ι → V) :=
        le_trans (Nat.mul_le_mul_right _ (card_le_card fun x hx => by
          simp only [O, mem_filter, mem_univ, true_and] at hx ⊢
          exact hx)) (hh μ)
      have a2 : #(P μ) * Fintype.card K ^ (e + r + 1) ≤ Fintype.card (ι → V) :=
        le_trans (Nat.mul_le_mul_right _ (card_le_card fun x hx => by
          simp only [P, mem_filter, mem_univ, true_and] at hx ⊢
          exact hx)) (hDerr μ)
      rw [add_mul]
      omega
    have h3 : (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) ≤
        Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := by
      calc (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) =
            ∑ μ : Fin r → K, (#(O μ) + #(P μ)) * Fintype.card K ^ (e + r + 1) := sum_mul _ _ _
        _ ≤ ∑ _μ : Fin r → K, 2 * Fintype.card (ι → V) := sum_le_sum fun μ _ => h2 μ
        _ = Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    suffices hs : ∀ n : ℕ, n ≤ ∑ μ : Fin r → K, (#(O μ) + #(P μ)) →
        n * Fintype.card K ^ e ≤ Fintype.card (ι → V) by
      refine hs _ (le_trans (card_le_card fun x hx => ?_) (card_biUnion_le.trans
        (sum_le_sum fun μ _ => card_union_le (O μ) (P μ))))
      simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      obtain ⟨μ, hμ⟩ := hsub x hx
      simp only [mem_biUnion, mem_univ, true_and, mem_union, O, P, mem_filter]
      exact ⟨μ, hμ⟩
    intro n hn
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hqr : 0 < Fintype.card K ^ r * 2 := Nat.mul_pos (pow_pos Fintype.card_pos r) two_pos
    refine Nat.le_of_mul_le_mul_left ?_ hqr
    calc Fintype.card K ^ r * 2 * (n * Fintype.card K ^ e) =
          n * (Fintype.card K ^ e * Fintype.card K ^ r * 2) := by ring
      _ ≤ n * (Fintype.card K ^ e * Fintype.card K ^ r * Fintype.card K) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)
      _ = n * Fintype.card K ^ (e + r + 1) := by rw [pow_add, pow_add, pow_one]
      _ ≤ (∑ μ : Fin r → K, (#(O μ) + #(P μ))) * Fintype.card K ^ (e + r + 1) :=
          Nat.mul_le_mul_right _ hn
      _ ≤ Fintype.card K ^ r * (2 * Fintype.card (ι → V)) := h3
      _ = Fintype.card K ^ r * 2 * Fintype.card (ι → V) := by ring
  · intro x hx μ
    have hg : Good x := not_not.1 hx
    exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => hDZ μ x ((hg μ).2 h0)⟩

theorem exists_zero_pattern {m Cin : ℕ} (hIn : InnerApproxWith m Cin) {K V ι H : Type}
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module K H] [Fintype H] (I : Finset ι) (hI : I.card = m) {κ : Type}
    [Fintype κ] (B : κ → (ι → V) → H) (hB : ∀ i, IsMultiaffine K I (B i)) (e : ℕ) :
    ∃ (u : ℕ) (h : H →ₗ[K] (Fin u → K)) (G : Finset ((ι → V) → K)) (P : Set (ι → V)),
      u = Fintype.card κ + (e + Fintype.card κ + 1) ∧
      G.card ≤ polyBound Cin u + Fintype.card κ * u ∧
      (∀ f ∈ G, IsMultiaffine K I f) ∧ IsSaturated G P ∧
      #{x | x ∈ P} * Fintype.card K ^ e ≤ Fintype.card (ι → V) ∧
      ∀ x, x ∉ P → ∀ μ : κ → K, (∑ i, μ i • B i x = 0 ↔ h (∑ i, μ i • B i x) = 0) := by
  set σ := Fintype.equivFin κ
  obtain ⟨h, G, P, hG, hGm, hPs, hPc, hP⟩ :=
    exists_zero_pattern_fin hIn I hI (fun i => B (σ.symm i)) (fun i => hB _) e
  refine ⟨_, h, G, P, rfl, hG, hGm, hPs, hPc, fun x hx μ => ?_⟩
  have e1 : ∑ i, μ i • B i x = ∑ i, μ (σ.symm i) • B (σ.symm i) x :=
    (Equiv.sum_comp σ.symm fun i => μ i • B i x).symm
  rw [e1]
  exact hP x hx fun i => μ (σ.symm i)

end

end B0105
