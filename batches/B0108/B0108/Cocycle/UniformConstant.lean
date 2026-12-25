module

public import B0108.Hadamard.Diagonal
public import B0108.Hadamard.Rescale

@[expose] public section

open Filter

namespace B0108

open B0039

noncomputable section

theorem fixed_of_closure {Γ : Type*} [Group Γ] {X : Type*} [MetricSpace X]
    (ρ : Γ →* (X ≃ᵢ X)) {S : Set Γ} (hS : Subgroup.closure S = ⊤) {z : X}
    (hz : ∀ s ∈ S, ρ s z = z) (g : Γ) : ρ g z = z := by
  let H : Subgroup Γ :=
    { carrier := {g | ρ g z = z}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, IsometryEquiv.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc ρ a⁻¹ z = ρ a⁻¹ (ρ a z) := by rw [ha]
          _ = z := by rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le _).2 fun s hs => hz s hs
  rw [hS] at hle
  exact hle (Subgroup.mem_top g)

theorem exists_uniformFixedPointConstant {Γ : Type} [Group Γ] (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤) (hFP : HadamardFixedPointProperty Γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Y : HadamardSpace) (ρ : Γ →* (Y ≃ᵢ Y)) (z : Y),
      ∃ p : Y, (∀ g, ρ g p = p) ∧
        (S.card : ℝ) * dist z p ^ 2 ≤ A ^ 2 * ∑ s ∈ S, dist z (ρ s z) ^ 2 := by
  by_contra H
  push Not at H
  have H' : ∀ j : ℕ, ∃ (Y : HadamardSpace) (ρ : Γ →* (Y ≃ᵢ Y)) (z : Y), ∀ p : Y,
      (∀ g, ρ g p = p) → ((2 : ℝ) ^ j) ^ 2 * ∑ s ∈ S, dist z (ρ s z) ^ 2 < S.card * dist z p ^ 2 :=
    fun j => H _ (by positivity)
  choose Y ρ z hz using H'
  have h4 : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := fun j => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hσ : ∀ j, 0 < ∑ s ∈ S, dist (z j) (ρ j s (z j)) ^ 2 := by
    intro j
    refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => sq_nonneg _) fun h0 => ?_
    have hfix : ∀ s ∈ (S : Set Γ), ρ j s (z j) = z j := by
      intro s hs
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg
        (dist (z j) (ρ j s (z j)))).1 h0.symm s hs
      exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)).symm
    have h2 := hz j (z j) (fixed_of_closure (ρ j) hS hfix)
    rw [dist_self, ← h0] at h2
    norm_num at h2
  have hk : 0 < (S.card : ℝ) := by
    have h1 := hσ 0
    rcases Finset.eq_empty_or_nonempty S with h | h
    · rw [h, Finset.sum_empty] at h1
      exact absurd h1 (lt_irrefl 0)
    · exact_mod_cast h.card_pos
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → ℝ, σ = fun j => ∑ s ∈ S, dist (z j) (ρ j s (z j)) ^ 2 :=
    ⟨_, rfl⟩
  have hσ' : ∀ j, 0 < σ j := fun j => by rw [hσdef]; exact hσ j
  have hzσ : ∀ j p, (∀ g, ρ j g p = p) → ((2 : ℝ) ^ j) ^ 2 * σ j < S.card * dist (z j) p ^ 2 :=
    fun j p hp => by rw [hσdef]; exact hz j p hp
  have hsσ : ∀ j, ∀ s ∈ S, dist (z j) (ρ j s (z j)) ^ 2 ≤ σ j := fun j s hs => by
    rw [hσdef]
    exact Finset.single_le_sum (f := fun s => dist (z j) (ρ j s (z j)) ^ 2)
      (fun s _ => sq_nonneg _) hs
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun j => S.card / (((2 : ℝ) ^ j) ^ 2 * σ j) := ⟨_, rfl⟩
  have hc : ∀ j, 0 < c j := fun j => by
    rw [hcdef]
    exact div_pos hk (mul_pos (by positivity) (hσ' j))
  have e4 : ∀ j, c j * (((2 : ℝ) ^ j) ^ 2 * σ j) = S.card := fun j => by
    rw [hcdef]
    exact div_mul_cancel₀ _ (mul_pos (by positivity) (hσ' j)).ne'
  let Z : ℕ → HadamardSpace := fun j => rescaleSpace (Y j) (c j) (hc j)
  let ρ' : ∀ j, Γ →* (Z j ≃ᵢ Z j) := fun j => (rescaleSpace.hom (Y j) (c j) (hc j)).comp (ρ j)
  let o : ∀ j, Z j := fun j => rescaleSpace.of (Y j) (c j) (hc j) (z j)
  have hgen : ∀ s ∈ (S : Set Γ), Summable fun j => dist (o j) (ρ' j s (o j)) ^ 2 := by
    intro s hs
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (S.card : ℝ))
    have e1 : dist (o j) (ρ' j s (o j)) ^ 2 = c j * dist (z j) (ρ j s (z j)) ^ 2 := by
      rw [rescaleSpace.dist_sq, show rescaleSpace.point (o j) = z j from rfl,
        show rescaleSpace.point (ρ' j s (o j)) = ρ j s (z j) from rfl]
    have e2 : c j * σ j = S.card * (1 / 4) ^ j := by
      have h40 : (4 : ℝ) ^ j ≠ 0 := by positivity
      have h5 := e4 j
      rw [h4] at h5
      rw [one_div_pow]
      field_simp
      linear_combination h5
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left (hsσ j s hs) (hc j).le
  let D := PL2.diagHom ρ' o (PL2.summable_of_closure ρ' o hS hgen)
  have : Nonempty (pl2Space o) := ⟨PL2.basePoint o⟩
  obtain ⟨p, hp⟩ := hFP (pl2Space o) D
  have hfixj : ∀ j g, ρ j g (rescaleSpace.point (p.val j)) = rescaleSpace.point (p.val j) := by
    intro j g
    have h1 := congrArg (fun q : PL2 o => rescaleSpace.point (q.val j)) (hp g)
    exact h1
  have hbig : ∀ j, 1 < dist (p.val j) (o j) ^ 2 := by
    intro j
    have h1 := hzσ j _ (hfixj j)
    rw [dist_comm, rescaleSpace.dist_sq, show rescaleSpace.point (o j) = z j from rfl]
    have h5 : c j * (((2 : ℝ) ^ j) ^ 2 * σ j) < c j * (S.card * dist (z j)
        (rescaleSpace.point (p.val j)) ^ 2) := mul_lt_mul_of_pos_left h1 (hc j)
    rw [e4 j] at h5
    have h6 : (S.card : ℝ) * 1 < S.card * (c j * dist (z j) (rescaleSpace.point (p.val j)) ^ 2) :=
      by linarith [show c j * (S.card * dist (z j) (rescaleSpace.point (p.val j)) ^ 2) =
        S.card * (c j * dist (z j) (rescaleSpace.point (p.val j)) ^ 2) by ring]
    exact lt_of_mul_lt_mul_left h6 hk.le
  have ht := p.summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  exact absurd (hN N le_rfl) (not_lt.2 (hbig N).le)

end

end B0108
