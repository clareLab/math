module

public import B0173.Sparsification.WeightClasses
public import B0173.Statements.Main

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

theorem minSparsifierSize_le_of_witness {n : ℕ} {M : TwoQubitMatrix} {ε A : ℝ}
    {w v : Matrix (Fin n) (Fin n) ℝ} (h : IsSparsifier M ε w v) (hc : (supportCount v : ℝ) ≤ A) :
    (minSparsifierSize M ε w : ℝ) ≤ A := by
  have ht : minSparsifierSize M ε w ≤ supportCount v := Nat.sInf_le ⟨v, h, rfl⟩
  exact le_trans (Nat.cast_le.mpr ht) hc

theorem directedCutBounds : Statements.DirectedCutBounds := by
  constructor
  case right =>
    intro K hK m n hn L α β hαβ w hw hL ε hε hε1
    obtain ⟨C, hC, _, h⟩ := biasedBipartiteSparsification K hK m
    subst C
    exact ⟨h n hn L α β hαβ w hw hL ε hε hε1, fun _ _ hθ _ hr =>
      exists_bounded_ratio_sparsifier hK α β hαβ hn hw hL hθ hr hε hε1⟩
  intro M hM hprod
  have hM0 : M ≠ 0 := by
    rintro rfl
    let p : Fin 2 → ℂ := fun _ => 1
    have hp : p ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1 : ℂ) = 0)
    exact hprod ⟨vecMulVec p (star p), 0, posSemidef_vecMulVec_self_star p,
      rank_vecMulVec_eq_one hp, PosSemidef.zero, Or.inl (by simp)⟩
  obtain ⟨m, u, hdet, hMsum⟩ := exists_entangled_decomposition hM hM0 hprod
  choose U V a b hU1 hU2 hV1 hV2 ha hb huv using fun ν => exists_schmidt (hdet ν)
  set μ : Fin m → ℝ := fun ν => min (a ν) (b ν) with hμdef
  have hμ : ∀ ν, 0 < μ ν := fun ν => lt_min (ha ν) (hb ν)
  set K : ℝ := 1 + ∑ ν, (a ν / μ ν + b ν / μ ν) with hK
  have hterm : ∀ ν, 0 ≤ a ν / μ ν + b ν / μ ν := fun ν =>
    add_nonneg (div_pos (ha ν) (hμ ν)).le (div_pos (hb ν) (hμ ν)).le
  have hK1 : 1 ≤ K := by
    have := sum_nonneg fun ν (_ : ν ∈ univ) => hterm ν
    linarith
  have hαβ : ∀ ν, 1 ≤ a ν / μ ν ∧ a ν / μ ν ≤ K ∧ 1 ≤ b ν / μ ν ∧ b ν / μ ν ≤ K := by
    intro ν
    have hs := single_le_sum (f := fun ν => a ν / μ ν + b ν / μ ν) (fun ν _ => hterm ν)
      (mem_univ ν)
    have h1 : 1 ≤ a ν / μ ν := (one_le_div (hμ ν)).2 (min_le_left _ _)
    have h2 : 1 ≤ b ν / μ ν := (one_le_div (hμ ν)).2 (min_le_right _ _)
    refine ⟨h1, ?_, h2, ?_⟩ <;> linarith
  obtain ⟨C, _, hC, hCb⟩ := biasedBipartiteSparsification K hK1 m
  let D := boundedRatioConstant K m
  have hD : 0 < D := boundedRatioConstant_pos K m
  refine ⟨C, D, hC, hD, ?_⟩
  intro n hn ε hε hε1 w hw _
  dsimp only
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨v, hv, hz, hc, hE⟩ := hCb n hn L _ _ hαβ w hw hL ε hε hε1
    apply minSparsifierSize_le_of_witness _ hc
    rw [hMsum]
    exact ⟨hv, fun i j _ => hz i j, cut_isSparsifier hU1 hU2 hV1 hV2
      (fun ν => ⟨ha ν, hb ν⟩) huv (fun ν => (hμ ν).ne') hw hv hL hz hE⟩
  intro θ R hθ _ hR
  let q : ℝ := Nat.log 2 ⌊R⌋₊ + 1
  let B := D * n * Real.log (2 * n) ^ 6 * q / ε ^ 2
  have hB : 0 ≤ B := by unfold B q; positivity
  have hpart : ∀ (x : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ x i j) →
      (∀ i j, x i j ≠ 0 → θ ≤ x i j ∧ x i j ≤ R * θ) →
      ∀ L : Finset (Fin n), (∀ i j, x i j ≠ 0 → i ∈ L ∧ j ∉ L) →
        ∃ v, IsSparsifier M ε x v ∧ (supportCount v : ℝ) ≤ B ∧
          (supportCount v : ℝ) ≤ D * (vertexSupport x).card * Real.log (2 * n) ^ 6 * q / ε ^ 2 := by
    intro x hx hr L hL
    obtain ⟨v, hv, hz, hc, hE⟩ := exists_bounded_ratio_sparsifier hK1 _ _ hαβ hn hx hL hθ hr
      hε hε1
    refine ⟨v, ?_, hc.trans ?_, hc⟩
    · rw [hMsum]
      exact ⟨hv, fun i j _ => hz i j, cut_isSparsifier hU1 hU2 hV1 hV2
        (fun ν => ⟨ha ν, hb ν⟩) huv (fun ν => (hμ ν).ne') hx hv hL hz hE⟩
    · have hcard : (vertexSupport x).card ≤ n := by
        simpa using card_le_univ (vertexSupport x)
      have hd := boundedRatioConstant_pos K m
      unfold B D q
      gcongr
  constructor
  · let ℓ := Nat.log 2 n + 1
    have hℓn : n ≤ 2 ^ ℓ := (Nat.lt_pow_succ_log_self one_lt_two n).le
    have hcut : ∀ p : Fin ℓ × Bool, ∃ v, IsSparsifier M ε (cutWeight w p.1 p.2) v ∧
        (supportCount v : ℝ) ≤ B := by
      intro p
      suffices hr : ∀ i j, cutWeight w p.1 p.2 i j ≠ 0 →
          θ ≤ cutWeight w p.1 p.2 i j ∧ cutWeight w p.1 p.2 i j ≤ R * θ by
        obtain ⟨v, hv, hc, _⟩ := hpart _ (cutWeight_nonneg hw p.1 p.2) hr (cutSide n p.1 p.2)
          (fun i j h => mem_cutSide_of_cutWeight_ne_zero h)
        exact ⟨v, hv, hc⟩
      intro i j
      unfold cutWeight
      split_ifs
      · exact hR i j
      · simp
    choose v hv hc using hcut
    refine minSparsifierSize_le_of_witness (v := ∑ b, v b) ?_ ?_
    · refine ⟨fun i j => ?_, fun i j hij h0 => ?_, ?_, ?_⟩
      · rw [Matrix.sum_apply]
        exact sum_nonneg fun b _ => (hv b).1 i j
      · rw [Matrix.sum_apply]
        exact sum_eq_zero fun b _ => (hv b).2.1 i j hij (cutWeight_eq_zero h0 b.1 b.2)
      · rw [hamiltonian_sum, hamiltonian_eq_sum_cut _ w hℓn, smul_sum, ← sum_sub_distrib]
        exact posSemidef_sum _ fun b _ => (hv b).2.2.1
      · rw [hamiltonian_sum, hamiltonian_eq_sum_cut _ w hℓn, smul_sum, ← sum_sub_distrib]
        exact posSemidef_sum _ fun b _ => (hv b).2.2.2
    · have h1 := supportCount_sum_le_sum (univ : Finset (Fin ℓ × Bool)) v
      have h2 := sum_le_sum (s := univ) (fun b _ => hc b)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul] at h2
      push_cast at h2
      have hl : (ℓ : ℝ) ≤ 2 * Real.log (2 * n) := natLog_add_one_le (by omega)
      have hbound : (supportCount (∑ b, v b) : ℝ) ≤ ℓ * 2 * B ∧
          (supportCount (∑ b, v b) : ℝ) ≤ 4 * D * n * Real.log (2 * n) ^ 7 * q / ε ^ 2 := by
        have hcount : (supportCount (∑ b, v b) : ℝ) ≤ ℓ * 2 * B := by
          calc (supportCount (∑ b, v b) : ℝ) ≤ ∑ b, (supportCount (v b) : ℝ) := by
                  exact_mod_cast h1
            _ ≤ ℓ * 2 * B := h2
        refine ⟨hcount, hcount.trans ?_⟩
        calc
          (ℓ : ℝ) * 2 * B ≤ 2 * Real.log (2 * n) * 2 * B := by gcongr
          _ = _ := by unfold B q; ring
      simpa only [ℓ, Nat.cast_add, Nat.cast_one] using hbound.1
  · rintro ⟨L, hL⟩
    obtain ⟨v, hv, _, hc⟩ := hpart w hw hR L hL
    exact minSparsifierSize_le_of_witness hv hc

end B0173
