module

public import B0061.RankFunction.Basic
public import B0061.Configuration.Monomial
public import B0061.Interpolation

@[expose] public section

namespace B0061

open Finset Matrix B0034.Statements
open scoped Kronecker

variable {κ K : Type*} [Fintype κ] [DecidableEq κ] [Field K] {d : ℕ}

theorem pos_of_not_isMonomial {A : Matrix (Fin d) (Fin d) K} (hA' : ¬ IsMonomial A) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    exact absurd ⟨fun i => i.elim0, fun j => j.elim0⟩ hA'
  · exact h

theorem expRank_kron_univ_left {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (Q : Matrix κ κ K)
    (t : ℝ) (S' : Finset κ) :
    expRank (A ⊗ₖ Q) t ((univ : Finset (Fin d)) ×ˢ S') = d * expRank Q t S' := by
  unfold expRank
  simp only [cfgRank_kron_univ_left hA, Nat.cast_sum]
  rw [bern_sum_rowSlice t (fun _ T' => (cfgRank Q S' T' : ℝ)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem normExpRank_kron_ge {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hd : 0 < d)
    (Q : Matrix κ κ K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    normExpRank Q s t ≤ normExpRank (A ⊗ₖ Q) s t := by
  have h := interpMean_mono (F := expRank (A ⊗ₖ Q) t) (expRank_submodular _ ht0 ht1) hs0 hs1
    (Finset.empty_subset univ)
  rw [interpMean_empty, interpMean_univ] at h
  simp only [expRank_kron_univ_left hA] at h
  rw [bern_const_mul] at h
  unfold normExpRank
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hκ | hκ
  · rw [hκ]
    simp
  · have hnR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [div_le_div_iff₀ hnR (mul_pos hdR hnR)]
    nlinarith [mul_le_mul_of_nonneg_right h hnR.le]

theorem defect_kron_ge {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A) (hA' : ¬ IsMonomial A)
    (Q : Matrix κ κ K) {x : κ} {S' : Finset κ} (hx : x ∉ S') {s t : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s * (1 - s) ^ (d - 1) * (marginalGain Q t x S' * (1 - marginalGain Q t x S')) ≤
      defect (expRank (A ⊗ₖ Q) t) s x ((univ : Finset (Fin d)) ×ˢ S') := by
  have : DecidableEq K := Classical.decEq K
  have hAinv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset κ → ℝ, ∀ T',
      χ T' = (cfgRank Q (insert x S') T' : ℝ) - cfgRank Q S' T' := ⟨_, fun _ => rfl⟩
  have hχz : bern t univ χ = marginalGain Q t x S' := by
    rw [marginalGain_eq, Finset.erase_eq_of_notMem hx]
    exact bern_congr fun T' _ => hχ T'
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin d × κ) → Finset (Fin d), ∀ T, G T = univ.filter fun j =>
      cfgRank Q (insert x S') (rowSlice T j) = cfgRank Q S' (rowSlice T j) + 1 :=
    ⟨_, fun _ => rfl⟩
  have hχG : ∀ T j, χ (rowSlice T j) = if j ∈ G T then 1 else 0 := fun T j => by
    have hmem : j ∈ G T ↔ cfgRank Q (insert x S') (rowSlice T j) =
        cfgRank Q S' (rowSlice T j) + 1 := by
      rw [hG, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ j)
    rw [hχ]
    rcases cfgRank_insert_left Q x S' (rowSlice T j) with h | h
    · have hn : j ∉ G T := fun h' => by
        have h'' := hmem.mp h'
        omega
      rw [ite_eq_right hn, h, sub_self]
    · rw [ite_eq_left (hmem.mpr h), h, Nat.cast_succ]
      ring
  have hcardG : ∀ T, ((G T).card : ℝ) = ∑ j, χ (rowSlice T j) := fun T => by
    simp only [hχG]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hX : ∀ T, (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
        (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
      cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T = (G T).card := fun T => by
    have e : (univ : Finset (Fin d)) ×ˢ S' ∪ (univ : Finset (Fin d)) ×ˢ {x} =
        (univ : Finset (Fin d)) ×ˢ insert x S' := by
      rw [← Finset.product_union, Finset.union_comm, ← Finset.insert_eq]
    rw [e, cfgRank_kron_univ_left hA, cfgRank_kron_univ_left hA, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib, hcardG]
    exact Finset.sum_congr rfl fun j _ => (hχ _).symm
  obtain ⟨Hs, hHs⟩ : ∃ Hs : Fin d → Finset (Fin d), ∀ i,
      Hs i = univ.filter fun j => A⁻¹ j i ≠ 0 := ⟨_, fun _ => rfl⟩
  have hT : ∀ T : Finset (Fin d × κ),
      s * (1 - s) ^ (d - 1) *
          ((∑ i, (1 - ∏ j ∈ Hs i, (1 - χ (rowSlice T j)))) - ∑ j, χ (rowSlice T j)) ≤
        bern s univ (fun Y : Finset (Fin d) =>
          (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) -
          s * ((cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
            (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) := by
    intro T
    have hrank : ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).rank = Fintype.card ↥(G T) := by
      rw [B0034.rank_rows_of_isUnit _ hAinv, Fintype.card_coe]
    have hcols := bern_rank_cols_ge ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id) hrank hs0 hs1
    have hblock : ∀ Y : Finset (Fin d),
        ((((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank : ℝ) ≤
        (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T := fun Y => by
      have h := cfgRank_kron_block hA Q x S' T Y
      rw [← hG T] at h
      have h' : (((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank + cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T ≤
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T := h
      have h'' : ((((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).submatrix id
          ((↑) : ↥Y → Fin d)).rank : ℝ) +
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T ≤
          cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T := by
        exact_mod_cast h'
      linarith
    have hn0 : (((univ.filter fun i =>
        ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0).card : ℕ) : ℝ) =
        ∑ i, (1 - ∏ j ∈ Hs i, (1 - χ (rowSlice T j))) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hex : ∃ j ∈ Hs i, j ∈ G T
      · obtain ⟨j, hjH, hjG⟩ := hex
        have hne : ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0 := fun h0 => by
          have h1 := congrFun h0 ⟨j, hjG⟩
          rw [hHs, Finset.mem_filter] at hjH
          exact hjH.2 h1
        have hp : ∏ j ∈ Hs i, (1 - χ (rowSlice T j)) = 0 :=
          Finset.prod_eq_zero hjH (by rw [hχG, ite_eq_left hjG, sub_self])
        rw [ite_eq_left hne, hp, sub_zero]
      · push Not at hex
        have heq : ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i = 0 := by
          funext j
          by_contra hne
          exact hex j.1 (by rw [hHs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne⟩) j.2
        have hp : ∏ j ∈ Hs i, (1 - χ (rowSlice T j)) = 1 :=
          Finset.prod_eq_one fun j hjH => by rw [hχG, ite_eq_right (hex j hjH), sub_zero]
        have hc : ¬ ((A⁻¹).submatrix ((↑) : ↥(G T) → Fin d) id).col i ≠ 0 := not_not.mpr heq
        rw [ite_eq_right hc, hp, sub_self]
    have hmono := bern_mono hs0 hs1 (Ω := univ) fun Y _ => hblock Y
    rw [Fintype.card_coe, hn0, hcardG T] at hcols
    rw [hX T, hcardG T]
    linarith
  have hdefect : defect (expRank (A ⊗ₖ Q) t) s x ((univ : Finset (Fin d)) ×ˢ S') =
      bern t univ (fun T => bern s univ (fun Y : Finset (Fin d) =>
          (cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪ Y ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T) -
          s * ((cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S' ∪
            (univ : Finset (Fin d)) ×ˢ {x}) T : ℝ) -
            cfgRank (A ⊗ₖ Q) ((univ : Finset (Fin d)) ×ˢ S') T)) := by
    unfold defect expRank
    rw [bern_comm]
    simp only [bern_sub, bern_const, bern_const_mul]
    ring
  have hprod : ∀ i, bern t univ (fun T => ∏ j ∈ Hs i, (1 - χ (rowSlice T j))) =
      (1 - marginalGain Q t x S') ^ (Hs i).card := fun i => by
    have e : ∀ T : Finset (Fin d × κ), ∏ j ∈ Hs i, (1 - χ (rowSlice T j)) =
        ∏ j, (if j ∈ Hs i then 1 - χ (rowSlice T j) else 1) := fun T => by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [bern_congr fun T _ => e T,
      bern_prod_rowSlice t (fun j T' => if j ∈ Hs i then 1 - χ T' else 1)]
    have e2 : ∀ j, bern t univ (fun T' => if j ∈ Hs i then 1 - χ T' else 1) =
        if j ∈ Hs i then 1 - marginalGain Q t x S' else 1 := fun j => by
      by_cases hj : j ∈ Hs i
      · simp only [hj, ↓reduceIte]
        rw [bern_sub, bern_const, hχz]
      · simp only [hj, ↓reduceIte]
        exact bern_const _ _ _
    rw [Finset.prod_congr rfl fun j _ => e2 j, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  have hE : bern t univ (fun T => s * (1 - s) ^ (d - 1) *
        ((∑ i, (1 - ∏ j ∈ Hs i, (1 - χ (rowSlice T j)))) - ∑ j, χ (rowSlice T j))) =
      s * (1 - s) ^ (d - 1) *
        (∑ i, (1 - (1 - marginalGain Q t x S') ^ (Hs i).card) - d * marginalGain Q t x S') := by
    rw [bern_const_mul, bern_sub, bern_sum, bern_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [bern_sub, bern_const, hprod i]
    · rw [Finset.sum_congr rfl fun j _ => (bern_rowSlice t j χ).trans hχz, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hcol, i₀, j, j', hjj', hj, hj'⟩ := not_monomial_inv hA hA'
  have h1 : ∀ i, 1 ≤ (Hs i).card := fun i => by
    obtain ⟨j, hj⟩ := hcol i
    rw [hHs]
    exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have h2 : ∃ i, 2 ≤ (Hs i).card := ⟨i₀, by
    rw [← Finset.card_pair hjj', hHs]
    refine Finset.card_le_card fun a ha => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter]
    rcases ha with rfl | rfl
    · exact ⟨Finset.mem_univ _, hj⟩
    · exact ⟨Finset.mem_univ _, hj'⟩⟩
  have hz := marginalGain_mem_Icc Q ht0 ht1 x S'
  have hsum := sum_one_sub_pow_ge hz.1 hz.2 (fun i => (Hs i).card) h1 h2
  rw [Fintype.card_fin] at hsum
  have hc : 0 ≤ s * (1 - s) ^ (d - 1) := mul_nonneg hs0 (pow_nonneg (sub_nonneg.mpr hs1) _)
  rw [hdefect]
  calc s * (1 - s) ^ (d - 1) * (marginalGain Q t x S' * (1 - marginalGain Q t x S'))
      ≤ s * (1 - s) ^ (d - 1) *
          (∑ i, (1 - (1 - marginalGain Q t x S') ^ (Hs i).card) - d * marginalGain Q t x S') :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = bern t univ (fun T => s * (1 - s) ^ (d - 1) *
          ((∑ i, (1 - ∏ j ∈ Hs i, (1 - χ (rowSlice T j)))) - ∑ j, χ (rowSlice T j))) := hE.symm
    _ ≤ _ := bern_mono ht0 ht1 fun T _ => hT T

theorem normExpRank_kron_defect {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A)
    (Q : Matrix κ κ K) {s t δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / d * s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
        δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t) ≤
      normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t := by
  have hd := pos_of_not_isMonomial hA'
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hn | hn
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    simp [bernGainVar, meanGain, normExpRank]
  have hnR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (Fintype.card κ : ℝ) ≠ 0 := hnR.ne'
  have hdn : (d : ℝ) * Fintype.card κ ≠ 0 := (mul_pos hdR hnR).ne'
  have hsm0 : 0 ≤ (1 - δ) * s := mul_nonneg (sub_nonneg.mpr hδ1) hs0
  have hsm1 : (1 - δ) * s ≤ 1 := by nlinarith
  have hzig : ∀ (x' : κ) (S : Finset κ), marginalGain Q t x' (S.erase x') = marginalGain Q t x' S :=
    fun x' S => grad_erase _ _ _
  have hjump : ∀ (x' : κ) (S'' : Finset κ), x' ∉ S'' →
      jump (expRank (A ⊗ₖ Q) t) x' ((univ : Finset (Fin d)) ×ˢ S'') = d * marginalGain Q t x' S'' :=
    fun x' S'' hx => by
      have e : (univ : Finset (Fin d)) ×ˢ S'' ∪ (univ : Finset (Fin d)) ×ˢ {x'} =
          (univ : Finset (Fin d)) ×ˢ insert x' S'' := by
        rw [← Finset.product_union, Finset.union_comm, ← Finset.insert_eq]
      unfold jump
      rw [e, expRank_kron_univ_left hA, expRank_kron_univ_left hA, marginalGain, grad,
        Finset.erase_eq_of_notMem hx]
      ring
  have hterm : ∀ x' : κ,
      s * (1 - s) ^ (d - 1) *
          bern ((1 - δ) * s) univ (fun S => marginalGain Q t x' S * (1 - marginalGain Q t x' S)) -
        d * bern ((1 - δ) * s) univ (marginalGain Q t x') + d * bern ((1 - δ) * s + δ) univ
            (marginalGain Q t x') ≤
      bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          defect (expRank (A ⊗ₖ Q) t) s x' ((univ : Finset (Fin d)) ×ˢ S'') -
            jump (expRank (A ⊗ₖ Q) t) x' ((univ : Finset (Fin d)) ×ˢ S'')) +
        bern ((1 - δ) * s + δ) (univ.erase x')
          (fun S'' => jump (expRank (A ⊗ₖ Q) t) x' ((univ : Finset (Fin d)) ×ˢ S'')) := by
    intro x'
    have hx' : x' ∈ (univ : Finset κ) := Finset.mem_univ x'
    have hout : ∀ S'' ⊆ univ.erase x', x' ∉ S'' :=
      fun S'' hS h => Finset.notMem_erase x' univ (hS h)
    have hm1 : bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          s * (1 - s) ^ (d - 1) * (marginalGain Q t x' S'' * (1 - marginalGain Q t x' S'')) - d *
              marginalGain Q t x' S'') ≤
        bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          defect (expRank (A ⊗ₖ Q) t) s x' ((univ : Finset (Fin d)) ×ˢ S'') -
            jump (expRank (A ⊗ₖ Q) t) x' ((univ : Finset (Fin d)) ×ˢ S'')) :=
      bern_mono hsm0 hsm1 fun S'' hS => by
        rw [hjump x' S'' (hout S'' hS)]
        linarith [defect_kron_ge hA hA' Q (hout S'' hS) hs0 hs1 ht0 ht1]
    have hm2 : bern ((1 - δ) * s + δ) (univ.erase x')
          (fun S'' => jump (expRank (A ⊗ₖ Q) t) x' ((univ : Finset (Fin d)) ×ˢ S'')) =
        bern ((1 - δ) * s + δ) (univ.erase x') (fun S'' => d * marginalGain Q t x' S'') :=
      bern_congr fun S'' hS => hjump x' S'' (hout S'' hS)
    have hm3 : bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          s * (1 - s) ^ (d - 1) * (marginalGain Q t x' S'' * (1 - marginalGain Q t x' S'')) - d *
              marginalGain Q t x' S'') =
        s * (1 - s) ^ (d - 1) *
            bern ((1 - δ) * s) univ (fun S => marginalGain Q t x' S * (1 - marginalGain Q t x' S)) -
          d * bern ((1 - δ) * s) univ (marginalGain Q t x') := by
      rw [← (bern_of_erase_eq hx' (φ := fun S'' =>
          s * (1 - s) ^ (d - 1) * (marginalGain Q t x' S'' * (1 - marginalGain Q t x' S'')) - d *
              marginalGain Q t x' S'')
          (fun S => by simp only [hzig]) _).1, bern_sub, bern_const_mul, bern_const_mul]
    have hm4 : bern ((1 - δ) * s + δ) (univ.erase x') (fun S'' => d * marginalGain Q t x' S'') =
        d * bern ((1 - δ) * s + δ) univ (marginalGain Q t x') := by
      rw [← (bern_of_erase_eq hx' (φ := fun S'' => (d : ℝ) * marginalGain Q t x' S'')
        (fun S => by simp only [hzig]) _).1, bern_const_mul]
    rw [hm2, hm4]
    rw [hm3] at hm1
    linarith
  have hsum := Finset.sum_le_sum fun x' (_ : x' ∈ (univ : Finset κ)) => hterm x'
  have hv : ∑ x' : κ, bern ((1 - δ) * s) univ
      (fun S => marginalGain Q t x' S * (1 - marginalGain Q t x' S)) =
      Fintype.card κ * bernGainVar Q ((1 - δ) * s) t := by
    unfold bernGainVar
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have hbm : ∑ x' : κ, bern ((1 - δ) * s) univ (marginalGain Q t x') =
      Fintype.card κ * meanGain Q ((1 - δ) * s) t := by
    unfold meanGain
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have hbp : ∑ x' : κ, bern ((1 - δ) * s + δ) univ (marginalGain Q t x') =
      Fintype.card κ * meanGain Q ((1 - δ) * s + δ) t := by
    unfold meanGain
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have h5 : ∑ x' : κ, (s * (1 - s) ^ (d - 1) *
          bern ((1 - δ) * s) univ (fun S => marginalGain Q t x' S * (1 - marginalGain Q t x' S)) -
        d * bern ((1 - δ) * s) univ (marginalGain Q t x') + d * bern ((1 - δ) * s + δ) univ
            (marginalGain Q t x')) =
      Fintype.card κ * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
        d * meanGain Q ((1 - δ) * s) t + d * meanGain Q ((1 - δ) * s + δ) t) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hv, hbm, hbp]
    ring
  have hsg := defect_sum_le (F := expRank (A ⊗ₖ Q) t) (expRank_submodular _ ht0 ht1) hs0 hs1 hδ0 hδ1
  have hRA : bern s univ (expRank (A ⊗ₖ Q) t) = d * Fintype.card κ * normExpRank (A ⊗ₖ Q) s t := by
    unfold normExpRank
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      mul_comm ((d : ℝ) * Fintype.card κ), div_mul_cancel₀ _ hdn]
  have hRQ : bern s univ (fun S' => expRank (A ⊗ₖ Q) t ((univ : Finset (Fin d)) ×ˢ S')) =
      d * Fintype.card κ * normExpRank Q s t := by
    simp only [expRank_kron_univ_left hA]
    rw [bern_const_mul]
    unfold normExpRank
    rw [mul_assoc, mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have key : δ * (Fintype.card κ * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
        d * meanGain Q ((1 - δ) * s) t + d * meanGain Q ((1 - δ) * s + δ) t)) ≤
      d * Fintype.card κ * normExpRank (A ⊗ₖ Q) s t - d * Fintype.card κ * normExpRank Q s t := by
    rw [← h5, ← hRA, ← hRQ]
    exact (mul_le_mul_of_nonneg_left hsum hδ0).trans hsg
  have hdd : δ / (d : ℝ) * d = δ := div_mul_cancel₀ δ hdR.ne'
  have hfinal : (δ / d * s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
        δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t)) * (d * Fintype.card κ) ≤
      (normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t) * (d * Fintype.card κ) := by
    calc (δ / d * s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
          δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t)) * (d * Fintype.card κ)
        = δ / d * d * (Fintype.card κ * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t)) -
            δ * (Fintype.card κ * (d * meanGain Q ((1 - δ) * s) t - d * meanGain Q
                ((1 - δ) * s + δ) t)) := by
          ring
      _ = δ * (Fintype.card κ * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
            d * meanGain Q ((1 - δ) * s) t + d * meanGain Q ((1 - δ) * s + δ) t)) := by
          rw [hdd]
          ring
      _ ≤ d * Fintype.card κ * normExpRank (A ⊗ₖ Q) s t - d * Fintype.card κ *
          normExpRank Q s t := key
      _ = (normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t) * (d * Fintype.card κ) := by ring
  exact le_of_mul_le_mul_right hfinal (mul_pos hdR hnR)

theorem continuous_bernGainVar (C : Matrix κ κ K) (t : ℝ) : Continuous fun s =>
    bernGainVar C s t := by
  unfold bernGainVar
  exact (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _

theorem continuous_normExpRank (C : Matrix κ κ K) (t : ℝ) : Continuous fun s =>
    normExpRank C s t := by
  unfold normExpRank
  exact (continuous_bern univ _).div_const _

theorem integral_bernGainVar_le {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hA' : ¬ IsMonomial A)
    (Q : Matrix κ κ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {η δ : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (hδ : 0 < δ) (hδη : δ ≤ η / 2) :
    ∫ u in (0 : ℝ)..1, bernGainVar Q u t ≤
      η / 2 + d * 2 ^ (d - 1) / η ^ d *
        ((∫ s in (0 : ℝ)..1, normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t) / δ + δ) := by
  have hd := pos_of_not_isMonomial hA'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ1 : δ < 1 := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hint : ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ a b : ℝ,
      IntervalIntegrable φ MeasureTheory.volume a b := fun hφ a b => hφ.intervalIntegrable a b
  have hVc : Continuous fun u => bernGainVar Q u t := continuous_bernGainVar Q t
  have hBc : Continuous fun u => meanGain Q u t := continuous_meanGain Q t
  have hEc : Continuous fun s => normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t :=
    (continuous_normExpRank _ t).sub (continuous_normExpRank Q t)
  have hVs : Continuous fun s => bernGainVar Q ((1 - δ) * s) t :=
    hVc.comp (continuous_const.mul continuous_id)
  have hBs : Continuous fun s => meanGain Q ((1 - δ) * s) t :=
    hBc.comp (continuous_const.mul continuous_id)
  have hBs' : Continuous fun s => meanGain Q ((1 - δ) * s + δ) t :=
    hBc.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hcV : Continuous fun s => s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow _)).mul hVs
  have hB2 : Continuous fun s => meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t :=
    hBs.sub hBs'
  have hf1 : Continuous fun s => δ / d * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t) :=
    continuous_const.mul hcV
  have hf2 : Continuous fun s => δ *
      (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t) :=
    continuous_const.mul hB2
  have hf12 : Continuous fun s => δ / d * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t) -
      δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t) := hf1.sub hf2
  have hV0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bernGainVar Q u t := fun u hu =>
    (bernGainVar_mem_Icc Q hu.1 hu.2 ht0 ht1).1
  have hV1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, bernGainVar Q u t ≤ 1 / 4 := fun u hu =>
    (bernGainVar_mem_Icc Q hu.1 hu.2 ht0 ht1).2
  have hcV0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
    fun s hs => mul_nonneg (mul_nonneg hs.1 (pow_nonneg (sub_nonneg.mpr hs.2) _))
      (hV0 _ ⟨mul_nonneg h1δ.le hs.1, by nlinarith [mul_nonneg hδ.le hs.1, hs.2]⟩)
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      δ / d * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t) -
          δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t) ≤
        normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t := fun s hs => by
    have h := normExpRank_kron_defect hA hA' Q hs.1 hs.2 ht0 ht1 hδ.le hδ1.le
    calc δ / d * (s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t) -
          δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t)
        = δ / d * s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t -
          δ * (meanGain Q ((1 - δ) * s) t - meanGain Q ((1 - δ) * s + δ) t) := by ring
      _ ≤ normExpRank (A ⊗ₖ Q) s t - normExpRank Q s t := h
  have hJint := intervalIntegral.integral_mono_on zero_le_one (hint hf12 0 1) (hint hEc 0 1)
    hstep
  rw [intervalIntegral.integral_sub (hint hf1 0 1) (hint hf2 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint hBs 0 1) (hint hBs' 0 1)] at hJint
  have hsub1 : ∫ s in (0 : ℝ)..1, meanGain Q ((1 - δ) * s) t =
      (1 - δ)⁻¹ * ∫ u in (0 : ℝ)..(1 - δ), meanGain Q u t := by
    have h := intervalIntegral.integral_comp_mul_left (fun u => meanGain Q u t) h1δ.ne'
      (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at h
    exact h
  have hsub2 : ∫ s in (0 : ℝ)..1, meanGain Q ((1 - δ) * s + δ) t =
      (1 - δ)⁻¹ * ∫ u in δ..1, meanGain Q u t := by
    have h := intervalIntegral.integral_comp_mul_add (fun u => meanGain Q u t) h1δ.ne' δ
      (a := 0) (b := 1)
    rw [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
    exact h
  have hL : (∫ u in (0 : ℝ)..(1 - δ), meanGain Q u t) - ∫ u in δ..1, meanGain Q u t ≤ δ := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hint hBc 0 δ)
      (hint hBc δ (1 - δ))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hint hBc δ (1 - δ))
      (hint hBc (1 - δ) 1)
    have h3 : ∫ u in (0 : ℝ)..δ, meanGain Q u t ≤ δ := by
      have h := intervalIntegral.integral_mono_on hδ.le (hint hBc 0 δ)
        (hint (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)) 0 δ)
        fun u hu => (meanGain_mem_Icc Q hu.1 (by linarith [hu.2]) ht0 ht1).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
      exact h
    have h4 : 0 ≤ ∫ u in (1 - δ)..1, meanGain Q u t :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu =>
        (meanGain_mem_Icc Q (by linarith [hu.1]) hu.2 ht0 ht1).1
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ∫ s in (0 : ℝ)..1, normExpRank (A ⊗ₖ Q) s t -
      normExpRank Q s t := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ s in (0 : ℝ)..1, s * (1 - s) ^ (d - 1) * bernGainVar Q
      ((1 - δ) * s) t :=
    ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ u in (0 : ℝ)..(1 - δ), meanGain Q u t := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ u in δ..1, meanGain Q u t := ⟨_, rfl⟩
  rw [← hε, ← hJ, hsub1, hsub2, ← hI1, ← hI2] at hJint
  rw [← hI1, ← hI2] at hL
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      sub_nonneg.mpr (normExpRank_kron_ge hA hd Q hs.1 hs.2 ht0 ht1)
  have hJb : (1 - δ) * J ≤ d * (ε / δ + δ) := by
    have h1 := mul_le_mul_of_nonneg_left hJint h1δ.le
    have h6 : (1 - δ) * (δ * ((1 - δ)⁻¹ * I1 - (1 - δ)⁻¹ * I2)) = δ * (I1 - I2) := by
      calc (1 - δ) * (δ * ((1 - δ)⁻¹ * I1 - (1 - δ)⁻¹ * I2))
          = δ * ((1 - δ) * (1 - δ)⁻¹) * (I1 - I2) := by ring
        _ = δ * (I1 - I2) := by rw [mul_inv_cancel₀ h1δ.ne', mul_one]
    have h4 := mul_le_mul_of_nonneg_left hL hδ.le
    have h5 := mul_nonneg hδ.le hε0
    have h2 : δ / d * ((1 - δ) * J) ≤ ε + δ * δ := by linarith
    have e1 : (1 - δ) * J = d / δ * (δ / d * ((1 - δ) * J)) := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm (d : ℝ) δ,
        div_self (mul_ne_zero hδ.ne' hdR.ne'), one_mul]
    have e2 : (d : ℝ) / δ * (ε + δ * δ) = d * (ε / δ + δ) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, add_div, mul_self_div_self]
    calc (1 - δ) * J = d / δ * (δ / d * ((1 - δ) * J)) := e1
      _ ≤ d / δ * (ε + δ * δ) := mul_le_mul_of_nonneg_left h2 (div_nonneg hdR.le hδ.le)
      _ = d * (ε / δ + δ) := e2
  obtain ⟨a, ha, hηa⟩ : ∃ a : ℝ, (1 - δ) * a = η ∧ η ≤ a :=
    ⟨η / (1 - δ), mul_div_cancel₀ η h1δ.ne',
      (le_div_iff₀ h1δ).mpr (by linarith [mul_pos hδ hη])⟩
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b : ℝ, (1 - δ) * b = 1 - η ∧ b ≤ 1 ∧ b ≤ 1 - η / 2 :=
    ⟨(1 - η) / (1 - δ), mul_div_cancel₀ _ h1δ.ne', (div_le_one₀ h1δ).mpr (by linarith),
      (div_le_iff₀ h1δ).mpr (by linarith [mul_pos hδ hη])⟩
  have hab : a ≤ b := le_of_mul_le_mul_left (by rw [ha, hb]; linarith) h1δ
  have hM : ∫ u in η..(1 - η), bernGainVar Q u t = (1 - δ) * ∫ s in a..b, bernGainVar Q
      ((1 - δ) * s) t := by
    have h := intervalIntegral.integral_comp_mul_left (fun u => bernGainVar Q u t) h1δ.ne'
      (a := a) (b := b)
    rw [ha, hb, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul]
  have hw0 : 0 < η * (η / 2) ^ (d - 1) := mul_pos hη (pow_pos (by linarith) _)
  have hwV : Continuous fun s => η * (η / 2) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
    continuous_const.mul hVs
  have hmid : ∫ s in a..b, η * (η / 2) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t ≤
      ∫ s in a..b, s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
    intervalIntegral.integral_mono_on hab (hint hwV a b) (hint hcV a b) fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hs1 : s ≤ 1 := by linarith [hs.2]
      have h3 : (η / 2) ^ (d - 1) ≤ (1 - s) ^ (d - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith [hs.2]) _
      have h4 : η * (η / 2) ^ (d - 1) ≤ s * (1 - s) ^ (d - 1) :=
        mul_le_mul (by linarith [hs.1]) h3 (pow_nonneg (by linarith) _) hs0
      exact mul_le_mul_of_nonneg_right h4
        (hV0 _ ⟨mul_nonneg h1δ.le hs0, by nlinarith [mul_nonneg hδ.le hs0]⟩)
  have hJsplit : ∫ s in a..b, s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t ≤ J := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hint hcV 0 a) (hint hcV a 1)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hint hcV a b) (hint hcV b 1)
    have n1 : 0 ≤ ∫ s in (0 : ℝ)..a, s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs =>
        hcV0 s ⟨hs.1, by linarith [hs.2]⟩
    have n2 : 0 ≤ ∫ s in b..1, s * (1 - s) ^ (d - 1) * bernGainVar Q ((1 - δ) * s) t :=
      intervalIntegral.integral_nonneg hb1 fun s hs => hcV0 s ⟨by linarith [hs.1], hs.2⟩
    rw [hJ]
    linarith
  have hwI : η * (η / 2) ^ (d - 1) * ∫ s in a..b, bernGainVar Q ((1 - δ) * s) t ≤ J := by
    rw [← intervalIntegral.integral_const_mul]
    exact hmid.trans hJsplit
  have hwM : η * (η / 2) ^ (d - 1) * ∫ u in η..(1 - η), bernGainVar Q u t ≤ d * (ε / δ + δ) := by
    rw [hM]
    calc η * (η / 2) ^ (d - 1) * ((1 - δ) * ∫ s in a..b, bernGainVar Q ((1 - δ) * s) t)
        = (1 - δ) * (η * (η / 2) ^ (d - 1) * ∫ s in a..b, bernGainVar Q ((1 - δ) * s) t) := by ring
      _ ≤ (1 - δ) * J := mul_le_mul_of_nonneg_left hwI h1δ.le
      _ ≤ d * (ε / δ + δ) := hJb
  have hw' : η * (η / 2) ^ (d - 1) = η ^ d / 2 ^ (d - 1) := by
    rw [div_pow, ← mul_div_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd.ne')]
  have hfin : ∫ u in η..(1 - η), bernGainVar Q u t ≤ d * 2 ^ (d - 1) / η ^ d * (ε / δ + δ) := by
    have e : (d : ℝ) * 2 ^ (d - 1) / η ^ d * (ε / δ + δ) =
        d * (ε / δ + δ) / (η * (η / 2) ^ (d - 1)) := by
      rw [hw', div_div_eq_mul_div]
      ring
    rw [e, le_div_iff₀ hw0]
    linarith
  have hP1 : ∫ u in (0 : ℝ)..η, bernGainVar Q u t ≤ η / 4 := by
    have h := intervalIntegral.integral_mono_on hη.le (hint hVc 0 η)
      (hint (continuous_const : Continuous fun _ : ℝ => (1 / 4 : ℝ)) 0 η)
      fun u hu => hV1 u ⟨hu.1, by linarith [hu.2]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  have hP3 : ∫ u in (1 - η)..1, bernGainVar Q u t ≤ η / 4 := by
    have h := intervalIntegral.integral_mono_on (by linarith) (hint hVc (1 - η) 1)
      (hint (continuous_const : Continuous fun _ : ℝ => (1 / 4 : ℝ)) (1 - η) 1)
      fun u hu => hV1 u ⟨by linarith [hu.1], hu.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hsA := intervalIntegral.integral_add_adjacent_intervals (hint hVc 0 η)
    (hint hVc η (1 - η))
  have hsB := intervalIntegral.integral_add_adjacent_intervals (hint hVc 0 (1 - η))
    (hint hVc (1 - η) 1)
  rw [← hε]
  linarith

end B0061
