module

public import B0139.Sofic.Kernel
public import B0139.Sofic.Amplify
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0139

open Finset Real Statements Filter Topology

universe u

section Permutation

variable {n : ℕ}

theorem kernelDistance_permuteCoords_le (hn : 0 < n) (α β : Equiv.Perm (Fin n)) :
    kernelDistance (deterministicKernel (permuteCoords α)) (deterministicKernel (permuteCoords β)) *
      n ≤ (univ.filter fun i => α i ≠ β i).card := by
  have h := mul_kernelDistance_le_permEntropy hn (isDoublyStochasticKernel_permuteCoords α)
    (isDoublyStochasticKernel_permuteCoords β) α β
  rw [kernelDeviation_permuteCoords, kernelDeviation_permuteCoords, zero_add, add_zero] at h
  have h2 := permEntropy_le α β
  have hl := log_pos one_lt_two
  rw [mul_comm]
  refine h.trans ?_
  rw [div_le_iff₀ hl]
  exact h2

theorem card_le_kernelDistance_permuteCoords (hn : 0 < n) (α β : Equiv.Perm (Fin n)) :
    ((univ.filter fun i => α i ≠ β i).card : ℝ) ≤
      3 * (n * kernelDistance (deterministicKernel (permuteCoords α))
        (deterministicKernel (permuteCoords β))) := by
  have h := permEntropy_le_mul_kernelDistance hn (isDoublyStochasticKernel_permuteCoords α)
    (isDoublyStochasticKernel_permuteCoords β) α β
  rw [kernelDeviation_permuteCoords, kernelDeviation_permuteCoords, sub_zero, sub_zero] at h
  have h2 := card_le_permEntropy α β
  have hl := log_pos one_lt_two
  rw [div_le_iff₀ hl] at h
  have h3 : ((univ.filter fun i => α i ≠ β i).card : ℝ) * log 2 ≤
      (3 * (n * kernelDistance (deterministicKernel (permuteCoords α))
        (deterministicKernel (permuteCoords β)))) * log 2 := by
    linarith
  exact le_of_mul_le_mul_right h3 hl

variable {Kg Kh Kgh : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ}

theorem card_ne_le_of_kernelDeviation (hn : 0 < n) (hg : IsDoublyStochasticKernel Kg)
    (hh : IsDoublyStochasticKernel Kh) (hgh : IsDoublyStochasticKernel Kgh)
    {a b c : Equiv.Perm (Fin n)} {ε t : ℝ} (hd : kernelDistance (kernelComp Kg Kh) Kgh ≤ ε)
    (ha : kernelDeviation Kg a ≤ t * n * log 2) (hb : kernelDeviation Kh b ≤ t * n * log 2)
    (hc : kernelDeviation Kgh c ≤ t * n * log 2) :
    ((univ.filter fun i => (a * b) i ≠ c i).card : ℝ) ≤ 3 * (ε + 3 * t) * n := by
  have hl := log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcomp := isDoublyStochasticKernel_kernelComp hg hh
  have h1 := permEntropy_le_mul_kernelDistance hn hcomp hgh (a * b) c
  have h2 := kernelDeviation_kernelComp_le hg hh a b
  have h3 := card_le_permEntropy (a * b) c
  rw [div_le_iff₀ hl] at h1
  have h4 : (n : ℝ) * kernelDistance (kernelComp Kg Kh) Kgh * log 2 ≤ n * ε * log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hn'.le) hl.le
  have h5 : ((univ.filter fun i => (a * b) i ≠ c i).card : ℝ) * log 2 ≤
      (3 * (ε + 3 * t) * n) * log 2 := by
    linarith
  exact le_of_mul_le_mul_right h5 hl

theorem le_card_ne_one_of_kernelDeviation (hn : 0 < n) (hg : IsDoublyStochasticKernel Kg)
    {a : Equiv.Perm (Fin n)} {c t : ℝ} (hd : c ≤ kernelDistance Kg (identityKernel n))
    (ha : kernelDeviation Kg a ≤ t * n * log 2) :
    (c - t) * n ≤ ((univ.filter fun i => a i ≠ i).card : ℝ) := by
  have hl := log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [identityKernel_eq] at hd
  have h1 := mul_kernelDistance_le_permEntropy hn hg (isDoublyStochasticKernel_permuteCoords 1)
    a 1
  rw [kernelDeviation_permuteCoords, add_zero, le_div_iff₀ hl] at h1
  have h2 : permEntropy a 1 ≤ ((univ.filter fun i => a i ≠ i).card : ℝ) * log 2 :=
    permEntropy_le a 1
  have h4 := mul_le_mul_of_nonneg_right hd (mul_nonneg hn'.le hl.le)
  have h3 : (c - t) * n * log 2 ≤ ((univ.filter fun i => a i ≠ i).card : ℝ) * log 2 := by
    linarith
  exact le_of_mul_le_mul_right h3 hl

end Permutation

theorem exists_pos_le {G : Type*} [Group G] (c : G → ℝ) (hc : ∀ g, g ≠ 1 → 0 < c g)
    (F : Finset G) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ g ∈ F, g ≠ 1 → c0 ≤ c g := by
  classical
  rcases (F.filter fun g => g ≠ 1).eq_empty_or_nonempty with hT | hT
  · refine ⟨1, one_pos, fun g hg hg1 => ?_⟩
    have h : g ∈ F.filter fun g => g ≠ 1 := mem_filter.mpr ⟨hg, hg1⟩
    rw [hT] at h
    simp at h
  · exact ⟨(F.filter fun g => g ≠ 1).inf' hT c,
      (lt_inf'_iff hT).mpr fun g hg => hc g (mem_filter.mp hg).2,
      fun g hg hg1 => inf'_le c (mem_filter.mpr ⟨hg, hg1⟩)⟩

variable {G : Type u} [Group G]

theorem kernels_of_isSofic (hG : B0062.Statements.IsSofic G) (F : Finset G) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
      (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
      (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
      ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0 := by
  obtain ⟨m, σ, hm, h1, hrel, hfix⟩ := hG F (min ε (1 / 4)) (lt_min hε (by norm_num))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m, fun g => deterministicKernel (permuteCoords (σ g)), hm,
    fun g => isDoublyStochasticKernel_permuteCoords _, ?_, ?_, ?_,
    fun g => meanMinVariationOfInformation_permuteCoords _⟩
  · show deterministicKernel (permuteCoords (σ 1)) = identityKernel m
    rw [h1, identityKernel_eq]
  · intro g hg h hh
    show kernelDistance (kernelComp (deterministicKernel (permuteCoords (σ g)))
      (deterministicKernel (permuteCoords (σ h)))) (deterministicKernel (permuteCoords (σ (g * h))))
        ≤ ε
    rw [kernelComp_permuteCoords]
    have hb := kernelDistance_permuteCoords_le hm (σ g * σ h) (σ (g * h))
    have hset : (univ.filter fun i => (σ g * σ h) i ≠ σ (g * h) i) =
        univ.filter fun x => σ (g * h) x ≠ σ g (σ h x) :=
      filter_congr fun i _ => by rw [Equiv.Perm.mul_apply, ne_comm]
    rw [hset] at hb
    have h4 := le_of_mul_le_mul_right (hb.trans (hrel g hg h hh)) hm'
    exact h4.trans (min_le_left _ _)
  · intro g hg hg1
    show 1 / 4 ≤ kernelDistance (deterministicKernel (permuteCoords (σ g))) (identityKernel m)
    rw [identityKernel_eq]
    have hb : ((univ.filter fun x => σ g x ≠ x).card : ℝ) ≤ 3 * (m * kernelDistance
        (deterministicKernel (permuteCoords (σ g))) (deterministicKernel (permuteCoords 1))) :=
      card_le_kernelDistance_permuteCoords hm (σ g) 1
    have hfx := hfix g hg hg1
    have hsplit : ((univ.filter fun x => σ g x = x).card : ℝ) +
        (univ.filter fun x => σ g x ≠ x).card = m := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun x => σ g x = x)
      rw [card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have hmin : min ε (1 / 4) * (m : ℝ) ≤ 1 / 4 * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le
    have h5 : 1 / 4 * (m : ℝ) ≤ kernelDistance (deterministicKernel (permuteCoords (σ g)))
        (deterministicKernel (permuteCoords 1)) * m := by
      linarith
    exact le_of_mul_le_mul_right h5 hm'

theorem isSofic_of_kernels (c : G → ℝ) (hc : ∀ g, g ≠ 1 → 0 < c g)
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
        (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
        (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
        ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n) :
    B0062.Statements.IsSofic G := by
  classical
  refine isSofic_of_models fun F0 => ?_
  obtain ⟨c0, hc0, hc0le⟩ := exists_pos_le c hc F0
  refine ⟨c0 / 2, by positivity, fun α hα => ?_⟩
  have hl := log_pos one_lt_two
  set ε : ℝ := min (α / 16851) (c0 / 3744)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  set F' := F0 ∪ (F0 ×ˢ F0).image (fun p => p.1 * p.2)
  obtain ⟨n, K, hn, hK, hK1, hrel, hsep, he⟩ := h F' ε hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let σ : G → Equiv.Perm (Fin n) := fun x =>
    if x = 1 then 1 else Classical.choose (exists_kernelDeviation_le (hK x))
  have hσ1 : σ 1 = 1 := by simp [σ]
  have hdev : ∀ x ∈ F', kernelDeviation (K x) (σ x) ≤ 1872 * ε * n * log 2 := by
    intro x hx
    by_cases hx1 : x = 1
    · rw [hx1, hσ1, hK1, identityKernel_eq, kernelDeviation_permuteCoords]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε.le) hn'.le) hl.le
    · have h1 := Classical.choose_spec (exists_kernelDeviation_le (hK x))
      have h2 := he x hx
      have h3 : kernelDeviation (K x) (σ x) =
          kernelDeviation (K x) (Classical.choose (exists_kernelDeviation_le (hK x))) := by
        simp only [σ, hx1, ↓reduceIte]
      rw [h3]
      calc _ ≤ 1872 * meanMinVariationOfInformation (kernelLaw (K x)) * log 2 := h1
        _ ≤ 1872 * (ε * n) * log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hl.le
        _ = 1872 * ε * n * log 2 := by ring
  have hF0 : ∀ g ∈ F0, g ∈ F' := fun g hg => mem_union_left _ hg
  have hF0F0 : ∀ g ∈ F0, ∀ h ∈ F0, g * h ∈ F' := fun g hg h hh =>
    mem_union_right _ (mem_image.mpr ⟨(g, h), mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  refine ⟨Fin n, inferInstance, inferInstance, σ, by simpa using hn, hσ1, ?_, ?_⟩
  · intro g hg h hh
    have hb := card_ne_le_of_kernelDeviation hn (hK g) (hK h) (hK (g * h))
      (hrel g (hF0 g hg) h (hF0 h hh)) (hdev g (hF0 g hg)) (hdev h (hF0 h hh))
      (hdev (g * h) (hF0F0 g hg h hh))
    have hset : (univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)) =
        univ.filter fun i => (σ g * σ h) i ≠ σ (g * h) i :=
      filter_congr fun i _ => by rw [Equiv.Perm.mul_apply, ne_comm]
    rw [Fintype.card_fin, hset]
    have h1 : ε ≤ α / 16851 := min_le_left _ _
    have h2 : 3 * (ε + 3 * (1872 * ε)) * (n : ℝ) ≤ α * n := by
      have : 3 * (ε + 3 * (1872 * ε)) ≤ α := by linarith
      exact mul_le_mul_of_nonneg_right this hn'.le
    exact hb.trans h2
  · intro g hg hg1
    have hb := le_card_ne_one_of_kernelDeviation hn (hK g) (hsep g (hF0 g hg) hg1)
      (hdev g (hF0 g hg))
    rw [Fintype.card_fin]
    refine le_trans ?_ hb
    have h1 := hc0le g hg hg1
    have h2 : ε ≤ c0 / 3744 := min_le_right _ _
    have : c0 / 2 ≤ c g - 1872 * ε := by linarith
    exact mul_le_mul_of_nonneg_right this hn'.le

def SoficIffDoublyStochasticKernels : Prop :=
  ∀ (G : Type u) [Group G],
    (B0062.Statements.IsSofic G ↔
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
          (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
          (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
          ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0) ∧
    (B0062.Statements.IsSofic G ↔
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
          (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
          (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
          ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n)

def SoficIffDoublyStochasticKernelSequences : Prop :=
  ∀ (G : Type u) [Group G] [Countable G],
    B0062.Statements.IsSofic G ↔
      ∃ (n : ℕ → ℕ) (K : (k : ℕ) → G → (Fin (n k) → Fin 2) → (Fin (n k) → Fin 2) → ℝ),
        (∀ k, 0 < n k) ∧ (∀ k g, IsDoublyStochasticKernel (K k g)) ∧
        (∀ k, K k 1 = identityKernel (n k)) ∧
        (∀ g h, Tendsto (fun k => kernelDistance (kernelComp (K k g) (K k h)) (K k (g * h)))
          atTop (𝓝 0)) ∧
        (∀ g, g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ kernelDistance (K k g)
          (identityKernel (n k))) ∧
        ∀ g, Tendsto (fun k => meanMinVariationOfInformation (kernelLaw (K k g)) / n k) atTop
          (𝓝 0)

def SoficIffDoublyStochasticKernelsGenerators : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G), Submonoid.closure (S : Set G) = ⊤ →
    (B0062.Statements.IsSofic G ↔
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
          (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
          (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
          ∀ s ∈ S, meanMinVariationOfInformation (kernelLaw (K s)) ≤ ε * n)

theorem soficIffDoublyStochasticKernels : SoficIffDoublyStochasticKernels.{u} := by
  intro G _
  have h23 : (∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
        (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
        (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
        ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0) →
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
          (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
          (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
          ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n := by
    intro h
    refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, K, hn, hK, hK1, hrel, hsep, he⟩ := h F ε hε
    exact ⟨n, K, hn, hK, hK1, hrel, hsep, fun g _ => by
      rw [he g]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)⟩
  refine ⟨⟨fun hG F ε hε => kernels_of_isSofic hG F ε hε, fun h => ?_⟩,
    ⟨fun hG => h23 fun F ε hε => kernels_of_isSofic hG F ε hε, ?_⟩⟩
  · obtain ⟨c, hc, h'⟩ := h23 h
    exact isSofic_of_kernels c hc h'
  · rintro ⟨c, hc, h'⟩
    exact isSofic_of_kernels c hc h'

theorem soficIffDoublyStochasticKernelSequences :
    SoficIffDoublyStochasticKernelSequences.{u} := by
  intro G _ _
  classical
  constructor
  · intro hG
    obtain ⟨ν, hν⟩ := exists_surjective_nat G
    have hmod := fun k : ℕ => kernels_of_isSofic hG ((range (k + 1)).image ν)
      (1 / ((k : ℝ) + 1)) (by positivity)
    choose n K hn hK hK1 hrel hsep he using hmod
    refine ⟨n, K, hn, hK, hK1, fun g h => ?_, fun g hg => ⟨1 / 4, by norm_num, ?_⟩,
      fun g => ?_⟩
    · obtain ⟨i, rfl⟩ := hν g
      obtain ⟨j, rfl⟩ := hν h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
      · exact Eventually.of_forall fun k => kernelDistance_nonneg
          (isDoublyStochasticKernel_kernelComp (hK k _) (hK k _)) (hK k _)
      · filter_upwards [eventually_ge_atTop (max i j)] with k hk
        exact hrel k _ (mem_image_of_mem ν (mem_range.mpr
          (Nat.lt_succ_of_le ((le_max_left i j).trans hk)))) _ (mem_image_of_mem ν
            (mem_range.mpr (Nat.lt_succ_of_le ((le_max_right i j).trans hk))))
    · obtain ⟨i, rfl⟩ := hν g
      filter_upwards [eventually_ge_atTop i] with k hk
      exact hsep k _ (mem_image_of_mem ν (mem_range.mpr (Nat.lt_succ_of_le hk))) hg
    · simp only [he, zero_div]
      exact tendsto_const_nhds
  · rintro ⟨n, K, hn, hK, hK1, hrel, hsep, he⟩
    choose! c hc hcev using hsep
    refine isSofic_of_kernels c hc fun F ε hε => ?_
    have h1 : ∀ᶠ k in atTop, ∀ g ∈ F, ∀ h ∈ F,
        kernelDistance (kernelComp (K k g) (K k h)) (K k (g * h)) ≤ ε := by
      rw [eventually_all_finset]
      intro g _
      rw [eventually_all_finset]
      intro h _
      exact ((tendsto_order.1 (hrel g h)).2 ε hε).mono fun k hk => hk.le
    have h2 : ∀ᶠ k in atTop, ∀ g ∈ F, g ≠ 1 →
        c g ≤ kernelDistance (K k g) (identityKernel (n k)) := by
      rw [eventually_all_finset]
      intro g _
      by_cases hg : g = 1
      · exact Eventually.of_forall fun k h => absurd hg h
      · exact (hcev g hg).mono fun k hk _ => hk
    have h3 : ∀ᶠ k in atTop, ∀ g ∈ F,
        meanMinVariationOfInformation (kernelLaw (K k g)) ≤ ε * n k := by
      rw [eventually_all_finset]
      intro g _
      filter_upwards [(tendsto_order.1 (he g)).2 ε hε] with k hk
      have hnk : (0 : ℝ) < n k := by exact_mod_cast hn k
      rw [div_lt_iff₀ hnk] at hk
      exact hk.le
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨n k, K k, hn k, hK k, hK1 k, hk1, hk2, hk3⟩

theorem kernelDeviation_list_prod {n : ℕ} (hn : 0 < n)
    (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) (hK : ∀ g, IsDoublyStochasticKernel (K g))
    (hK1 : K 1 = identityKernel n) (τ : G → Equiv.Perm (Fin n)) (F' S : Finset G) (ε t : ℝ)
    (hrel : ∀ g ∈ F', ∀ h ∈ F', kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε)
    (hSF : ∀ s ∈ S, s ∈ F') (hS : ∀ s ∈ S, kernelDeviation (K s) (τ s) ≤ t * n * log 2) :
    ∀ l : List G, (∀ s ∈ l, s ∈ S) → (∀ j ≤ l.length, (l.take j).prod ∈ F') →
      kernelDeviation (K l.prod) (l.map τ).prod ≤ l.length * (ε + t) * n * log 2 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [List.prod_nil, List.map_nil, List.prod_nil, hK1, identityKernel_eq,
      kernelDeviation_permuteCoords]
    simp
  | append_singleton l s ih =>
    intro hl hpre
    have hsS : s ∈ S := hl s (List.mem_append_right _ (List.mem_singleton_self s))
    have hlS : ∀ x ∈ l, x ∈ S := fun x hx => hl x (List.mem_append_left _ hx)
    have hpre' : ∀ j ≤ l.length, (l.take j).prod ∈ F' := by
      intro j hj
      have h := hpre j (by simp; omega)
      rwa [List.take_append_of_le_length hj] at h
    have hp : l.prod ∈ F' := by
      have h := hpre' l.length le_rfl
      rwa [List.take_of_length_le le_rfl] at h
    have ih' := ih hlS hpre'
    rw [List.prod_append, List.prod_singleton, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    have hcomp := isDoublyStochasticKernel_kernelComp (hK l.prod) (hK s)
    have h1 := kernelDeviation_le_mul_kernelDistance hn hcomp (hK (l.prod * s))
      ((l.map τ).prod * τ s)
    have h2 := kernelDeviation_kernelComp_le (hK l.prod) (hK s) (l.map τ).prod (τ s)
    have h3 := hrel _ hp s (hSF s hsS)
    have h4 := hS s hsS
    have hl2 := log_pos one_lt_two
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hl2] at h1
    have h5 : (n : ℝ) * kernelDistance (kernelComp (K l.prod) (K s)) (K (l.prod * s)) * log 2 ≤
        n * ε * log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hn'.le) hl2.le
    push_cast
    linarith

theorem soficIffDoublyStochasticKernelsGenerators :
    SoficIffDoublyStochasticKernelsGenerators.{u} := by
  intro G _ S hS
  classical
  constructor
  · intro hG
    refine ⟨fun _ => 1 / 4, fun _ _ => by norm_num, fun F ε hε => ?_⟩
    obtain ⟨n, K, hn, hK, hK1, hrel, hsep, he⟩ := kernels_of_isSofic hG F ε hε
    exact ⟨n, K, hn, hK, hK1, hrel, hsep, fun s _ => by
      rw [he s]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)⟩
  · rintro ⟨c, hc, h⟩
    refine isSofic_of_models fun F0 => ?_
    obtain ⟨c0, hc0, hc0le⟩ := exists_pos_le c hc F0
    have hw : ∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
      intro g
      have hg : g ∈ Submonoid.closure (S : Set G) := by
        rw [hS]
        exact Submonoid.mem_top g
      obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hg
      exact ⟨l, fun s hs => by simpa using hl s hs, hprod⟩
    choose w hwS hwp using hw
    set F'' := F0 ∪ (F0 ×ˢ F0).image (fun p => p.1 * p.2)
    set F' := S ∪ F''.biUnion
      (fun g => (range ((w g).length + 1)).image fun j => ((w g).take j).prod)
    set R := F''.sup fun g => (w g).length
    refine ⟨c0 / 2, by positivity, fun α hα => ?_⟩
    have hl := log_pos one_lt_two
    set t0 : ℝ := 1873 * ((R : ℝ) + 1) with ht0
    have ht0pos : 0 < t0 := by positivity
    set ε : ℝ := min (α / (3 * (1 + 3 * t0))) (c0 / (2 * t0))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨n, K, hn, hK, hK1, hrel, hsep, he⟩ := h F' ε hε
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let τ : G → Equiv.Perm (Fin n) := fun s => Classical.choose (exists_kernelDeviation_le (hK s))
    have hτ : ∀ s ∈ S, kernelDeviation (K s) (τ s) ≤ 1872 * ε * n * log 2 := by
      intro s hs
      have h1 := Classical.choose_spec (exists_kernelDeviation_le (hK s))
      have h2 := he s hs
      calc kernelDeviation (K s) (τ s) ≤
            1872 * meanMinVariationOfInformation (kernelLaw (K s)) * log 2 := h1
        _ ≤ 1872 * (ε * n) * log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hl.le
        _ = 1872 * ε * n * log 2 := by ring
    let σ : G → Equiv.Perm (Fin n) := fun g => if g = 1 then 1 else ((w g).map τ).prod
    have hσ1 : σ 1 = 1 := by simp [σ]
    have hpre : ∀ g ∈ F'', ∀ j ≤ (w g).length, ((w g).take j).prod ∈ F' := fun g hg j hj =>
      mem_union_right _ (mem_biUnion.mpr ⟨g, hg, mem_image.mpr
        ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩)
    have hF''F' : ∀ g ∈ F'', g ∈ F' := by
      intro g hg
      have h := hpre g hg (w g).length le_rfl
      rwa [List.take_of_length_le le_rfl, hwp g] at h
    have hdev : ∀ g ∈ F'', kernelDeviation (K g) (σ g) ≤ t0 * ε * n * log 2 := by
      intro g hg
      have hX : 0 ≤ ε * n * log 2 := mul_nonneg (mul_nonneg hε.le hn'.le) hl.le
      by_cases hg1 : g = 1
      · rw [hg1, hσ1, hK1, identityKernel_eq, kernelDeviation_permuteCoords]
        have : 0 ≤ t0 * (ε * n * log 2) := mul_nonneg ht0pos.le hX
        linarith
      · have h3 : kernelDeviation (K g) (σ g) = kernelDeviation (K g) ((w g).map τ).prod := by
          simp only [σ, hg1, ↓reduceIte]
        have h4 := kernelDeviation_list_prod hn K hK hK1 τ F' S ε (1872 * ε)
          hrel (fun s hs => mem_union_left _ hs) hτ (w g) (hwS g)
          (hpre g hg)
        rw [hwp g] at h4
        have hlen : ((w g).length : ℝ) ≤ R := by
          exact_mod_cast le_sup (f := fun g => (w g).length) hg
        have h6 := mul_le_mul_of_nonneg_right hlen hX
        rw [h3]
        refine h4.trans ?_
        rw [ht0]
        linarith
    have hF0 : ∀ g ∈ F0, g ∈ F'' := fun g hg => mem_union_left _ hg
    have hF0F0 : ∀ g ∈ F0, ∀ h ∈ F0, g * h ∈ F'' := fun g hg h hh =>
      mem_union_right _ (mem_image.mpr ⟨(g, h), mem_product.mpr ⟨hg, hh⟩, rfl⟩)
    refine ⟨Fin n, inferInstance, inferInstance, σ, by simpa using hn, hσ1, ?_, ?_⟩
    · intro g hg h hh
      have hb := card_ne_le_of_kernelDeviation hn (hK g) (hK h) (hK (g * h))
        (hrel g (hF''F' g (hF0 g hg)) h (hF''F' h (hF0 h hh))) (hdev g (hF0 g hg))
        (hdev h (hF0 h hh)) (hdev (g * h) (hF0F0 g hg h hh))
      have hset : (univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)) =
          univ.filter fun i => (σ g * σ h) i ≠ σ (g * h) i :=
        filter_congr fun i _ => by rw [Equiv.Perm.mul_apply, ne_comm]
      rw [Fintype.card_fin, hset]
      have h1 : ε ≤ α / (3 * (1 + 3 * t0)) := min_le_left _ _
      have h2 : 3 * (ε + 3 * (t0 * ε)) ≤ α := by
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_right h2 hn'.le)
    · intro g hg hg1
      have hb := le_card_ne_one_of_kernelDeviation hn (hK g)
        (hsep g (hF''F' g (hF0 g hg)) hg1) (hdev g (hF0 g hg))
      rw [Fintype.card_fin]
      refine le_trans ?_ hb
      have h1 := hc0le g hg hg1
      have h2 : ε ≤ c0 / (2 * t0) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have : c0 / 2 ≤ c g - t0 * ε := by linarith
      exact mul_le_mul_of_nonneg_right this hn'.le

end B0139
