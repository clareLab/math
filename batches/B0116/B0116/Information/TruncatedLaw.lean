module

public import B0116.Information.Countable
public import B0116.Words.EmpiricalEntropy
public import B0116.Embedding.ProductMeasure

@[expose] public section

namespace B0116

open MeasureTheory Finset Real Filter Topology

noncomputable section

def truncate (n k : ℕ) : Fin (n + 1) := ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

theorem sum_filter_snd {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (g : A × B → ℝ)
    (b : B) : ∑ r ∈ univ.filter (fun r => r.2 = b), g r = ∑ a, g (a, b) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp

theorem div_sub_min_div {J X Y l : ℝ} (hl : 0 < l) :
    J / l - min (X / l) (Y / l) = max (J - X) (J - Y) / l := by
  rcases le_total X Y with h | h
  · rw [min_eq_left (div_le_div_of_nonneg_right h hl.le), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (div_le_div_of_nonneg_right h hl.le), max_eq_right (by linarith)]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def truncPair (p q : Ω → ℕ) (n : ℕ) (ω : Ω) : Fin (n + 1) × Fin (n + 1) :=
  (truncate n (p ω), truncate n (q ω))

def truncLaw (p q : Ω → ℕ) (n : ℕ) (r : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  μ.real (truncPair p q n ⁻¹' {r})

variable {p q : Ω → ℕ} {n : ℕ}

theorem measurable_truncate_comp (hp : Measurable p) (n : ℕ) :
    Measurable fun ω => truncate n (p ω) :=
  (measurable_from_nat (f := truncate n)).comp hp

theorem measurable_truncPair (hp : Measurable p) (hq : Measurable q) (n : ℕ) :
    Measurable (truncPair p q n) :=
  (measurable_truncate_comp hp n).prodMk (measurable_truncate_comp hq n)

omit [IsProbabilityMeasure μ] in
theorem truncLaw_nonneg (r : Fin (n + 1) × Fin (n + 1)) : 0 ≤ truncLaw μ p q n r :=
  measureReal_nonneg

theorem sum_truncLaw (hp : Measurable p) (hq : Measurable q) :
    ∑ r, truncLaw μ p q n r = 1 :=
  sum_measureReal_fiber μ (measurable_truncPair hp hq n)

theorem sum_truncLaw_fst (hp : Measurable p) (hq : Measurable q) (a : Fin (n + 1)) :
    ∑ b, truncLaw μ p q n (a, b) = μ.real ((fun ω => truncate n (p ω)) ⁻¹' {a}) := by
  rw [← sum_filter_fst (fun r => truncLaw μ p q n r) a]
  unfold truncLaw
  rw [sum_measureReal_preimage_singleton _ fun r _ =>
    measurable_truncPair hp hq n (measurableSet_singleton r)]
  congr 1
  ext ω
  simp [truncPair]

theorem sum_truncLaw_snd (hp : Measurable p) (hq : Measurable q) (b : Fin (n + 1)) :
    ∑ a, truncLaw μ p q n (a, b) = μ.real ((fun ω => truncate n (q ω)) ⁻¹' {b}) := by
  rw [← sum_filter_snd (fun r => truncLaw μ p q n r) b]
  unfold truncLaw
  rw [sum_measureReal_preimage_singleton _ fun r _ =>
    measurable_truncPair hp hq n (measurableSet_singleton r)]
  congr 1
  ext ω
  simp [truncPair]

omit [IsProbabilityMeasure μ] in
theorem entropy_min_eq_sum_fin (p : Ω → ℕ) (n : ℕ) :
    entropy μ (fun ω => min (p ω) n) =
      (∑ a : Fin (n + 1), negMulLog (μ.real ((fun ω => truncate n (p ω)) ⁻¹' {a}))) /
        Real.log 2 := by
  rw [entropy_min_eq_sum, Finset.sum_range]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [truncate, Fin.ext_iff]

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_eq_tsum (p q : Ω → ℕ) :
    jointEntropy μ p q =
      (∑' r : ℕ × ℕ, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))) / Real.log 2 := by
  unfold jointEntropy
  rw [tsum_div_const]
  congr 1
  refine tsum_congr fun r => ?_
  congr 2
  ext ω
  simp [Prod.ext_iff]

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_min_eq_sum_nat (p q : Ω → ℕ) (n : ℕ) :
    jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) =
      (∑ r ∈ range (n + 1) ×ˢ range (n + 1),
        negMulLog (μ.real ((fun ω => (min (p ω) n, min (q ω) n)) ⁻¹' {r}))) / Real.log 2 := by
  rw [jointEntropy_eq_tsum, tsum_eq_sum]
  intro r hr
  have he : (fun ω => (min (p ω) n, min (q ω) n)) ⁻¹' {r} = ∅ := by
    ext ω
    simp only [mem_product, mem_range, not_and_or, not_lt] at hr
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    omega
  rw [he, measureReal_empty, negMulLog_zero]

omit [IsProbabilityMeasure μ] in
theorem jointEntropy_min_eq_sum (p q : Ω → ℕ) (n : ℕ) :
    jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) =
      (∑ r, negMulLog (truncLaw μ p q n r)) / Real.log 2 := by
  rw [jointEntropy_min_eq_sum_nat]
  congr 1
  simp only [sum_product, Finset.sum_range]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold truncLaw
  congr 2
  ext ω
  simp [truncPair, truncate, Prod.ext_iff, Fin.ext_iff]

theorem maxCondEntropy_min_eq (hp : Measurable p) (hq : Measurable q) (n : ℕ) :
    maxCondEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) =
      lawEntropyBits (truncLaw μ p q n) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hswap : ∑ r : Fin (n + 1) × Fin (n + 1), negMulLog (truncLaw μ p q n r.swap) =
      ∑ r, negMulLog (truncLaw μ p q n r) :=
    Equiv.sum_comp (Equiv.prodComm _ _) fun r => negMulLog (truncLaw μ p q n r)
  unfold maxCondEntropy lawEntropyBits
  rw [jointEntropy_min_eq_sum, entropy_min_eq_sum_fin, entropy_min_eq_sum_fin, condEntropy_eq,
    condEntropy_eq, hswap, div_sub_min_div hl]
  simp only [Prod.swap_prod_mk, sum_truncLaw_fst μ hp hq, sum_truncLaw_snd μ hp hq]

theorem jointEntropy_min_le_add (hp : Measurable p) (hq : Measurable q) (n : ℕ) :
    jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) ≤
      entropy μ (fun ω => min (p ω) n) + entropy μ (fun ω => min (q ω) n) := by
  rw [jointEntropy_min_eq_sum, entropy_min_eq_sum_fin, entropy_min_eq_sum_fin, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have h := condEntropy_le_entropy (truncLaw_nonneg μ (p := p) (q := q) (n := n))
    (sum_truncLaw μ hp hq).le
  rw [condEntropy_eq] at h
  unfold secondMarginal at h
  simp only [sum_truncLaw_fst μ hp hq, sum_truncLaw_snd μ hp hq] at h
  linarith

theorem measurable_pair (hp : Measurable p) (hq : Measurable q) :
    Measurable fun ω => (p ω, q ω) :=
  hp.prodMk hq

theorem summable_jointAtoms (hp : Measurable p) (hq : Measurable q) (hfp : FiniteEntropy μ p)
    (hfq : FiniteEntropy μ q) :
    Summable fun r : ℕ × ℕ => negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r})) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine summable_of_sum_le (c := (entropy μ p + entropy μ q) * Real.log 2)
    (fun r => negMulLog_nonneg measureReal_nonneg measureReal_le_one) fun u => ?_
  set m := u.sup (fun r => max r.1 r.2) + 1 with hm
  have hsub : u ⊆ range m ×ˢ range m := by
    intro r hr
    have h := le_sup (f := fun r : ℕ × ℕ => max r.1 r.2) hr
    simp only [mem_product, mem_range]
    omega
  have hsub2 : range m ×ˢ range m ⊆ range (m + 1) ×ˢ range (m + 1) :=
    product_subset_product (range_subset_range.2 (Nat.le_succ m))
      (range_subset_range.2 (Nat.le_succ m))
  have hnn : ∀ s : Set Ω, 0 ≤ negMulLog (μ.real s) :=
    fun s => negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hJ := jointEntropy_min_eq_sum_nat μ p q m
  rw [eq_div_iff hl.ne'] at hJ
  calc ∑ r ∈ u, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))
      ≤ ∑ r ∈ range m ×ˢ range m, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r})) :=
        sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hnn _
    _ = ∑ r ∈ range m ×ˢ range m,
          negMulLog (μ.real ((fun ω => (min (p ω) m, min (q ω) m)) ⁻¹' {r})) := by
        refine sum_congr rfl fun r hr => ?_
        simp only [mem_product, mem_range] at hr
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
        omega
    _ ≤ ∑ r ∈ range (m + 1) ×ˢ range (m + 1),
          negMulLog (μ.real ((fun ω => (min (p ω) m, min (q ω) m)) ⁻¹' {r})) :=
        sum_le_sum_of_subset_of_nonneg hsub2 fun r _ _ => hnn _
    _ = jointEntropy μ (fun ω => min (p ω) m) (fun ω => min (q ω) m) * Real.log 2 := hJ.symm
    _ ≤ (entropy μ (fun ω => min (p ω) m) + entropy μ (fun ω => min (q ω) m)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (jointEntropy_min_le_add μ hp hq m) hl.le
    _ ≤ (entropy μ p + entropy μ q) * Real.log 2 :=
        mul_le_mul_of_nonneg_right
          (add_le_add (entropy_min_le μ hp hfp m) (entropy_min_le μ hq hfq m)) hl.le

theorem jointEntropy_min_le (hp : Measurable p) (hq : Measurable q) (hfp : FiniteEntropy μ p)
    (hfq : FiniteEntropy μ q) (n : ℕ) :
    jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) ≤ jointEntropy μ p q := by
  rw [jointEntropy_min_eq_sum_nat, jointEntropy_eq_tsum]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have h := sum_negMulLog_comp_le μ (fun r : ℕ × ℕ => (min r.1 n, min r.2 n))
    (range (n + 1) ×ˢ range (n + 1)) (fun r => by simp only [mem_product, mem_range]; omega)
    (measurable_pair hp hq) (summable_jointAtoms μ hp hq hfp hfq)
  have e : ((fun r : ℕ × ℕ => (min r.1 n, min r.2 n)) ∘ fun ω => (p ω, q ω)) =
      fun ω => (min (p ω) n, min (q ω) n) := rfl
  rw [e] at h
  exact h

theorem sum_range_le_jointEntropy_min (p q : Ω → ℕ) (n : ℕ) :
    (∑ r ∈ range n ×ˢ range n, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))) /
        Real.log 2 ≤ jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n) := by
  rw [jointEntropy_min_eq_sum_nat]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hsub : range n ×ˢ range n ⊆ range (n + 1) ×ˢ range (n + 1) :=
    product_subset_product (range_subset_range.2 (Nat.le_succ n))
      (range_subset_range.2 (Nat.le_succ n))
  calc ∑ r ∈ range n ×ˢ range n, negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))
      = ∑ r ∈ range n ×ˢ range n,
          negMulLog (μ.real ((fun ω => (min (p ω) n, min (q ω) n)) ⁻¹' {r})) := by
        refine sum_congr rfl fun r hr => ?_
        simp only [mem_product, mem_range] at hr
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
        omega
    _ ≤ ∑ r ∈ range (n + 1) ×ˢ range (n + 1),
          negMulLog (μ.real ((fun ω => (min (p ω) n, min (q ω) n)) ⁻¹' {r})) :=
        sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
          negMulLog_nonneg measureReal_nonneg measureReal_le_one

theorem tendsto_jointEntropy_min (hp : Measurable p) (hq : Measurable q)
    (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q) :
    Tendsto (fun n => jointEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n)) atTop
      (𝓝 (jointEntropy μ p q)) := by
  have hs := summable_jointAtoms μ hp hq hfp hfq
  have htend : Tendsto (fun n : ℕ => range n ×ˢ range n) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun a b hab => product_subset_product (range_subset_range.2 hab)
        (range_subset_range.2 hab))
      fun r => ⟨max r.1 r.2 + 1, by simp only [mem_product, mem_range]; omega⟩
  have hlow : Tendsto (fun n => (∑ r ∈ range n ×ˢ range n,
      negMulLog (μ.real ((fun ω => (p ω, q ω)) ⁻¹' {r}))) / Real.log 2) atTop
      (𝓝 (jointEntropy μ p q)) := by
    rw [jointEntropy_eq_tsum]
    exact (hs.hasSum.comp htend).div_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => sum_range_le_jointEntropy_min μ p q n)
    fun n => jointEntropy_min_le μ hp hq hfp hfq n

theorem tendsto_maxCondEntropy_min (hp : Measurable p) (hq : Measurable q)
    (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q) :
    Tendsto (fun n => maxCondEntropy μ (fun ω => min (p ω) n) (fun ω => min (q ω) n)) atTop
      (𝓝 (maxCondEntropy μ p q)) :=
  (tendsto_jointEntropy_min μ hp hq hfp hfq).sub
    ((tendsto_entropy_min μ hp hfp).min (tendsto_entropy_min μ hq hfq))

theorem condEntropy_truncLaw_add_le (hp : Measurable p) (hq : Measurable q)
    (hfp : FiniteEntropy μ p) (hfq : FiniteEntropy μ q) (n : ℕ) :
    (condEntropy (truncLaw μ p q n) + condEntropy fun r => truncLaw μ p q n r.swap) /
        Real.log 2 ≤ entropy μ p + entropy μ q := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := condEntropy_le_entropy (truncLaw_nonneg μ (p := p) (q := q) (n := n))
    (sum_truncLaw μ hp hq).le
  have h2 := condEntropy_le_entropy (ν := fun r : Fin (n + 1) × Fin (n + 1) =>
    truncLaw μ p q n r.swap) (fun r => truncLaw_nonneg μ r.swap)
    (le_of_eq ((Equiv.sum_comp (Equiv.prodComm _ _) (truncLaw μ p q n)).trans
      (sum_truncLaw μ hp hq)))
  unfold secondMarginal at h1 h2
  simp only [Prod.swap_prod_mk, sum_truncLaw_fst μ hp hq, sum_truncLaw_snd μ hp hq] at h1 h2
  have e1 := entropy_min_eq_sum_fin μ p n
  have e2 := entropy_min_eq_sum_fin μ q n
  rw [eq_div_iff hl.ne'] at e1 e2
  have h3 := entropy_min_le μ hp hfp n
  have h4 := entropy_min_le μ hq hfq n
  rw [div_le_iff₀ hl]
  nlinarith

theorem condEntropy_truncLaw_min_le (hp : Measurable p) (hfp : FiniteEntropy μ p) {k : ℕ}
    (hkn : k ≤ n) :
    (condEntropy (truncLaw μ p (fun ω => min (p ω) k) n) +
        condEntropy fun r => truncLaw μ p (fun ω => min (p ω) k) n r.swap) / Real.log 2 ≤
      entropy μ p - entropy μ (fun ω => min (p ω) k) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : Measurable fun ω => min (p ω) k := (measurable_from_nat (f := fun a => min a k)).comp hp
  set ν := truncLaw μ p (fun ω => min (p ω) k) n with hν
  have hgraph : ∀ a b, b ≠ truncate n (min a.val k) → ν (a, b) = 0 := by
    intro a b hb
    have he : truncPair p (fun ω => min (p ω) k) n ⁻¹' {(a, b)} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, truncPair, Prod.ext_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro ha hb'
      apply hb
      rw [← hb', ← ha]
      simp only [truncate, Fin.ext_iff]
      omega
    rw [hν, truncLaw, he, measureReal_empty]
  have h0 : condEntropy ν = 0 := condEntropy_eq_zero_of_graph _ hgraph
  have hJ := condEntropy_eq ν
  rw [h0] at hJ
  have hs : ∑ r : Fin (n + 1) × Fin (n + 1), negMulLog (ν r.swap) = ∑ r, negMulLog (ν r) :=
    Equiv.sum_comp (Equiv.prodComm _ _) fun r => negMulLog (ν r)
  have hswap := condEntropy_eq fun r : Fin (n + 1) × Fin (n + 1) => ν r.swap
  simp only [Prod.swap_prod_mk] at hswap
  rw [hs] at hswap
  simp only [hν, sum_truncLaw_fst μ hp hq, sum_truncLaw_snd μ hp hq] at hJ hswap
  have e1 := entropy_min_eq_sum_fin μ p n
  have e2 := entropy_min_eq_sum_fin μ (fun ω => min (p ω) k) n
  have hqn : (fun ω => min (min (p ω) k) n) = fun ω => min (p ω) k :=
    funext fun ω => by omega
  rw [hqn] at e2
  rw [eq_div_iff hl.ne'] at e1 e2
  have h3 := entropy_min_le μ hp hfp n
  rw [h0, zero_add, hswap, div_le_iff₀ hl]
  nlinarith

end

end B0116
