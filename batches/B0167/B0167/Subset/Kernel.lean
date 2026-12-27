module

public import B0167.Subset.Radius
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ} {v : Fin n → Pt n}

theorem exists_centres (r : Fin n → ℝ) (S : Finset (Fin n)) :
    ∃ Z ⊆ S, (∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → 3 * max (r u) (r w) < ‖v u - v w‖) ∧
      ∀ x ∈ S, x ∉ Z → ∃ c ∈ Z, ‖v x - v c‖ ≤ 3 * r x ∧ r c ≤ r x := by
  induction S using Finset.induction_on_max_value r with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert a S haS hmax ih =>
    obtain ⟨Z, hZS, hZ1, hZ2⟩ := ih
    by_cases hc : ∃ c ∈ Z, ‖v a - v c‖ ≤ 3 * r a
    · obtain ⟨c, hcZ, hca⟩ := hc
      refine ⟨Z, hZS.trans (subset_insert a S), hZ1, fun x hx hxZ => ?_⟩
      rcases mem_insert.1 hx with rfl | hxS
      · exact ⟨c, hcZ, hca, hmax c (hZS hcZ)⟩
      · exact hZ2 x hxS hxZ
    push Not at hc
    refine ⟨insert a Z, insert_subset_insert a hZS, fun u hu w hw huw => ?_, fun x hx hxZ => ?_⟩
    · rcases mem_insert.1 hu with rfl | huZ <;> rcases mem_insert.1 hw with rfl | hwZ
      · exact absurd rfl huw
      · rw [max_eq_left (hmax w (hZS hwZ))]
        exact hc w hwZ
      · rw [max_eq_right (hmax u (hZS huZ)), norm_sub_rev]
        exact hc u huZ
      · exact hZ1 u huZ w hwZ huw
    · rcases mem_insert.1 hx with rfl | hxS
      · exact absurd (mem_insert_self _ _) hxZ
      · obtain ⟨c, hcZ, h1, h2⟩ := hZ2 x hxS (fun h => hxZ (mem_insert_of_mem h))
        exact ⟨c, mem_insert_of_mem hcZ, h1, h2⟩

theorem exists_cluster_map {K : ℕ} (_hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) :
    ∃ cl : Fin n → Fin n, (∀ x, K ≤ (univ.filter fun y => cl y = cl x).card) ∧
      ∀ x, ‖v x - v (cl x)‖ ≤ 3 * radius v K x := by
  classical
  set r := radius v K with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => radius_nonneg K x
  obtain ⟨Z, -, hZ1, hZ2⟩ := exists_centres (v := v) r univ
  have hR : ∀ c, ∃ R ⊆ univ.filter (fun z => ‖v c - v z‖ ≤ r c), R.card = K := fun c =>
    Finset.exists_subset_card_eq (le_ballCount_radius hK hn c)
  choose R hRsub hRcard using hR
  have hRdist : ∀ c, ∀ z ∈ R c, ‖v c - v z‖ ≤ r c := fun c z hz => (mem_filter.1 (hRsub c hz)).2
  have hdisj : ∀ u ∈ Z, ∀ w ∈ Z, ∀ z, z ∈ R u → z ∈ R w → u = w := by
    intro u hu w hw z hzu hzw
    by_contra huw
    have h1 := hZ1 u hu w hw huw
    have h2 : ‖v u - v w‖ ≤ r u + r w := by
      calc ‖v u - v w‖ ≤ ‖v u - v z‖ + ‖v z - v w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r u + r w := by
          rw [norm_sub_rev (v z)]
          exact add_le_add (hRdist u z hzu) (hRdist w z hzw)
    have h3 : r u + r w ≤ 2 * max (r u) (r w) := by
      linarith [le_max_left (r u) (r w), le_max_right (r u) (r w)]
    have h4 : 0 ≤ max (r u) (r w) := (hr0 u).trans (le_max_left _ _)
    linarith
  have hassign : ∀ x, x ∉ Z → ∃ c ∈ Z, ‖v x - v c‖ ≤ 3 * r x ∧ r c ≤ r x := fun x hx =>
    hZ2 x (mem_univ x) hx
  choose! a haZ hadist hara using hassign
  let cl : Fin n → Fin n := fun x =>
    if h : ∃ c ∈ Z, x ∈ R c then h.choose else if x ∈ Z then x else a x
  have hclZ : ∀ x, cl x ∈ Z := fun x => by
    simp only [cl]
    split_ifs with h h'
    · exact h.choose_spec.1
    · exact h'
    · exact haZ x h'
  have hclR : ∀ c ∈ Z, ∀ z ∈ R c, cl z = c := fun c hc z hz => by
    have h : ∃ c ∈ Z, z ∈ R c := ⟨c, hc, hz⟩
    simp only [cl, dite_eq_left h]
    exact hdisj _ h.choose_spec.1 c hc z h.choose_spec.2 hz
  refine ⟨cl, fun x => ?_, fun x => ?_⟩
  · have hsub : R (cl x) ⊆ univ.filter fun y => cl y = cl x := fun z hz =>
      mem_filter.2 ⟨mem_univ _, hclR (cl x) (hclZ x) z hz⟩
    rw [← hRcard (cl x)]
    exact Finset.card_le_card hsub
  · by_cases h : ∃ c ∈ Z, x ∈ R c
    · set c := cl x with hcdef
      have hcZ : c ∈ Z := hclZ x
      have hxc : x ∈ R c := by
        have e : cl x = h.choose := by simp only [cl, dite_eq_left h]
        rw [hcdef, e]
        exact h.choose_spec.2
      have hd : ‖v x - v c‖ ≤ r c := by rw [norm_sub_rev]; exact hRdist c x hxc
      by_cases hrc : r c ≤ 3 * r x
      · exact hd.trans hrc
      push Not at hrc
      exfalso
      have hrcpos : 0 < r c := lt_of_le_of_lt (by linarith [hr0 x]) hrc
      by_cases hxZ : x ∈ Z
      · by_cases hxc' : x = c
        · rw [hxc'] at hrc
          linarith
        · have h1 := hZ1 x hxZ c hcZ hxc'
          have h2 : r c ≤ max (r x) (r c) := le_max_right _ _
          linarith
      · by_cases hac : a x = c
        · rw [← hac] at hrc
          have := hara x hxZ
          linarith [hr0 x]
        · have h1 := hZ1 (a x) (haZ x hxZ) c hcZ hac
          have h2 : ‖v (a x) - v c‖ ≤ 3 * r x + r c := by
            calc ‖v (a x) - v c‖ ≤ ‖v (a x) - v x‖ + ‖v x - v c‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ 3 * r x + r c := by
                rw [norm_sub_rev]
                exact add_le_add (hadist x hxZ) hd
          have h3 : r c ≤ max (r (a x)) (r c) := le_max_right _ _
          linarith
    · by_cases hxZ : x ∈ Z
      · have e : cl x = x := by simp only [cl, dite_eq_right h, ite_eq_left hxZ]
        rw [e, sub_self, norm_zero]
        linarith [hr0 x]
      · have e : cl x = a x := by simp only [cl, dite_eq_right h, ite_eq_right hxZ]
        rw [e]
        exact hadist x hxZ

def clusterKernel (cl : Fin n → Fin n) (x y : Fin n) : ℝ :=
  if cl x = cl y then ((univ.filter fun z => cl z = cl x).card : ℝ)⁻¹ else 0

theorem clusterKernel_symm (cl : Fin n → Fin n) (x y : Fin n) :
    clusterKernel cl x y = clusterKernel cl y x := by
  unfold clusterKernel
  by_cases h : cl x = cl y
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem clusterKernel_nonneg (cl : Fin n → Fin n) (x y : Fin n) : 0 ≤ clusterKernel cl x y := by
  unfold clusterKernel
  split_ifs
  · positivity
  · exact le_rfl

theorem sum_clusterKernel (cl : Fin n → Fin n) (x : Fin n) : ∑ y, clusterKernel cl x y = 1 := by
  unfold clusterKernel
  rw [← Finset.sum_filter]
  have e : (univ.filter fun y => cl x = cl y) = univ.filter fun z => cl z = cl x := by
    ext z
    simp [eq_comm]
  rw [e, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (univ.filter fun z => cl z = cl x).card := by
    have h1 : 0 < (univ.filter fun z => cl z = cl x).card :=
      Finset.card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast h1
  exact mul_inv_cancel₀ hpos.ne'

theorem clusterKernel_le {cl : Fin n → Fin n} {K : ℕ} (hK1 : 1 ≤ K)
    (h : ∀ x, K ≤ (univ.filter fun y => cl y = cl x).card) (x y : Fin n) :
    clusterKernel cl x y ≤ (K : ℝ)⁻¹ := by
  unfold clusterKernel
  split_ifs
  · have hK : (0 : ℝ) < K := by exact_mod_cast hK1
    exact inv_anti₀ hK (by exact_mod_cast h x)
  · exact inv_nonneg.2 (Nat.cast_nonneg K)

theorem sum_clusterKernel_mul_le {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) :
    ∃ cl : Fin n → Fin n, (∀ x, K ≤ (univ.filter fun y => cl y = cl x).card) ∧
      ∑ x, ∑ y, clusterKernel cl x y * ‖v x - v y‖ ^ 2 ≤ 36 * ∑ x, radius v K x ^ 2 := by
  obtain ⟨cl, hcl1, hcl2⟩ := exists_cluster_map (v := v) hK1 hK hn
  refine ⟨cl, hcl1, ?_⟩
  have hpt : ∀ x y, clusterKernel cl x y * ‖v x - v y‖ ^ 2 ≤
      clusterKernel cl x y * (18 * (radius v K x ^ 2 + radius v K y ^ 2)) := fun x y => by
    by_cases h : cl x = cl y
    · refine mul_le_mul_of_nonneg_left ?_ (clusterKernel_nonneg cl x y)
      have h1 : ‖v x - v y‖ ≤ 3 * radius v K x + 3 * radius v K y := by
        calc ‖v x - v y‖ ≤ ‖v x - v (cl x)‖ + ‖v (cl x) - v y‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 3 * radius v K x + 3 * radius v K y := by
            have hy : ‖v (cl x) - v y‖ ≤ 3 * radius v K y := by
              rw [h, norm_sub_rev]
              exact hcl2 y
            exact add_le_add (hcl2 x) hy
      have h0 := radius_nonneg (v := v) K x
      have h0' := radius_nonneg (v := v) K y
      have h2 : ‖v x - v y‖ ^ 2 ≤ (3 * radius v K x + 3 * radius v K y) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (radius v K x - radius v K y)]
    · have : clusterKernel cl x y = 0 := by
        unfold clusterKernel
        rw [ite_eq_right h]
      rw [this, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y).trans (le_of_eq ?_)
  have hA : ∑ x, ∑ y, clusterKernel cl x y * radius v K x ^ 2 = ∑ x, radius v K x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, sum_clusterKernel, one_mul]
  have hB : ∑ x, ∑ y, clusterKernel cl x y * radius v K y ^ 2 = ∑ x, radius v K x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have : ∑ x, clusterKernel cl x y = 1 := by
      simp_rw [clusterKernel_symm cl _ y]
      exact sum_clusterKernel cl y
    rw [this, one_mul]
  have e : ∀ x y, clusterKernel cl x y * (18 * (radius v K x ^ 2 + radius v K y ^ 2)) =
      18 * (clusterKernel cl x y * radius v K x ^ 2) +
        18 * (clusterKernel cl x y * radius v K y ^ 2) := fun x y => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB]
  ring

end

end B0167
