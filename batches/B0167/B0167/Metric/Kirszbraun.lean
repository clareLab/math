module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace B0167

open Finset Filter Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} [Fintype ι]

theorem sum_smul_sub_eq {I : Type} (s : Finset I) (θ : I → ℝ) (hθ : ∑ i ∈ s, θ i = 1)
    {F : Type} [AddCommGroup F] [Module ℝ F] (p : I → F) (c : F) :
    ∑ i ∈ s, θ i • (p i - c) = ∑ i ∈ s, θ i • p i - c := by
  rw [Finset.sum_congr rfl fun i _ => smul_sub (θ i) (p i) c, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hθ, one_smul]

theorem norm_sq_sum_smul {I : Type} (s : Finset I) (θ : I → ℝ) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : I → F) :
    ‖∑ i ∈ s, θ i • v i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, θ i * θ j * inner ℝ (v i) (v j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem exists_norm_sub_le {I : Type} [Fintype I] [Nonempty I] (x : I → E)
    (y : I → EuclideanSpace ℝ ι) (hxy : ∀ i j, ‖y i - y j‖ ≤ ‖x i - x j‖) (x₀ : E)
    (hr : ∀ i, 0 < ‖x₀ - x i‖) :
    ∃ y₀ : EuclideanSpace ℝ ι, ∀ i, ‖y₀ - y i‖ ^ 2 ≤ ‖x₀ - x i‖ ^ 2 := by
  set r : I → ℝ := fun i => ‖x₀ - x i‖ with hrdef
  have hr2 : ∀ i, 0 < r i ^ 2 := fun i => pow_pos (hr i) 2
  have hne : (univ : Finset I).Nonempty := univ_nonempty
  let φ : EuclideanSpace ℝ ι → ℝ := fun z => univ.sup' hne (fun i => ‖z - y i‖ ^ 2 / r i ^ 2)
  have hφc : Continuous φ :=
    Continuous.finset_sup'_apply hne fun i _ =>
      ((continuous_id.sub continuous_const).norm.pow 2).div_const _
  have hle : ∀ z i, ‖z - y i‖ ^ 2 / r i ^ 2 ≤ φ z := fun z i =>
    Finset.le_sup' (fun i => ‖z - y i‖ ^ 2 / r i ^ 2) (mem_univ i)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  obtain ⟨ys, hys⟩ : ∃ ys, ∀ z, φ ys ≤ φ z := by
    refine hφc.exists_forall_le' (y i₀) ?_
    have hc0 : 0 ≤ φ (y i₀) := (div_nonneg (sq_nonneg _) (hr2 i₀).le).trans (hle (y i₀) i₀)
    refine Filter.mem_of_superset
      (isCompact_closedBall (y i₀) (r i₀ * (φ (y i₀) + 1))).compl_mem_cocompact fun z hz => ?_
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hz
    have h1 := hle z i₀
    show φ (y i₀) ≤ φ z
    refine le_trans ?_ h1
    rw [le_div_iff₀ (hr2 i₀)]
    have h2 : (r i₀ * (φ (y i₀) + 1)) ^ 2 ≤ ‖z - y i₀‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (hr i₀).le (by linarith)) hz.le 2
    have h3 : φ (y i₀) * r i₀ ^ 2 ≤ (r i₀ * (φ (y i₀) + 1)) ^ 2 := by
      nlinarith [hr2 i₀, sq_nonneg (φ (y i₀))]
    linarith
  set l2 := φ ys with hl2
  by_cases hl : l2 ≤ 1
  · refine ⟨ys, fun i => ?_⟩
    have h1 := hle ys i
    rw [div_le_iff₀ (hr2 i)] at h1
    have : l2 * r i ^ 2 ≤ r i ^ 2 := by nlinarith [hr2 i]
    linarith
  push Not at hl
  exfalso
  set A := univ.filter (fun i => ‖ys - y i‖ ^ 2 / r i ^ 2 = l2) with hAdef
  have hA : A.Nonempty := by
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖ys - y i‖ ^ 2 / r i ^ 2)
    exact ⟨i, mem_filter.2 ⟨mem_univ _, e.symm⟩⟩
  have hAeq : ∀ i ∈ A, ‖ys - y i‖ ^ 2 = l2 * r i ^ 2 := fun i hi => by
    have := (mem_filter.1 hi).2
    rw [div_eq_iff (hr2 i).ne'] at this
    exact this
  set s : Finset (EuclideanSpace ℝ ι) := A.image y with hs
  have hys_mem : ys ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ ι)) := by
    by_contra hyC
    set C := convexHull ℝ (s : Set (EuclideanSpace ℝ ι)) with hC
    have hCc : IsCompact C := Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.finite_toSet
    have hCconv : Convex ℝ C := convex_convexHull ℝ _
    obtain ⟨i₁, hi₁⟩ := hA
    have hCne : C.Nonempty :=
      ⟨y i₁, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem y hi₁))⟩
    obtain ⟨z, hzC, hz⟩ := exists_norm_eq_iInf_of_complete_convex hCne hCc.isComplete hCconv ys
    have hvar := (norm_eq_iInf_iff_real_inner_le_zero hCconv hzC).1 hz
    set d := ys - z with hd
    have hdne : d ≠ 0 := by
      intro h0
      apply hyC
      have : ys = z := sub_eq_zero.1 h0
      rw [this]
      exact hzC
    have hd2 : 0 < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hdne) 2
    have hact : ∀ i ∈ A, ‖d‖ ^ 2 ≤ inner ℝ (ys - y i) d := fun i hi => by
      have hm : y i ∈ C := subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem y hi))
      have h1 := hvar (y i) hm
      have e : ys - y i = d + (z - y i) := by rw [hd]; abel
      have e2 : inner ℝ (z - y i) d = -inner ℝ d (y i - z) := by
        rw [← neg_sub, inner_neg_left, real_inner_comm]
      rw [e, inner_add_left, real_inner_self_eq_norm_sq, e2]
      linarith
    let yt : ℝ → EuclideanSpace ℝ ι := fun t => ys - t • d
    have hexp : ∀ t i, ‖yt t - y i‖ ^ 2 =
        ‖ys - y i‖ ^ 2 - 2 * t * inner ℝ (ys - y i) d + t ^ 2 * ‖d‖ ^ 2 := fun t i => by
      have e : yt t - y i = (ys - y i) - t • d := by
        simp only [yt]
        abel
      rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖yt t - y i‖ ^ 2 / r i ^ 2 < l2 := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i ∈ A
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
        rw [div_lt_iff₀ (hr2 i), hexp, hAeq i hi]
        have h1 := hact i hi
        have h2 : 0 < t * (2 - t) * ‖d‖ ^ 2 :=
          mul_pos (mul_pos ht.1 (by linarith [ht.2])) hd2
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith [ht.1] : (0 : ℝ) ≤ 2 * t)]
      · have hlt : ‖ys - y i‖ ^ 2 / r i ^ 2 < l2 :=
          lt_of_le_of_ne (hle ys i) fun e => hi (mem_filter.2 ⟨mem_univ _, e⟩)
        have hcont : Continuous fun t : ℝ => ‖yt t - y i‖ ^ 2 / r i ^ 2 := by
          simp only [yt]
          fun_prop
        have h0 : (fun t : ℝ => ‖yt t - y i‖ ^ 2 / r i ^ 2) 0 < l2 := by
          simpa [yt] using hlt
        exact (hcont.continuousAt.eventually_lt continuousAt_const h0).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨t, ht⟩ := hev.exists
    have : φ (yt t) < l2 := (Finset.sup'_lt_iff hne).2 fun i _ => ht i
    linarith [hys (yt t)]
  obtain ⟨θ, hθ0, hθ1, hθs⟩ := Finset.mem_convexHull'.1 hys_mem
  have hidx : ∀ p ∈ s, ∃ i ∈ A, y i = p := fun p hp => Finset.mem_image.1 hp
  choose! idx hidxA hidxy using hidx
  set R : EuclideanSpace ℝ ι → ℝ := fun p => r (idx p) with hR
  set u : EuclideanSpace ℝ ι → E := fun p => x (idx p) - x₀ with hu
  have hact' : ∀ p ∈ s, ‖p - ys‖ ^ 2 = l2 * R p ^ 2 := fun p hp => by
    have h1 := hAeq _ (hidxA p hp)
    rw [hidxy p hp] at h1
    rw [norm_sub_rev]
    exact h1
  have hRu : ∀ p, ‖u p‖ = R p := fun p => by
    simp only [hu, hR, hrdef]
    rw [norm_sub_rev]
  have hpq : ∀ p ∈ s, ∀ q ∈ s, ‖(p - ys) - (q - ys)‖ ^ 2 ≤ ‖u p - u q‖ ^ 2 :=
    fun p hp q hq => by
      have e1 : (p - ys) - (q - ys) = y (idx p) - y (idx q) := by
        rw [hidxy p hp, hidxy q hq]
        abel
      have e2 : u p - u q = x (idx p) - x (idx q) := by
        simp only [hu]
        abel
      rw [e1, e2]
      exact pow_le_pow_left₀ (norm_nonneg _) (hxy _ _) 2
  have hzero : ∑ p ∈ s, θ p • (p - ys) = 0 := by
    rw [sum_smul_sub_eq s θ hθ1, hθs, sub_self]
  have h0 : ∑ p ∈ s, ∑ q ∈ s, θ p * θ q * inner ℝ (p - ys) (q - ys) = 0 := by
    rw [← norm_sq_sum_smul, hzero, norm_zero]
    ring
  have hin : ∀ p ∈ s, ∀ q ∈ s, θ p * θ q * ((l2 - 1) * (R p ^ 2 + R q ^ 2) / 2 +
      inner ℝ (u p) (u q)) ≤ θ p * θ q * inner ℝ (p - ys) (q - ys) := fun p hp q hq => by
    have e1 := norm_sub_sq_real (p - ys) (q - ys)
    have e2 := norm_sub_sq_real (u p) (u q)
    rw [hact' p hp, hact' q hq] at e1
    rw [hRu, hRu] at e2
    have h3 := hpq p hp q hq
    have h4 : (l2 - 1) * (R p ^ 2 + R q ^ 2) / 2 + inner ℝ (u p) (u q) ≤
        inner ℝ (p - ys) (q - ys) := by linarith
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (hθ0 p hp) (hθ0 q hq))
  have hsum := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hin p hp q hq
  rw [h0] at hsum
  set S := ∑ p ∈ s, θ p * R p ^ 2 with hSdef
  have hsplit : ∑ p ∈ s, ∑ q ∈ s, θ p * θ q * ((l2 - 1) * (R p ^ 2 + R q ^ 2) / 2 +
      inner ℝ (u p) (u q)) = (l2 - 1) * S + ‖∑ p ∈ s, θ p • u p‖ ^ 2 := by
    rw [norm_sq_sum_smul]
    have e : ∀ p, ∑ q ∈ s, θ p * θ q * ((l2 - 1) * (R p ^ 2 + R q ^ 2) / 2 +
        inner ℝ (u p) (u q)) = (l2 - 1) / 2 * (θ p * R p ^ 2 + θ p * S) +
          ∑ q ∈ s, θ p * θ q * inner ℝ (u p) (u q) := fun p => by
      have e1 : ∀ q, θ p * θ q * ((l2 - 1) * (R p ^ 2 + R q ^ 2) / 2 + inner ℝ (u p) (u q)) =
          (l2 - 1) / 2 * (θ p * R p ^ 2 * θ q + θ p * (θ q * R q ^ 2)) +
            θ p * θ q * inner ℝ (u p) (u q) := fun q => by ring
      rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hθ1, mul_one]
    rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, hθ1]
    ring
  rw [hsplit] at hsum
  have hSpos : 0 < S := by
    obtain ⟨p, hp, hθp⟩ : ∃ p ∈ s, 0 < θ p := by
      by_contra hcon
      push Not at hcon
      have : ∑ p ∈ s, θ p = 0 :=
        Finset.sum_eq_zero fun p hp => le_antisymm (hcon p hp) (hθ0 p hp)
      linarith
    have hRp : 0 < R p ^ 2 := hr2 (idx p)
    have h1 : θ p * R p ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun p => θ p * R p ^ 2)
        (fun q hq => mul_nonneg (hθ0 q hq) (hr2 (idx q)).le) hp
    nlinarith
  have hn2 := sq_nonneg ‖∑ p ∈ s, θ p • u p‖
  nlinarith

theorem exists_extension {n : ℕ} (v : Fin n → E) (B : Finset (Fin n))
    (F : Fin n → EuclideanSpace ℝ ι) (hF : ∀ x ∈ B, ∀ y ∈ B, ‖F x - F y‖ ≤ ‖v x - v y‖) :
    ∃ G : Fin n → EuclideanSpace ℝ ι, (∀ x ∈ B, G x = F x) ∧
      ∀ x y, ‖G x - G y‖ ≤ ‖v x - v y‖ := by
  suffices h : ∀ T : Finset (Fin n), ∃ G : Fin n → EuclideanSpace ℝ ι, (∀ x ∈ B, G x = F x) ∧
      ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, ‖G x - G y‖ ≤ ‖v x - v y‖ by
    obtain ⟨G, hG1, hG2⟩ := h univ
    exact ⟨G, hG1, fun x y => hG2 x (by simp) y (by simp)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨F, fun _ _ => rfl, fun x hx y hy => ?_⟩
    rw [Finset.union_empty] at hx hy
    exact hF x hx y hy
  | insert a T haT ih =>
    obtain ⟨G, hG1, hG2⟩ := ih
    by_cases haB : a ∈ B ∪ T
    · refine ⟨G, hG1, fun x hx y hy => ?_⟩
      have e : B ∪ insert a T = B ∪ T := by
        ext z
        simp only [mem_union, mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact mem_union.1 haB
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [e] at hx hy
      exact hG2 x hx y hy
    have hB : ∀ z, z ∈ B ∪ insert a T ↔ z = a ∨ z ∈ B ∪ T := fun z => by
      simp only [mem_union, mem_insert]
      tauto
    have key : ∃ y₀ : EuclideanSpace ℝ ι, ∀ i ∈ B ∪ T, ‖y₀ - G i‖ ≤ ‖v a - v i‖ := by
      by_cases hemp : (B ∪ T).Nonempty
      · by_cases hcoin : ∃ i ∈ B ∪ T, v a = v i
        · obtain ⟨i, hi, hvi⟩ := hcoin
          refine ⟨G i, fun j hj => ?_⟩
          rw [hvi]
          exact hG2 i hi j hj
        push Not at hcoin
        have : Nonempty {i // i ∈ B ∪ T} := ⟨⟨hemp.choose, hemp.choose_spec⟩⟩
        obtain ⟨y₀, hy₀⟩ := exists_norm_sub_le (I := {i // i ∈ B ∪ T}) (fun i => v i.1)
          (fun i => G i.1) (fun i j => hG2 i.1 i.2 j.1 j.2) (v a)
          (fun i => norm_pos_iff.2 (sub_ne_zero.2 (hcoin i.1 i.2)))
        refine ⟨y₀, fun i hi => ?_⟩
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hy₀ ⟨i, hi⟩)
      · refine ⟨0, fun i hi => absurd ⟨i, hi⟩ hemp⟩
    obtain ⟨y₀, hy₀⟩ := key
    have haB' : a ∉ B := fun h => haB (mem_union.2 (Or.inl h))
    refine ⟨Function.update G a y₀, fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact haB' hx)]
      exact hG1 x hx
    rcases (hB x).1 hx with rfl | hx' <;> rcases (hB y).1 hy with rfl | hy'
    · simp
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact haB hy')]
      exact hy₀ y hy'
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact haB hx'), norm_sub_rev,
        norm_sub_rev (v x)]
      exact hy₀ x hx'
    · rw [Function.update_of_ne (by rintro rfl; exact haB hx'),
        Function.update_of_ne (by rintro rfl; exact haB hy')]
      exact hG2 x hx' y hy'

theorem exists_nonneg_extension {n : ℕ} (v : Fin n → E) (B : Finset (Fin n))
    (F : Fin n → ι → ℝ) (hF0 : ∀ x ∈ B, ∀ j, 0 ≤ F x j)
    (hF : ∀ x ∈ B, ∀ y ∈ B, ∑ j, (F x j - F y j) ^ 2 ≤ ‖v x - v y‖ ^ 2) :
    ∃ G : Fin n → ι → ℝ, (∀ x ∈ B, G x = F x) ∧ (∀ x j, 0 ≤ G x j) ∧
      ∀ x y, ∑ j, (G x j - G y j) ^ 2 ≤ ‖v x - v y‖ ^ 2 := by
  have hnorm : ∀ f g : ι → ℝ, ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι) - WithLp.toLp 2 g‖ ^ 2 =
      ∑ j, (f j - g j) ^ 2 := fun f g => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  obtain ⟨G, hG1, hG2⟩ := exists_extension v B (fun x => WithLp.toLp 2 (F x)) fun x hx y hy => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm]
    exact hF x hx y hy
  refine ⟨fun x j => |G x j|, fun x hx => ?_, fun x j => abs_nonneg _, fun x y => ?_⟩
  · funext j
    show |(G x) j| = F x j
    rw [hG1 x hx]
    exact abs_of_nonneg (hF0 x hx j)
  · have h := hG2 x y
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq] at h
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
    have := abs_abs_sub_abs_le_abs_sub (G x j) (G y j)
    have e : (G x - G y) j = G x j - G y j := rfl
    rw [e]
    nlinarith [abs_nonneg (|G x j| - |G y j|), sq_abs (|G x j| - |G y j|), sq_abs (G x j - G y j),
      abs_nonneg (G x j - G y j)]

end

end B0167
