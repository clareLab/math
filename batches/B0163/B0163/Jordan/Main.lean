module

public import B0163.Jordan.InvariantNorm
public import B0163.Statements.Main
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0163

open Module

variable {D : ℕ} (G : Subgroup (GL (Fin D) ℂ)) [Fintype G]

theorem norm_groupCLM_sub_one_le_two (g : G) : ‖groupCLM G g - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_groupCLM_le G g
  have h2 := norm_groupCLM_le G 1
  rw [groupCLM_one] at h2
  linarith

theorem norm_commutator_sub_one_le (a b : G) :
    ‖groupCLM G (a * b * a⁻¹ * b⁻¹) - 1‖ ≤
      2 * (‖groupCLM G a - 1‖ * ‖groupCLM G b - 1‖) := by
  have h1 : groupCLM G (a * b * a⁻¹ * b⁻¹) =
      groupCLM G a * groupCLM G b * groupCLM G (a⁻¹ * b⁻¹) := by
    rw [← groupCLM_mul, ← groupCLM_mul]
    congr 1
    group
  have h2 : groupCLM G b * groupCLM G a * groupCLM G (a⁻¹ * b⁻¹) = 1 := by
    rw [← groupCLM_mul, ← groupCLM_mul, ← groupCLM_one]
    congr 1
    group
  have e : groupCLM G (a * b * a⁻¹ * b⁻¹) - 1 =
      ((groupCLM G a - 1) * (groupCLM G b - 1) - (groupCLM G b - 1) * (groupCLM G a - 1)) *
        groupCLM G (a⁻¹ * b⁻¹) := by
    calc groupCLM G (a * b * a⁻¹ * b⁻¹) - 1 =
        groupCLM G a * groupCLM G b * groupCLM G (a⁻¹ * b⁻¹) -
          groupCLM G b * groupCLM G a * groupCLM G (a⁻¹ * b⁻¹) := by rw [h1, h2]
      _ = _ := by noncomm_ring
  rw [e, norm_mul_groupCLM]
  refine (norm_sub_le _ _).trans ?_
  have := norm_mul_le (groupCLM G a - 1) (groupCLM G b - 1)
  have := norm_mul_le (groupCLM G b - 1) (groupCLM G a - 1)
  nlinarith [norm_nonneg (groupCLM G a - 1), norm_nonneg (groupCLM G b - 1)]

theorem eq_one_of_norm_pow_sub_one_lt (c : G) (hc : ∀ k : ℕ, ‖groupCLM G (c ^ k) - 1‖ < 1) :
    c = 1 := by
  set N := Fintype.card G with hN
  have hN0 : 0 < N := Fintype.card_pos
  have hcN : c ^ N = 1 := pow_card_eq_one
  set P : InvariantNormSpace G →L[ℂ] InvariantNormSpace G :=
    (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, groupCLM G (c ^ k) with hP
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  have hshift : groupCLM G c * ∑ k ∈ Finset.range N, groupCLM G (c ^ k) =
      ∑ k ∈ Finset.range N, groupCLM G (c ^ k) := by
    have h1 : ∑ k ∈ Finset.range (N + 1), groupCLM G (c ^ k) =
        ∑ k ∈ Finset.range N, groupCLM G (c ^ k) + 1 := by
      rw [Finset.sum_range_succ, hcN, groupCLM_one]
    have h2 : ∑ k ∈ Finset.range (N + 1), groupCLM G (c ^ k) =
        ∑ k ∈ Finset.range N, groupCLM G (c ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, groupCLM_one]
    rw [Finset.mul_sum]
    have h3 : ∀ k, groupCLM G c * groupCLM G (c ^ k) = groupCLM G (c ^ (k + 1)) := fun k => by
      rw [← groupCLM_mul, pow_succ']
    simp only [h3]
    exact add_right_cancel (h2.symm.trans h1)
  have hcP : ∀ k : ℕ, groupCLM G (c ^ k) * P = P := by
    intro k
    induction k with
    | zero => rw [pow_zero, groupCLM_one, one_mul]
    | succ k ih =>
      rw [pow_succ', groupCLM_mul, mul_assoc, ih, hP, mul_smul_comm, hshift]
  have hPP : P * P = P := by
    calc P * P = ((N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, groupCLM G (c ^ k)) * P := by rw [← hP]
      _ = (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, groupCLM G (c ^ k) * P := by
          rw [smul_mul_assoc, Finset.sum_mul]
      _ = (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, P := by simp only [hcP]
      _ = P := by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ hNc, one_smul]
  have hnorm : ‖P - 1‖ < 1 := by
    have e : P - 1 = (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (groupCLM G (c ^ k) - 1) := by
      rw [Finset.sum_sub_distrib, smul_sub, hP, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hNc, one_smul]
    rw [e, norm_smul, norm_inv, Complex.norm_natCast]
    have hs : ‖∑ k ∈ Finset.range N, (groupCLM G (c ^ k) - 1)‖ < N := by
      refine (norm_sum_le _ _).trans_lt ?_
      have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN0.ne')
        (fun k _ => hc k)
      simpa using this
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [inv_mul_lt_iff₀ hNr, mul_one]
    exact hs
  have hinj : ∀ v, P v = 0 → v = 0 := by
    intro v hv
    have h1 : ‖v‖ ≤ ‖P - 1‖ * ‖v‖ := by
      have := (P - 1).le_opNorm v
      rwa [sub_apply, hv, one_apply_eq_self, zero_sub,
        norm_neg] at this
    have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.1 h2
  have hP1 : P = 1 := by
    ext v : 1
    have h := hinj (P v - v) (by
      rw [map_sub, ← mul_apply_eq_comp, hPP, sub_self])
    rw [one_apply_eq_self]
    exact sub_eq_zero.1 h
  apply groupCLM_injective G
  rw [groupCLM_one, ← mul_one (groupCLM G c), ← hP1, ← pow_one c, hcP 1]

omit [Fintype ↥G] in
theorem commutator_pow (a b : G) (h : a * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * a)
    (k : ℕ) : (a * b * a⁻¹ * b⁻¹) ^ k = a ^ k * b * (a ^ k)⁻¹ * b⁻¹ := by
  induction k with
  | zero => group
  | succ k ih =>
    have hk : a * (a * b * a⁻¹ * b⁻¹) ^ k = (a * b * a⁻¹ * b⁻¹) ^ k * a :=
      (Commute.pow_right (h : Commute a (a * b * a⁻¹ * b⁻¹)) k).eq
    calc (a * b * a⁻¹ * b⁻¹) ^ (k + 1) = (a * b * a⁻¹ * b⁻¹) ^ k * (a * b * a⁻¹ * b⁻¹) :=
          pow_succ _ _
      _ = a * (a * b * a⁻¹ * b⁻¹) ^ k * a⁻¹ * (a * b * a⁻¹ * b⁻¹) := by
          rw [hk]
          group
      _ = a ^ (k + 1) * b * (a ^ (k + 1))⁻¹ * b⁻¹ := by
          rw [ih]
          group

theorem commutator_eq_one (a b : G) (hb : ‖groupCLM G b - 1‖ < 1 / 4)
    (h : a * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * a) : a * b * a⁻¹ * b⁻¹ = 1 := by
  apply eq_one_of_norm_pow_sub_one_lt G
  intro k
  rw [commutator_pow G a b h k]
  refine (norm_commutator_sub_one_le G (a ^ k) b).trans_lt ?_
  have h1 := norm_groupCLM_sub_one_le_two G (a ^ k)
  have h2 := norm_nonneg (groupCLM G b - 1)
  nlinarith

omit [Fintype ↥G] in
theorem mul_comm_of_commutator_eq_one {a x : G} (h : a * x * a⁻¹ * x⁻¹ = 1) : a * x = x * a := by
  calc a * x = (a * x * a⁻¹ * x⁻¹) * x * a := by group
    _ = x * a := by rw [h, one_mul]

theorem commute_of_norm_lt (a b : G) (ha : ‖groupCLM G a - 1‖ < 1 / 4)
    (hb : ‖groupCLM G b - 1‖ < 1 / 4) : a * b = b * a := by
  set B : ℕ → G := fun k => (fun x => a * x * a⁻¹ * x⁻¹)^[k] b with hB
  have hBsucc : ∀ k, B (k + 1) = a * B k * a⁻¹ * (B k)⁻¹ := fun k => by
    simp only [hB, Function.iterate_succ_apply']
  have hbound : ∀ k, ‖groupCLM G (B k) - 1‖ ≤ (1 / 2) ^ k * ‖groupCLM G b - 1‖ := by
    intro k
    induction k with
    | zero => simp [hB]
    | succ k ih =>
      rw [hBsucc]
      refine (norm_commutator_sub_one_le G a (B k)).trans ?_
      have h0 := norm_nonneg (groupCLM G a - 1)
      have h1 := norm_nonneg (groupCLM G (B k) - 1)
      have h2 : 2 * (‖groupCLM G a - 1‖ * ‖groupCLM G (B k) - 1‖) ≤
          1 / 2 * ‖groupCLM G (B k) - 1‖ := by nlinarith
      refine h2.trans ?_
      rw [pow_succ]
      nlinarith
  have hsmall : ∀ k, ‖groupCLM G (B k) - 1‖ < 1 / 4 := fun k => by
    refine (hbound k).trans_lt ?_
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (groupCLM G b - 1)]
  have hpos : ∀ g : G, g ≠ 1 → 0 < ‖groupCLM G g - 1‖ := by
    intro g hg
    rw [norm_pos_iff, sub_ne_zero, ← groupCLM_one]
    exact fun h => hg (groupCLM_injective G h)
  have heventually : ∃ K, ∀ k ≥ K, B k = 1 := by
    by_cases hall : ∀ g : G, g = 1
    · exact ⟨0, fun k _ => hall _⟩
    simp only [not_forall] at hall
    obtain ⟨g0, hg0⟩ := hall
    set s := Finset.univ.filter (fun g : G => g ≠ 1) with hs
    have hsne : s.Nonempty := ⟨g0, by simp [hs, hg0]⟩
    set m0 := s.inf' hsne fun g => ‖groupCLM G g - 1‖ with hm0
    have hm0pos : 0 < m0 := by
      rw [hm0, Finset.lt_inf'_iff]
      intro g hg
      exact hpos g (Finset.mem_filter.1 hg).2
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hm0pos (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨K, fun k hk => ?_⟩
    by_contra hne
    have hle : m0 ≤ ‖groupCLM G (B k) - 1‖ := by
      rw [hm0]
      exact Finset.inf'_le (fun g : G => ‖groupCLM G g - 1‖)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (B k), hne⟩)
    have h1 := hbound k
    have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h3 : ‖groupCLM G b - 1‖ ≤ 1 := by linarith
    have h4 := norm_nonneg (groupCLM G b - 1)
    have h5 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    nlinarith
  obtain ⟨K, hK⟩ := heventually
  have hstep : ∀ k, 1 ≤ k → B (k + 1) = 1 → B k = 1 := by
    intro k hk h1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hBsucc] at h1 ⊢
    apply commutator_eq_one G a (B j) (hsmall j)
    rw [← hBsucc]
    exact mul_comm_of_commutator_eq_one G h1
  have hdown : ∀ i ≤ K, B (K - i + 1) = 1 := by
    intro i
    induction i with
    | zero => intro _; exact hK _ (by omega)
    | succ i ih =>
      intro hi
      have := hstep (K - i) (by omega) (ih (by omega))
      rwa [show K - (i + 1) + 1 = K - i by omega]
  have hB1 : B 1 = 1 := by
    have := hdown K le_rfl
    rwa [Nat.sub_self, zero_add] at this
  rw [hBsucc 0] at hB1
  exact mul_comm_of_commutator_eq_one G hB1
theorem jordan_finite_linear_groups :
    ∀ (D : ℕ) (G : Subgroup (GL (Fin D) ℂ)), Finite G →
      ∃ A : Subgroup G, A.Normal ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        A.index ≤ 9 ^ (2 * D ^ 2) := by
  intro D G hG
  have : Fintype G := Fintype.ofFinite G
  classical
  set S : Set G := {g | ‖groupCLM G g - 1‖ < 1 / 4} with hSdef
  have hconj : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S := by
    intro g s hs
    have hgg : groupCLM G g * groupCLM G g⁻¹ = 1 := by
      rw [← groupCLM_mul, mul_inv_cancel, groupCLM_one]
    have e : groupCLM G (g * s * g⁻¹) - 1 =
        groupCLM G g * (groupCLM G s - 1) * groupCLM G g⁻¹ := by
      rw [groupCLM_mul, groupCLM_mul, mul_sub, sub_mul, mul_one, hgg]
    show ‖groupCLM G (g * s * g⁻¹) - 1‖ < 1 / 4
    rw [e, norm_mul_groupCLM, norm_groupCLM_mul]
    exact hs
  have hnormal : (Subgroup.closure S).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      exact Subgroup.subset_closure (hconj g s hs)
    exact hle hn
  have hcomm : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
    have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      exact commute_of_norm_lt G y x hy hx
    have h2 : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure S : Set G) := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      exact ((Subgroup.mem_centralizer_iff.1 (h1 hh)) s hs).symm
    intro x hx y hy
    exact (Subgroup.mem_centralizer_iff.1 (h2 hy)) x hx
  refine ⟨Subgroup.closure S, hnormal, hcomm, ?_⟩
  have : Fintype (G ⧸ Subgroup.closure S) := Fintype.ofFinite _
  let φ : G ⧸ Subgroup.closure S →
      (InvariantNormSpace G →L[ℂ] InvariantNormSpace G) :=
    fun q => groupCLM G q.out
  have hsep : ∀ q₁ q₂ : G ⧸ Subgroup.closure S, q₁ ≠ q₂ → (1 / 4 : ℝ) ≤ ‖φ q₁ - φ q₂‖ := by
    intro q₁ q₂ hne
    have hnot : q₁.out⁻¹ * q₂.out ∉ S := fun hmem => hne (by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact Subgroup.subset_closure hmem)
    have e : groupCLM G q₁.out - groupCLM G q₂.out =
        groupCLM G q₁.out * (1 - groupCLM G (q₁.out⁻¹ * q₂.out)) := by
      rw [mul_sub, mul_one, ← groupCLM_mul, mul_inv_cancel_left]
    have h1 : (1 / 4 : ℝ) ≤ ‖groupCLM G (q₁.out⁻¹ * q₂.out) - 1‖ := not_lt.1 hnot
    have h2 : ‖φ q₁ - φ q₂‖ = ‖groupCLM G (q₁.out⁻¹ * q₂.out) - 1‖ := by
      show ‖groupCLM G q₁.out - groupCLM G q₂.out‖ = _
      rw [e, norm_groupCLM_mul, norm_sub_rev]
    rw [h2]
    exact h1
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    by_contra hne
    have := hsep q₁ q₂ hne
    rw [h, sub_self, norm_zero] at this
    norm_num at this
  have hpack := card_le_of_separated_of_norm_le_complex (Finset.univ.image φ) zero_le_one
    (show (0 : ℝ) < 1 / 4 by norm_num)
    (fun c hc => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
      exact norm_groupCLM_le G q.out)
    (fun c hc d hd hcd => by
      obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.1 hd
      exact hsep q₁ q₂ fun h => hcd (by rw [h]))
  rw [finrank_continuousLinearMap, Finset.card_image_of_injective _ hinj,
    Finset.card_univ] at hpack
  have h9 : (1 + 2 * 1 / (1 / 4) : ℝ) = 9 := by norm_num
  rw [h9] at hpack
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  exact_mod_cast hpack

end B0163
