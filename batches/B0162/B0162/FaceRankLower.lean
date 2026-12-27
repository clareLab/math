module

public import B0162.FacePattern
public import B0162.OctahedralTucker
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0162

open Finset Matrix Module

variable {N : ℕ} {I J : Type*} [Fintype I] [Fintype J]
variable {ι : I → Fin N → SignType} {κ : J → Fin N → SignType}

def faceSpan (M : Matrix I J (ZMod 2)) (κ : J → Fin N → SignType) (x : Fin N → SignType) :
    Submodule (ZMod 2) (I → ZMod 2) :=
  Submodule.span (ZMod 2) {c | ∃ j, IsOnFace x (κ j) ∧ c = M.col j}

omit [Fintype I] [Fintype J] in
theorem faceSpan_le_span_cols (M : Matrix I J (ZMod 2)) (x : Fin N → SignType) :
    faceSpan M κ x ≤ Submodule.span (ZMod 2) (Set.range M.col) := by
  refine Submodule.span_mono ?_
  rintro c ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

omit [Fintype I] [Fintype J] in
theorem faceSpan_anti (M : Matrix I J (ZMod 2)) {x y : Fin N → SignType} (h : IsOnFace x y) :
    faceSpan M κ y ≤ faceSpan M κ x := by
  refine Submodule.span_mono ?_
  rintro c ⟨j, hj, rfl⟩
  exact ⟨j, isOnFace_trans h hj, rfl⟩

omit [Fintype I] [Fintype J] in
theorem col_apply_of_isOnFace {M : Matrix I J (ZMod 2)} (hM : IsCompletion (facePattern ι κ) M)
    {i : I} {j : J} (h : IsOnFace (ι i) (κ j)) : M.col j i = 1 := by
  have : facePattern ι κ i j = some 1 := by
    unfold facePattern
    rw [ite_eq_left h]
  exact hM i j 1 this

omit [Fintype I] [Fintype J] in
theorem col_apply_of_isOnFace_neg {M : Matrix I J (ZMod 2)}
    (hM : IsCompletion (facePattern ι κ) M) (hι : ∀ i, ι i ≠ 0) {i : I} {j : J}
    (h : IsOnFace (-ι i) (κ j)) : M.col j i = 0 := by
  have : facePattern ι κ i j = some 0 := by
    unfold facePattern
    rw [ite_eq_right fun h' => not_isOnFace_and_neg (hι i) h' h, ite_eq_left h]
  exact hM i j 0 this

omit [Fintype I] [Fintype J] in
theorem faceSpan_neg_le_ker {M : Matrix I J (ZMod 2)} (hM : IsCompletion (facePattern ι κ) M)
    (hι : ∀ i, ι i ≠ 0) (i : I) :
    faceSpan M κ (-ι i) ≤ LinearMap.ker (LinearMap.proj i : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  refine Submodule.span_le.2 ?_
  rintro c ⟨j, hj, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
  exact col_apply_of_isOnFace_neg hM hι hj

theorem faceSpan_properties {M : Matrix I J (ZMod 2)} (hM : IsCompletion (facePattern ι κ) M)
    (hι : ∀ i, ι i ≠ 0) (hface : ∀ i, ∃ j, IsOnFace (ι i) (κ j)) (i : I) :
    1 ≤ finrank (ZMod 2) (faceSpan M κ (ι i)) ∧
      finrank (ZMod 2) (faceSpan M κ (-ι i)) < M.rank ∧
      faceSpan M κ (ι i) ≠ faceSpan M κ (-ι i) := by
  obtain ⟨j, hj⟩ := hface i
  have hc : M.col j ∈ faceSpan M κ (ι i) := Submodule.subset_span ⟨j, hj, rfl⟩
  have hci : M.col j i = 1 := col_apply_of_isOnFace hM hj
  have hcn : M.col j ∉ faceSpan M κ (-ι i) := by
    intro h
    have := faceSpan_neg_le_ker hM hι i h
    rw [LinearMap.mem_ker, LinearMap.proj_apply, hci] at this
    exact one_ne_zero this
  refine ⟨?_, ?_, fun h => hcn (h ▸ hc)⟩
  · refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0, Submodule.mem_bot] at hc
    rw [hc] at hci
    exact zero_ne_one hci
  · rw [rank_eq_finrank_span_cols]
    refine Submodule.finrank_lt_finrank_of_lt ?_
    refine lt_of_le_of_ne (faceSpan_le_span_cols M _) fun h => hcn ?_
    rw [h]
    exact faceSpan_le_span_cols M _ hc

theorem hammingNorm_signVector_lt {x y : Fin N → SignType} (h : IsOnFace x y) (hne : x ≠ y) :
    hammingNorm x < hammingNorm y := by
  unfold hammingNorm
  refine card_lt_card ⟨fun k hk => ?_, fun hsub => hne ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rw [h k hk]
    exact hk
  · funext k
    by_cases hk : x k = 0
    · by_contra hne'
      have hy : y k ≠ 0 := fun h0 => hne' (hk.trans h0.symm)
      have := hsub (by simpa using hy)
      simp only [mem_filter, mem_univ, true_and] at this
      exact this hk
    · exact (h k hk).symm

theorem ne_zero_of_isOnFace {x y : Fin N → SignType} (h : IsOnFace x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro hy
  obtain ⟨k, hk⟩ := exists_ne_zero_of_ne_zero hx
  have := h k hk
  rw [hy] at this
  exact hk this.symm

theorem signType_cast_ne_zero {s : SignType} (hs : s ≠ 0) : (s : ℤ) ≠ 0 := by
  rcases signType_ne_zero_cases hs with rfl | rfl <;> simp

theorem natAbs_signType_mul {s : SignType} (hs : s ≠ 0) (v : ℕ) : ((s : ℤ) * v).natAbs = v := by
  rcases signType_ne_zero_cases hs with rfl | rfl <;> simp

theorem two_mul_rank_ge_of_labelling (hι : ∀ i, ι i ≠ 0) (hneg : ∀ i, ∃ i', ι i' = -ι i)
    (hface : ∀ i, ∃ j, IsOnFace (ι i) (κ j)) (i₀ : I) {t : ℕ} (htN : t + 1 ≤ N)
    (lab : (Fin N → SignType) → ℤ)
    (h₁ : ∀ x, x ≠ 0 → (∀ i, ι i ≠ x) →
      lab x ≠ 0 ∧ (lab x).natAbs + t < N ∧ lab (-x) = -lab x)
    (h₂ : ∀ x y, x ≠ 0 → x ≠ y → IsOnFace x y → (∀ i, ι i ≠ x) → (∀ i, ι i ≠ y) →
      lab x ≠ -lab y)
    {M : Matrix I J (ZMod 2)} (hM : IsCompletion (facePattern ι κ) M) :
    t + 4 ≤ 2 * M.rank := by
  classical
  have : Finite (Submodule (ZMod 2) (I → ZMod 2)) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) (I → ZMod 2) => (S : Set (I → ZMod 2)))
      SetLike.coe_injective
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Submodule (ZMod 2) (I → ZMod 2))
  let code : Submodule (ZMod 2) (I → ZMod 2) → ℕ := fun S => e S
  have hcode : Function.Injective code := fun S T h => e.injective (Fin.ext h)
  let R : (Fin N → SignType) → Prop := fun x => ∃ i, ι i = x
  let L := faceSpan M κ
  let d : (Fin N → SignType) → ℕ := fun x => finrank (ZMod 2) (L x)
  let sgn : (Fin N → SignType) → SignType := fun x =>
    if code (L x) < code (L (-x)) then 1 else -1
  let val : (Fin N → SignType) → ℕ := fun x => (N - t) + d x + d (-x) - 2
  let lab' : (Fin N → SignType) → ℤ := fun x =>
    if R x then (sgn x : ℤ) * (val x : ℤ) else lab x
  have hR : ∀ x, R x → R (-x) := by
    rintro x ⟨i, rfl⟩
    obtain ⟨i', hi'⟩ := hneg i
    exact ⟨i', hi'⟩
  have hR' : ∀ x, ¬ R x → ¬ R (-x) := fun x hx h => hx (by
    have := hR _ h
    rwa [neg_neg_signVector] at this)
  have hprop : ∀ x, R x → 1 ≤ d x ∧ d x < M.rank ∧ 1 ≤ d (-x) ∧ d (-x) < M.rank ∧
      L x ≠ L (-x) := by
    rintro x ⟨i, rfl⟩
    obtain ⟨h1, h2, h3⟩ := faceSpan_properties hM hι hface i
    obtain ⟨i', hi'⟩ := hneg i
    obtain ⟨h1', h2', -⟩ := faceSpan_properties hM hι hface i'
    rw [hi', neg_neg_signVector] at h2'
    rw [hi'] at h1'
    exact ⟨h1, h2', h1', h2, h3⟩
  have hsgn0 : ∀ x, sgn x ≠ 0 := fun x => by
    simp only [sgn]
    split_ifs <;> decide
  have hsgn_neg : ∀ x, R x → sgn (-x) = -sgn x := by
    intro x hx
    have hne : code (L x) ≠ code (L (-x)) := fun h => (hprop x hx).2.2.2.2 (hcode h)
    simp only [sgn, neg_neg_signVector]
    split_ifs <;> first | omega | rfl
  have hval_neg : ∀ x, val (-x) = val x := by
    intro x
    simp only [val, neg_neg_signVector]
    omega
  have hrank : 2 ≤ M.rank := by
    have := hprop (ι i₀) ⟨i₀, rfl⟩
    omega
  have hval : ∀ x, R x → N - t ≤ val x ∧ val x ≤ (N - t) + 2 * M.rank - 4 := by
    intro x hx
    have := hprop x hx
    simp only [val]
    omega
  have hRiff : ∀ x, ¬ R x ↔ ∀ i, ι i ≠ x := fun x => by
    simp only [R, not_exists]
  have key := octahedral_tucker N ((N - t) + 2 * M.rank - 4) lab' ?_ ?_
  · omega
  · intro x hx
    by_cases hRx : R x
    · have hv := hval x hRx
      simp only [lab', ite_eq_left hRx, ite_eq_left (hR x hRx)]
      refine ⟨mul_ne_zero (signType_cast_ne_zero (hsgn0 x))
        (by exact_mod_cast (by omega : val x ≠ 0)),
        by rw [natAbs_signType_mul (hsgn0 x)]; exact hv.2, ?_⟩
      rw [hsgn_neg x hRx, hval_neg, SignType.coe_neg, neg_mul]
    · obtain ⟨h1, h2, h3⟩ := h₁ x hx ((hRiff x).1 hRx)
      simp only [lab', ite_eq_right hRx, ite_eq_right (hR' x hRx)]
      exact ⟨h1, by omega, h3⟩
  · intro x y hx hxy hface' heq
    have hy := ne_zero_of_isOnFace hface' hx
    by_cases hRx : R x <;> by_cases hRy : R y
    · simp only [lab', ite_eq_left hRx, ite_eq_left hRy] at heq
      have habs := congrArg Int.natAbs heq
      rw [Int.natAbs_neg, natAbs_signType_mul (hsgn0 x), natAbs_signType_mul (hsgn0 y)] at habs
      have hLy : L y ≤ L x := faceSpan_anti M hface'
      have hLy' : L (-y) ≤ L (-x) := faceSpan_anti M (isOnFace_neg hface')
      have hd1 := Submodule.finrank_mono hLy
      have hd2 := Submodule.finrank_mono hLy'
      have hpx := hprop x hRx
      have hpy := hprop y hRy
      simp only [d] at hpx hpy
      have hvx : val x = val y := habs
      simp only [val, d] at hvx
      have e1 : L y = L x := Submodule.eq_of_le_of_finrank_eq hLy (by omega)
      have e2 : L (-y) = L (-x) := Submodule.eq_of_le_of_finrank_eq hLy' (by omega)
      have hs : sgn x = sgn y := by simp only [sgn, e1, e2]
      have hv : val x = val y := habs
      rw [hs, hv] at heq
      have h0 : (sgn y : ℤ) * (val y : ℤ) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact signType_cast_ne_zero (hsgn0 y) h
      · have := (hval y hRy).1
        have : val y = 0 := by exact_mod_cast h
        omega
    · simp only [lab', ite_eq_left hRx, ite_eq_right hRy] at heq
      have habs := congrArg Int.natAbs heq
      rw [Int.natAbs_neg, natAbs_signType_mul (hsgn0 x)] at habs
      have := (hval x hRx).1
      have := (h₁ y hy ((hRiff y).1 hRy)).2.1
      omega
    · simp only [lab', ite_eq_right hRx, ite_eq_left hRy] at heq
      have habs := congrArg Int.natAbs heq
      rw [Int.natAbs_neg, natAbs_signType_mul (hsgn0 y)] at habs
      have := (hval y hRy).1
      have := (h₁ x hx ((hRiff x).1 hRx)).2.1
      omega
    · simp only [lab', ite_eq_right hRx, ite_eq_right hRy] at heq
      exact h₂ x y hx hxy hface' ((hRiff x).1 hRx) ((hRiff y).1 hRy) heq

theorem two_mul_minRank_ge_of_labelling (hι : ∀ i, ι i ≠ 0) (hneg : ∀ i, ∃ i', ι i' = -ι i)
    (hface : ∀ i, ∃ j, IsOnFace (ι i) (κ j)) (i₀ : I) {t : ℕ} (htN : t + 1 ≤ N)
    (lab : (Fin N → SignType) → ℤ)
    (h₁ : ∀ x, x ≠ 0 → (∀ i, ι i ≠ x) →
      lab x ≠ 0 ∧ (lab x).natAbs + t < N ∧ lab (-x) = -lab x)
    (h₂ : ∀ x y, x ≠ 0 → x ≠ y → IsOnFace x y → (∀ i, ι i ≠ x) → (∀ i, ι i ≠ y) →
      lab x ≠ -lab y) :
    t + 4 ≤ 2 * minRank (facePattern ι κ) := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank (facePattern ι κ)
  rw [← hr]
  exact two_mul_rank_ge_of_labelling hι hneg hface i₀ htN lab h₁ h₂ hM

end B0162
