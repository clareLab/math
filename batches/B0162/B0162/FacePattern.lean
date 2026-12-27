module

public import B0162.SignChanges
public import B0162.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0162

open Finset Matrix

variable {N : ℕ} {I J : Type*}

open Classical in
noncomputable def facePattern (ι : I → Fin N → SignType) (κ : J → Fin N → SignType) :
    PartialMatrix (ZMod 2) I J :=
  fun i j => if IsOnFace (ι i) (κ j) then some 1 else if IsOnFace (-ι i) (κ j) then some 0
    else none

theorem faceMatrix_eq (N t : ℕ) :
    faceMatrix N t = facePattern (fun x : FaceRow N t => x.1) fun v : FaceCol N t => v.1 :=
  rfl

abbrev CubeFace (N t : ℕ) :=
  {x : Fin N → SignType // N - t ≤ (univ.filter fun j => x j ≠ 0).card}

abbrev CubeVertex (N : ℕ) := {v : Fin N → SignType // ∀ j, v j ≠ 0}

noncomputable def allFacesMatrix (N t : ℕ) :
    PartialMatrix (ZMod 2) (CubeFace N t) (CubeVertex N) :=
  open Classical in
  fun x v => if IsOnFace x.1 v.1 then some 1 else if IsOnFace (-x.1) v.1 then some 0 else none

theorem allFacesMatrix_eq (N t : ℕ) :
    allFacesMatrix N t = facePattern (fun x : CubeFace N t => x.1) fun v : CubeVertex N => v.1 :=
  rfl

def vertexVector (v : Fin N → SignType) : Fin N → ZMod 2 := fun k => if v k = 1 then 1 else 0

def vertexMatrix (κ : J → Fin N → SignType) : Matrix (Fin N) J (ZMod 2) :=
  fun k j => vertexVector (κ j) k

variable {ι : I → Fin N → SignType} {κ : J → Fin N → SignType}

theorem exists_ne_zero_of_ne_zero {x : Fin N → SignType} (hx : x ≠ 0) : ∃ k, x k ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

theorem not_isOnFace_and_neg {x v : Fin N → SignType} (hx : x ≠ 0) (h1 : IsOnFace x v)
    (h2 : IsOnFace (-x) v) : False := by
  obtain ⟨k, hk⟩ := exists_ne_zero_of_ne_zero hx
  have e1 : v k = x k := h1 k hk
  have e2 : v k = -x k := h2 k fun h0 => hk (signType_neg_eq_zero.1 h0)
  exact signType_ne_neg_self hk (e1.symm.trans e2)

theorem facePattern_eq_none_iff {i : I} {j : J} : facePattern ι κ i j = none ↔
    ¬ IsOnFace (ι i) (κ j) ∧ ¬ IsOnFace (-ι i) (κ j) := by
  unfold facePattern
  split_ifs with h1 h2 <;> simp_all

open Classical in
theorem canonicalCompletion_facePattern (i : I) (j : J) :
    canonicalCompletion (facePattern ι κ) i j = if IsOnFace (ι i) (κ j) then 1 else 0 := by
  unfold canonicalCompletion facePattern
  split_ifs <;> rfl

theorem sum_eq_sum_ite_add_sum_ite [Fintype J] {i : I} (hι : ι i ≠ 0) (f : J → ZMod 2)
    (hf : ∀ j, ¬ IsOnFace (ι i) (κ j) → ¬ IsOnFace (-ι i) (κ j) → f j = 0) :
    open Classical in
    ∑ j, f j = ∑ j, (if IsOnFace (ι i) (κ j) then f j else 0) +
      ∑ j, (if IsOnFace (-ι i) (κ j) then f j else 0) := by
  classical
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hp : IsOnFace (ι i) (κ j)
  · have hq : ¬ IsOnFace (-ι i) (κ j) := fun hq => not_isOnFace_and_neg hι hp hq
    simp [hp, hq]
  · by_cases hq : IsOnFace (-ι i) (κ j)
    · simp [hp, hq]
    · simp [hp, hq, hf j hp hq]

theorem vertexMatrix_mulVec_eq_one [Fintype J] (hι : ∀ i, ι i ≠ 0) {z : J → ZMod 2}
    (hz : z ∈ generatingSet (facePattern ι κ)) (he : ∑ j, z j = 0) :
    ∃ i, ∀ k, ι i k ≠ 0 → (vertexMatrix κ *ᵥ z) k = 1 := by
  classical
  obtain ⟨i, hstar, hone⟩ := hz
  refine ⟨i, fun k hk => ?_⟩
  have hz0 : ∀ j, ¬ IsOnFace (ι i) (κ j) → ¬ IsOnFace (-ι i) (κ j) → z j = 0 :=
    fun j hp hq => hstar j (facePattern_eq_none_iff.2 ⟨hp, hq⟩)
  have hP : ∑ j, (if IsOnFace (ι i) (κ j) then z j else 0) = 1 := by
    rw [← hone]
    simp only [mulVec, dotProduct, canonicalCompletion_facePattern]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hQ : ∑ j, (if IsOnFace (-ι i) (κ j) then z j else 0) = 1 := by
    have := sum_eq_sum_ite_add_sum_ite (hι i) z hz0
    rw [he, hP] at this
    exact (zmod_two_eq_of_add_eq_zero this.symm).symm
  have hPk : ∀ j, IsOnFace (ι i) (κ j) → κ j k = ι i k := fun j hp => hp k hk
  have hQk : ∀ j, IsOnFace (-ι i) (κ j) → κ j k = -ι i k :=
    fun j hq => hq k fun h0 => hk (signType_neg_eq_zero.1 h0)
  simp only [mulVec, dotProduct, vertexMatrix]
  rw [sum_eq_sum_ite_add_sum_ite (hι i) _ fun j hp hq => by rw [hz0 j hp hq, mul_zero]]
  have e1 : ∑ j, (if IsOnFace (ι i) (κ j) then vertexVector (κ j) k * z j else 0) =
      vertexVector (ι i) k * ∑ j, (if IsOnFace (ι i) (κ j) then z j else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hp : IsOnFace (ι i) (κ j)
    · simp only [hp, ite_true, vertexVector, hPk j hp]
    · simp [hp]
  have e2 : ∑ j, (if IsOnFace (-ι i) (κ j) then vertexVector (κ j) k * z j else 0) =
      vertexVector (-ι i) k * ∑ j, (if IsOnFace (-ι i) (κ j) then z j else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hq : IsOnFace (-ι i) (κ j)
    · simp only [hq, ite_true, vertexVector, hQk j hq, Pi.neg_apply]
    · simp [hq]
  rw [e1, e2, hP, hQ, mul_one, mul_one]
  simp only [vertexVector, Pi.neg_apply]
  rcases signType_ne_zero_cases hk with h | h <;> simp only [h] <;> decide

theorem hammingNorm_add_le (a b : Fin N → ZMod 2) :
    hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
  unfold hammingNorm
  refine (card_le_card fun k hk => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hk ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hk
  exact hk rfl

theorem le_hammingNorm_of_eq_one {x : Fin N → SignType} {w : Fin N → ZMod 2}
    (h : ∀ k, x k ≠ 0 → w k = 1) : hammingNorm x ≤ hammingNorm w := by
  unfold hammingNorm
  refine card_le_card fun k hk => ?_
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  rw [h k hk]
  exact one_ne_zero

theorem add_notMem_generatingSet [Fintype J] (hι : ∀ i, ι i ≠ 0) {t ρ : ℕ}
    (hsize : ∀ i, N - t ≤ hammingNorm (ι i)) (hρ : 2 * ρ + t < N) {e : ZMod 2}
    {c : Fin N → ZMod 2} {z z' : J → ZMod 2}
    (hz : ∑ j, z j = e ∧ hammingNorm (vertexMatrix κ *ᵥ z + c) ≤ ρ)
    (hz' : ∑ j, z' j = e ∧ hammingNorm (vertexMatrix κ *ᵥ z' + c) ≤ ρ) :
    z + z' ∉ generatingSet (facePattern ι κ) := by
  intro hmem
  have he : ∑ j, (z + z') j = 0 := by
    simp only [Pi.add_apply, sum_add_distrib, hz.1, hz'.1]
    exact CharTwo.add_self_eq_zero e
  obtain ⟨i, hi⟩ := vertexMatrix_mulVec_eq_one hι hmem he
  have h1 := le_hammingNorm_of_eq_one hi
  have h2 : vertexMatrix κ *ᵥ (z + z') =
      (vertexMatrix κ *ᵥ z + c) + (vertexMatrix κ *ᵥ z' + c) := by
    rw [mulVec_add]
    funext k
    simp only [Pi.add_apply]
    have := CharTwo.add_self_eq_zero (c k)
    calc (vertexMatrix κ *ᵥ z) k + (vertexMatrix κ *ᵥ z') k =
        (vertexMatrix κ *ᵥ z) k + (vertexMatrix κ *ᵥ z') k + (c k + c k) := by
          rw [this, add_zero]
      _ = _ := by ring
  rw [h2] at h1
  have h3 := hammingNorm_add_le (vertexMatrix κ *ᵥ z + c) (vertexMatrix κ *ᵥ z' + c)
  have h4 := hsize i
  omega

theorem exists_castLE_ne_zero {t : ℕ} (htN : t + 1 ≤ N) {x : Fin N → SignType}
    (hx : N - t ≤ hammingNorm x) : ∃ k : Fin (t + 1), x (Fin.castLE htN k) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (univ.filter fun k : Fin N => x k ≠ 0) ⊆
      univ.filter fun k : Fin N => ¬ (k : ℕ) < t + 1 := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    intro hlt
    exact hk (h ⟨k, hlt⟩)
  have h1 := card_le_card hsub
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun k : Fin N => (k : ℕ) < t + 1)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h2
  unfold hammingNorm at hx
  have : min N (t + 1) = t + 1 := min_eq_right htN
  omega

theorem minRank_facePattern_le [Fintype I] [Fintype J] {t : ℕ} (htN : t + 1 ≤ N)
    (hκ : ∀ j k, κ j k ≠ 0) (hrow : ∀ i, ∃ k : Fin (t + 1), ι i (Fin.castLE htN k) ≠ 0) :
    minRank (facePattern ι κ) ≤ t + 2 := by
  classical
  choose k hk using hrow
  let p : I → Fin N := fun i => Fin.castLE htN (k i)
  let M : Matrix I J (ZMod 2) := fun i j => if κ j (p i) = ι i (p i) then 1 else 0
  have hM : IsCompletion (facePattern ι κ) M := by
    intro i j a h
    unfold facePattern at h
    split_ifs at h with h1 h2
    · cases h
      simp only [M]
      rw [ite_eq_left (h1 (p i) (hk i))]
    · cases h
      simp only [M]
      rw [ite_eq_right]
      rw [h2 (p i) fun h0 => hk i (signType_neg_eq_zero.1 h0), Pi.neg_apply]
      exact (signType_ne_neg_self (hk i)).symm
  let Z : Matrix (Option (Fin (t + 1))) J (ZMod 2) :=
    Matrix.of fun o j => o.elim 1 fun l => vertexVector (κ j) (Fin.castLE htN l)
  let Q : Matrix I (Option (Fin (t + 1))) (ZMod 2) :=
    Matrix.of fun i o => o.elim (if ι i (p i) = -1 then 1 else 0) fun l =>
      if l = k i then 1 else 0
  have hQZ : Q * Z = M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Q, Z, M, p, of_apply, Option.elim_none, Option.elim_some, ite_mul, one_mul,
      zero_mul, mul_one, sum_ite_eq', mem_univ, ite_true]
    simp only [vertexVector]
    rcases signType_ne_zero_cases (hk i) with h | h <;>
      rcases signType_ne_zero_cases (hκ j (Fin.castLE htN (k i))) with h' | h' <;>
      simp only [h, h'] <;> decide
  calc minRank (facePattern ι κ) ≤ M.rank := minRank_le hM
    _ = (Q * Z).rank := by rw [hQZ]
    _ ≤ Z.rank := rank_mul_le_right _ _
    _ ≤ Fintype.card (Option (Fin (t + 1))) := rank_le_card_height _
    _ = t + 2 := by simp

end B0162
