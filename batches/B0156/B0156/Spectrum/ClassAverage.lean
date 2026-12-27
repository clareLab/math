module

public import Mathlib.Algebra.Order.Chebyshev
public import B0156.Spectrum.DoublySymmetric

@[expose] public section

namespace B0156

open Finset

variable {v : ℕ} (L : Finset (Fin v))

def countClass (j r : ℕ) : Finset (Config v) :=
  univ.filter fun U => leftCount L U = j ∧ rightCount L U = r

noncomputable def classMean (ψ : Config v → ℂ) (j r : ℕ) : ℂ :=
  (∑ X ∈ countClass L j r, ψ X) / ((countClass L j r).card : ℂ)

lemma mem_countClass {j r : ℕ} {U : Config v} :
    U ∈ countClass L j r ↔ leftCount L U = j ∧ rightCount L U = r := by
  simp [countClass]

lemma sum_eq_sum_countClass {M : Type*} [AddCommMonoid M] (f : Config v → M) :
    ∑ U, f U = ∑ q ∈ univ.image (fun U : Config v => (leftCount L U, rightCount L U)),
      ∑ U ∈ countClass L q.1 q.2, f U := by
  rw [← sum_fiberwise_of_maps_to (g := fun U : Config v => (leftCount L U, rightCount L U))
    (t := univ.image (fun U : Config v => (leftCount L U, rightCount L U)))
    (fun U _ => mem_image_of_mem _ (mem_univ U))]
  refine sum_congr rfl fun q _ => ?_
  congr 1

lemma sum_countClass_eq_card_mul_classMean (ψ : Config v → ℂ) (j r : ℕ) :
    ∑ X ∈ countClass L j r, ψ X = ((countClass L j r).card : ℂ) * classMean L ψ j r := by
  unfold classMean
  rcases (countClass L j r).eq_empty_or_nonempty with h | h
  · simp [h]
  · have : ((countClass L j r).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
    field_simp

lemma normSq_sum_le_card_mul {ι : Type*} (T : Finset ι) (z : ι → ℂ) :
    Complex.normSq (∑ x ∈ T, z x) ≤ T.card * ∑ x ∈ T, Complex.normSq (z x) := by
  rw [Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ x ∈ T, z x‖ ^ 2 ≤ (∑ x ∈ T, ‖z x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ T.card * ∑ x ∈ T, ‖z x‖ ^ 2 := sq_sum_le_card_mul_sum_sq

lemma sum_normSq_countClass (ψ : Config v → ℂ) (j r : ℕ) :
    ∑ X ∈ countClass L j r, Complex.normSq (ψ X) =
      ∑ _X ∈ countClass L j r, Complex.normSq (classMean L ψ j r) +
        ∑ X ∈ countClass L j r, Complex.normSq (ψ X - classMean L ψ j r) := by
  set m := classMean L ψ j r
  have hs : ∑ X ∈ countClass L j r, (ψ X - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_countClass_eq_card_mul_classMean, sub_self]
  have key : ∀ X, Complex.normSq (ψ X) = Complex.normSq m + Complex.normSq (ψ X - m) +
      2 * (m * (starRingEnd ℂ) (ψ X - m)).re := fun X => by
    have e : m + (ψ X - m) = ψ X := by ring
    rw [← Complex.normSq_add, e]
  have hc : ∑ X ∈ countClass L j r, (m * (starRingEnd ℂ) (ψ X - m)).re = 0 := by
    rw [← Complex.re_sum, ← mul_sum, ← map_sum, hs, map_zero, mul_zero, Complex.zero_re]
  rw [sum_congr rfl fun X _ => key X, sum_add_distrib, sum_add_distrib, ← mul_sum, hc,
    mul_zero, add_zero]

theorem sum_normSq_eq_classMean_add (ψ : Config v → ℂ) :
    ∑ U, Complex.normSq (ψ U) =
      ∑ U, Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) +
        ∑ U, Complex.normSq (ψ U - classMean L ψ (leftCount L U) (rightCount L U)) := by
  rw [sum_eq_sum_countClass L, sum_eq_sum_countClass L, sum_eq_sum_countClass L,
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have h1 : ∀ U ∈ countClass L q.1 q.2,
      classMean L ψ (leftCount L U) (rightCount L U) = classMean L ψ q.1 q.2 := fun U hU => by
    rw [(mem_countClass L).mp hU |>.1, (mem_countClass L).mp hU |>.2]
  have e1 : ∑ U ∈ countClass L q.1 q.2,
      Complex.normSq (classMean L ψ (leftCount L U) (rightCount L U)) =
      ∑ U ∈ countClass L q.1 q.2, Complex.normSq (classMean L ψ q.1 q.2) :=
    sum_congr rfl fun U hU => by rw [h1 U hU]
  have e2 : ∑ U ∈ countClass L q.1 q.2,
      Complex.normSq (ψ U - classMean L ψ (leftCount L U) (rightCount L U)) =
      ∑ U ∈ countClass L q.1 q.2, Complex.normSq (ψ U - classMean L ψ q.1 q.2) :=
    sum_congr rfl fun U hU => by rw [h1 U hU]
  rw [e1, e2]
  exact sum_normSq_countClass L ψ q.1 q.2

theorem sum_mul_classMean (w : ℕ → ℕ → ℂ) (ψ : Config v → ℂ) :
    ∑ U, w (leftCount L U) (rightCount L U) * classMean L ψ (leftCount L U) (rightCount L U) =
      ∑ U, w (leftCount L U) (rightCount L U) * ψ U := by
  rw [sum_eq_sum_countClass L, sum_eq_sum_countClass L]
  refine sum_congr rfl fun q _ => ?_
  have h1 : ∀ U ∈ countClass L q.1 q.2, leftCount L U = q.1 ∧ rightCount L U = q.2 :=
    fun U hU => (mem_countClass L).mp hU
  have e1 : ∑ U ∈ countClass L q.1 q.2,
      w (leftCount L U) (rightCount L U) * classMean L ψ (leftCount L U) (rightCount L U) =
      ∑ U ∈ countClass L q.1 q.2, w q.1 q.2 * classMean L ψ q.1 q.2 :=
    sum_congr rfl fun U hU => by rw [(h1 U hU).1, (h1 U hU).2]
  have e2 : ∑ U ∈ countClass L q.1 q.2, w (leftCount L U) (rightCount L U) * ψ U =
      ∑ U ∈ countClass L q.1 q.2, w q.1 q.2 * ψ U :=
    sum_congr rfl fun U hU => by rw [(h1 U hU).1, (h1 U hU).2]
  rw [e1, e2, sum_const, nsmul_eq_mul, ← mul_sum, sum_countClass_eq_card_mul_classMean]
  ring

lemma leftCount_erase_of_mem {i : Fin v} {X : Config v} (hi : i ∈ L) (hX : i ∈ X) :
    leftCount L (X.erase i) + 1 = leftCount L X := by
  unfold leftCount
  rw [erase_inter, card_erase_add_one (mem_inter.mpr ⟨hX, hi⟩)]

lemma rightCount_erase_of_mem {i : Fin v} {X : Config v} (hi : i ∈ L) :
    rightCount L (X.erase i) = rightCount L X := by
  unfold rightCount
  rw [erase_sdiff_comm, erase_eq_of_notMem fun h => (mem_sdiff.mp h).2 hi]

lemma leftCount_erase_of_notMem {i : Fin v} {X : Config v} (hi : i ∉ L) :
    leftCount L (X.erase i) = leftCount L X := by
  unfold leftCount
  rw [erase_inter, erase_eq_of_notMem fun h => hi (mem_inter.mp h).2]

lemma rightCount_erase_of_notMem {i : Fin v} {X : Config v} (hi : i ∉ L) (hX : i ∈ X) :
    rightCount L (X.erase i) + 1 = rightCount L X := by
  unfold rightCount
  rw [erase_sdiff_comm, card_erase_add_one (mem_sdiff.mpr ⟨hX, hi⟩)]

theorem sum_insert_left (ψ : Config v → ℂ) (j r : ℕ) :
    ∑ U ∈ countClass L j r, ∑ i ∈ L \ U, ψ (insert i U) =
      ((j + 1 : ℕ) : ℂ) * ∑ X ∈ countClass L (j + 1) r, ψ X := by
  rw [sum_sigma']
  have h2 : ((j + 1 : ℕ) : ℂ) * ∑ X ∈ countClass L (j + 1) r, ψ X =
      ∑ x ∈ (countClass L (j + 1) r).sigma (fun X => X ∩ L), ψ x.1 := by
    rw [← sum_sigma' (f := fun X _ => ψ X), mul_sum]
    refine sum_congr rfl fun X hX => ?_
    rw [sum_const, nsmul_eq_mul]
    have := ((mem_countClass L).mp hX).1
    unfold leftCount at this
    rw [this]
  rw [h2]
  refine sum_nbij' (fun x => (⟨insert x.2 x.1, x.2⟩ : (_ : Config v) × Fin v))
    (fun y => (⟨y.1.erase y.2, y.2⟩ : (_ : Config v) × Fin v)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_sdiff] at hx
    obtain ⟨hU, hiL, hiU⟩ := hx
    obtain ⟨h1, h2⟩ := (mem_countClass L).mp hU
    refine mem_sigma.mpr ⟨(mem_countClass L).mpr ⟨?_, ?_⟩,
      mem_inter.mpr ⟨mem_insert_self _ _, hiL⟩⟩
    · rw [leftCount_insert_of_mem L hiL hiU, h1]
    · rw [rightCount_insert_of_mem L hiL, h2]
  · intro y hy
    simp only [mem_sigma, mem_inter] at hy
    obtain ⟨hX, hiX, hiL⟩ := hy
    obtain ⟨h1, h2⟩ := (mem_countClass L).mp hX
    refine mem_sigma.mpr ⟨(mem_countClass L).mpr ⟨?_, ?_⟩,
      mem_sdiff.mpr ⟨hiL, fun h => (mem_erase.mp h).1 rfl⟩⟩
    · dsimp only
      have := leftCount_erase_of_mem L hiL hiX
      omega
    · rw [rightCount_erase_of_mem L hiL, h2]
  · intro x hx
    simp only [mem_sigma, mem_sdiff] at hx
    refine Sigma.ext ?_ (heq_of_eq rfl)
    exact erase_insert hx.2.2
  · intro y hy
    simp only [mem_sigma, mem_inter] at hy
    refine Sigma.ext ?_ (heq_of_eq rfl)
    exact insert_erase hy.2.1
  · intro x _
    rfl

theorem sum_insert_right (ψ : Config v → ℂ) (j r : ℕ) :
    ∑ U ∈ countClass L j r, ∑ i ∈ Lᶜ \ U, ψ (insert i U) =
      ((r + 1 : ℕ) : ℂ) * ∑ X ∈ countClass L j (r + 1), ψ X := by
  rw [sum_sigma']
  have h2 : ((r + 1 : ℕ) : ℂ) * ∑ X ∈ countClass L j (r + 1), ψ X =
      ∑ x ∈ (countClass L j (r + 1)).sigma (fun X => X \ L), ψ x.1 := by
    rw [← sum_sigma' (f := fun X _ => ψ X), mul_sum]
    refine sum_congr rfl fun X hX => ?_
    rw [sum_const, nsmul_eq_mul]
    have := ((mem_countClass L).mp hX).2
    unfold rightCount at this
    rw [this]
  rw [h2]
  refine sum_nbij' (fun x => (⟨insert x.2 x.1, x.2⟩ : (_ : Config v) × Fin v))
    (fun y => (⟨y.1.erase y.2, y.2⟩ : (_ : Config v) × Fin v)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_sdiff, mem_compl] at hx
    obtain ⟨hU, hiL, hiU⟩ := hx
    obtain ⟨h1, h2⟩ := (mem_countClass L).mp hU
    refine mem_sigma.mpr ⟨(mem_countClass L).mpr ⟨?_, ?_⟩,
      mem_sdiff.mpr ⟨mem_insert_self _ _, hiL⟩⟩
    · rw [leftCount_insert_of_notMem L hiL, h1]
    · rw [rightCount_insert_of_notMem L hiL hiU, h2]
  · intro y hy
    simp only [mem_sigma, mem_sdiff] at hy
    obtain ⟨hX, hiX, hiL⟩ := hy
    obtain ⟨h1, h2⟩ := (mem_countClass L).mp hX
    refine mem_sigma.mpr ⟨(mem_countClass L).mpr ⟨?_, ?_⟩,
      mem_sdiff.mpr ⟨mem_compl.mpr hiL, fun h => (mem_erase.mp h).1 rfl⟩⟩
    · rw [leftCount_erase_of_notMem L hiL, h1]
    · dsimp only
      have := rightCount_erase_of_notMem L hiL hiX
      omega
  · intro x hx
    simp only [mem_sigma, mem_sdiff] at hx
    refine Sigma.ext ?_ (heq_of_eq rfl)
    exact erase_insert hx.2.2
  · intro y hy
    simp only [mem_sigma, mem_sdiff] at hy
    refine Sigma.ext ?_ (heq_of_eq rfl)
    exact insert_erase hy.2.1
  · intro x _
    rfl

end B0156
