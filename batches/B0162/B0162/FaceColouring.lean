module

public import B0162.FacePattern
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0162

open Finset Matrix Module

variable {N : ℕ}

theorem sum_card_filter_add_mem_eq (U B : Finset (Fin N → ZMod 2)) :
    ∑ c, (U.filter fun w => w + c ∈ B).card = U.card * B.card := by
  classical
  simp only [card_filter]
  rw [Finset.sum_comm]
  have hx : ∀ w, ∑ c, (if w + c ∈ B then 1 else 0) = B.card := fun w => by
    rw [Fintype.sum_equiv (Equiv.addLeft w) (fun c => if w + c ∈ B then 1 else 0)
      (fun v => if v ∈ B then 1 else 0) fun c => rfl, ← card_filter]
    congr 1
    ext v
    simp
  rw [Finset.sum_congr rfl fun w _ => hx w, sum_const, smul_eq_mul]

theorem exists_translate_card_ge (U B : Finset (Fin N → ZMod 2)) :
    ∃ c, U.card * B.card ≤ (U.filter fun w => w + c ∈ B).card * 2 ^ N := by
  have h := exists_le_of_sum_le (s := (univ : Finset (Fin N → ZMod 2)))
    (f := fun _ => U.card * B.card) (g := fun c => (U.filter fun w => w + c ∈ B).card * 2 ^ N)
    univ_nonempty (by
      rw [sum_const, ← sum_mul, sum_card_filter_add_mem_eq, card_univ, smul_eq_mul,
        show Fintype.card (Fin N → ZMod 2) = 2 ^ N by simp]
      exact le_of_eq (by ring))
  obtain ⟨c, -, hc⟩ := h
  exact ⟨c, hc⟩

theorem exists_translates_uncovered_le (B : Finset (Fin N → ZMod 2))
    (hB : 2 ^ N ≤ 4 * B.card) : ∀ K : ℕ, ∃ c : Fin K → (Fin N → ZMod 2),
      (univ.filter fun w => ∀ m, w + c m ∉ B).card * 4 ^ K ≤ 3 ^ K * 2 ^ N
  | 0 => ⟨Fin.elim0, by simp⟩
  | K + 1 => by
    obtain ⟨c, hc⟩ := exists_translates_uncovered_le B hB K
    set U := univ.filter fun w : Fin N → ZMod 2 => ∀ m, w + c m ∉ B
    obtain ⟨c₀, hc₀⟩ := exists_translate_card_ge U B
    refine ⟨Fin.cons c₀ c, ?_⟩
    have hU' : (univ.filter fun w => ∀ m, w + (Fin.cons c₀ c : Fin (K + 1) → _) m ∉ B) =
        U.filter fun w => w + c₀ ∉ B := by
      ext w
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, U]
      tauto
    rw [hU']
    have hsplit := card_filter_add_card_filter_not (s := U) (fun w => w + c₀ ∈ B)
    set a := (U.filter fun w => w + c₀ ∈ B).card
    set u' := (U.filter fun w => ¬ w + c₀ ∈ B).card
    have hA : (u' + a) * B.card ≤ a * 2 ^ N := by rw [add_comm, hsplit]; exact hc₀
    have hB' : (u' + a) * 2 ^ N ≤ (u' + a) * (4 * B.card) := Nat.mul_le_mul_left _ hB
    have h4 : 4 * u' * 2 ^ N ≤ 3 * U.card * 2 ^ N := by
      rw [← hsplit]
      nlinarith
    have h4' : 4 * u' ≤ 3 * U.card := Nat.le_of_mul_le_mul_right h4 (by positivity)
    calc u' * 4 ^ (K + 1) = 4 * u' * 4 ^ K := by ring
      _ ≤ 3 * U.card * 4 ^ K := Nat.mul_le_mul_right _ h4'
      _ = 3 * (U.card * 4 ^ K) := by ring
      _ ≤ 3 * (3 ^ K * 2 ^ N) := Nat.mul_le_mul_left _ hc
      _ = 3 ^ (K + 1) * 2 ^ N := by ring

theorem exists_cover_translates (hN : 1 ≤ N) (B : Finset (Fin N → ZMod 2))
    (hB : 2 ^ N ≤ 4 * B.card) : ∃ c : Fin (3 * N) → (Fin N → ZMod 2), ∀ w, ∃ m, w + c m ∈ B := by
  classical
  obtain ⟨c, hc⟩ := exists_translates_uncovered_le B hB (3 * N)
  refine ⟨c, fun w => ?_⟩
  by_contra h
  push Not at h
  have hmem : w ∈ univ.filter fun w => ∀ m, w + c m ∉ B := by simpa using h
  have h1 : 1 ≤ (univ.filter fun w => ∀ m, w + c m ∉ B).card := card_pos.2 ⟨w, hmem⟩
  have h2 : 4 ^ (3 * N) ≤ 3 ^ (3 * N) * 2 ^ N :=
    le_trans (by simpa using Nat.mul_le_mul_right (4 ^ (3 * N)) h1) hc
  have e1 : 4 ^ (3 * N) = 64 ^ N := by rw [pow_mul]; norm_num
  have e2 : 3 ^ (3 * N) * 2 ^ N = 54 ^ N := by rw [pow_mul, ← mul_pow]; norm_num
  rw [e1, e2] at h2
  have := Nat.pow_lt_pow_left (by norm_num : 54 < 64) (by omega : N ≠ 0)
  omega

variable {I J : Type*} {ι : I → Fin N → SignType} {κ : J → Fin N → SignType}

theorem colorable_facePattern [Fintype J] (hι : ∀ i, ι i ≠ 0) {t ρ K : ℕ}
    (hsize : ∀ i, N - t ≤ hammingNorm (ι i)) (hρ : 2 * ρ + t < N)
    (c : Fin K → (Fin N → ZMod 2)) (hc : ∀ w, ∃ m, hammingNorm (w + c m) ≤ ρ) :
    (SimpleGraph.addCayley (generatingSet (facePattern ι κ))).Colorable (2 * K) := by
  classical
  choose m hm using hc
  let col : (J → ZMod 2) → ZMod 2 × Fin K := fun z => (∑ j, z j, m (vertexMatrix κ *ᵥ z))
  let C : (SimpleGraph.addCayley (generatingSet (facePattern ι κ))).Coloring (ZMod 2 × Fin K) :=
    SimpleGraph.Coloring.mk col fun {z z'} hadj he => by
      rw [adj_iff] at hadj
      have h1 : ∑ j, z j = ∑ j, z' j := congrArg Prod.fst he
      have h2 : m (vertexMatrix κ *ᵥ z) = m (vertexMatrix κ *ᵥ z') := congrArg Prod.snd he
      refine add_notMem_generatingSet (t := t) (ρ := ρ) hι hsize hρ (e := ∑ j, z' j)
        (c := c (m (vertexMatrix κ *ᵥ z'))) ⟨h1, ?_⟩ ⟨rfl, hm _⟩ hadj
      rw [← h2]
      exact hm _
  have := C.colorable
  rwa [Fintype.card_prod, ZMod.card, Fintype.card_fin] at this

theorem finrank_add_minRank_le_of_fintype [Fintype I] [Fintype J]
    (A : PartialMatrix (ZMod 2) I J) (L : Submodule (ZMod 2) (J → ZMod 2))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet A) :
    finrank (ZMod 2) L + minRank A ≤ Fintype.card J := by
  classical
  have hrow : ∀ i : I, ∃ c : J → ZMod 2, ∀ x ∈ L,
      (canonicalCompletion A *ᵥ x) i = ∑ j, (if A i j = none then c j else 0) * x j := by
    intro i
    let Lj : J → (L →ₗ[ZMod 2] ZMod 2) := fun j =>
      if A i j = none then (LinearMap.proj j).comp L.subtype else 0
    let K : L →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj i).comp ((canonicalCompletion A).mulVecLin.comp L.subtype)
    have hker : ⨅ j, LinearMap.ker (Lj j) ≤ LinearMap.ker K := by
      intro x hx
      rw [Submodule.mem_iInf] at hx
      have hz : ∀ j, A i j = none → (x : J → ZMod 2) j = 0 := by
        intro j hj
        have := hx j
        simpa [Lj, hj] using this
      have hnot := hL x x.2 0 L.zero_mem
      rw [add_zero] at hnot
      rw [LinearMap.mem_ker]
      by_contra hne
      exact hnot ⟨i, hz, zmod_two_eq_one_of_ne_zero hne⟩
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (mem_span_of_iInf_ker_le_ker hker)
    refine ⟨c, fun x hx => ?_⟩
    have h1 := LinearMap.congr_fun hc ⟨x, hx⟩
    rw [LinearMap.sum_apply] at h1
    refine Eq.trans h1.symm (sum_congr rfl fun j _ => ?_)
    by_cases hj : A i j = none <;> simp [Lj, hj]
  choose c hc using hrow
  let M' : Matrix I J (ZMod 2) := fun i j =>
    canonicalCompletion A i j + (if A i j = none then c i j else 0)
  have hM' : IsCompletion A M' := by
    intro i j a h
    simp [M', canonicalCompletion, h]
  have hker : L ≤ LinearMap.ker M'.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext i
    have := hc i x hx
    simp only [mulVec, dotProduct] at this
    simp only [M', mulVec, dotProduct, add_mul, sum_add_distrib, Pi.zero_apply]
    rw [this]
    exact CharTwo.add_self_eq_zero _
  have h1 := Submodule.finrank_mono hker
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have h3 := minRank_le hM'
  have h4 : M'.rank = finrank (ZMod 2) (LinearMap.range M'.mulVecLin) := rfl
  omega

theorem minRank_le_of_isBroadcast_of_fintype [Fintype I] [Fintype J]
    (A : PartialMatrix (ZMod 2) I J) {k : ℕ} (w : (J → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (hw : IsBroadcast A w) : minRank A ≤ k := by
  have h := finrank_add_minRank_le_of_fintype A (LinearMap.ker w)
    (fun x hx y hy ⟨i, hz, h1⟩ => by
      rw [LinearMap.mem_ker] at hx hy
      have := hw i x y (hx.trans hy.symm) (fun j hj => zmod_two_eq_of_add_eq_zero (hz j hj))
      rw [mulVec_add, Pi.add_apply, this, CharTwo.add_self_eq_zero] at h1
      exact zero_ne_one h1)
  have h2 := LinearMap.finrank_range_add_finrank_ker w
  have h3 := Submodule.finrank_le (LinearMap.range w)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [Module.finrank_fin_fun] at h3
  omega

end B0162
