module

public import B0080.Embedding.WreathProduct
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0080

noncomputable section

open Multiplicative

variable {F : Type*} [Group F]

theorem powerSequence_mem_periodicSubgroup (N : Subgroup F) [N.Normal] (q : ℕ) (hq : N.index ∣ q)
    (s : F) : powerSequence F s ∈ periodicSubgroup F N q := by
  intro t₁ t₂ ht
  obtain ⟨m, hm⟩ := ht
  have hs : (s : F ⧸ N) ^ (q : ℤ) = 1 := by
    obtain ⟨r, hr⟩ := hq
    have h1 : (s : F ⧸ N) ^ N.index = 1 := pow_card_eq_one'
    rw [zpow_natCast, hr, pow_mul, h1, one_pow]
  show ((s ^ toAdd t₁ : F) : F ⧸ N) = ((s ^ toAdd t₂ : F) : F ⧸ N)
  rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, show toAdd t₁ = toAdd t₂ + q * m by omega,
    zpow_add, zpow_mul, hs, one_zpow, mul_one]

theorem wreathSubgroup_le_periodicSubgroup (S : Finset F) (N : Subgroup F) [N.Normal] (q : ℕ)
    (hq : N.index ∣ q) : wreathSubgroup S ≤ periodicSubgroup F N q := by
  rw [wreathSubgroup, Subgroup.closure_le]
  intro w hw
  simp only [generatingSet, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe] at hw
  rcases hw with rfl | ⟨s, -, rfl⟩
  · intro t₁ t₂ _
    rfl
  · exact powerSequence_mem_periodicSubgroup N q hq s

def residualSubgroup (S : Finset F) (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q]
    (hq : N.index ∣ q) : Subgroup (wreathSubgroup S) :=
  ((reduction F N q).comp (Subgroup.inclusion (wreathSubgroup_le_periodicSubgroup S N q hq))).ker

theorem mem_residualSubgroup (S : Finset F) (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q]
    (hq : N.index ∣ q) (w : wreathSubgroup S) :
    w ∈ residualSubgroup S N q hq ↔ (q : ℤ) ∣ toAdd w.1.right ∧ ∀ t, w.1.left t ∈ N := by
  rw [residualSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply, reduction_eq_one_iff]
  rfl

instance (S : Finset F) (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q] (hq : N.index ∣ q) :
    (residualSubgroup S N q hq).Normal := by
  unfold residualSubgroup
  infer_instance

theorem index_residualSubgroup_dvd (S : Finset F) (N : Subgroup F) [N.Normal] (q : ℕ) [NeZero q]
    (hq : N.index ∣ q) :
    (residualSubgroup S N q hq).index ∣ N.index ^ q * q := by
  rw [residualSubgroup, Subgroup.index_ker]
  have h := Subgroup.card_subgroup_dvd_card ((reduction F N q).comp
    (Subgroup.inclusion (wreathSubgroup_le_periodicSubgroup S N q hq))).range
  rwa [RegularWreathProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h

theorem eq_zero_of_forall_dvd {p : ℕ} (hp : p.Prime) {c : ℕ → Subgroup F}
    (hidx : ∀ j, ∃ e, (c j).index = p ^ e) {n : ℤ}
    (h : ∀ j, ((p ^ j * (c j).index : ℕ) : ℤ) ∣ n) : n = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h n.natAbs)
  rw [Int.natAbs_natCast]
  obtain ⟨e, he⟩ := hidx n.natAbs
  rw [he]
  calc n.natAbs < p ^ n.natAbs := Nat.lt_pow_self hp.one_lt
    _ ≤ p ^ n.natAbs * p ^ e := Nat.le_mul_of_pos_right _ (pow_pos hp.pos e)

theorem exists_residualChain {S : Finset F} (hS : Subgroup.closure (S : Set F) = ⊤) {p : ℕ}
    (hp : p.Prime) {c : ℕ → Subgroup F} (hc : IsResidualChain c)
    (hidx : ∀ j, ∃ e, (c j).index = p ^ e) :
    ∃ L : ℕ → Subgroup (wreathSubgroup S), IsResidualChain L ∧
      (∀ j, ∃ e, (L j).index = p ^ e) ∧ (∀ j, (L j).comap (diagonalEmbedding hS) = c j) ∧
      ⨅ j, ((diagonalEmbedding hS).range ⊔ L j) = (diagonalEmbedding hS).range := by
  have hn := hc.1
  have hq : ∀ j, NeZero (p ^ j * (c j).index) := fun j => ⟨by
    obtain ⟨e, he⟩ := hidx j
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  let L : ℕ → Subgroup (wreathSubgroup S) := fun j =>
    residualSubgroup S (c j) (p ^ j * (c j).index) (dvd_mul_left _ _)
  have hmem : ∀ j w, w ∈ L j ↔
      ((p ^ j * (c j).index : ℕ) : ℤ) ∣ toAdd w.1.right ∧ ∀ t, w.1.left t ∈ c j :=
    fun j w => mem_residualSubgroup S (c j) _ _ w
  have hLn : ∀ j, (L j).Normal := fun j => by
    show (residualSubgroup S (c j) (p ^ j * (c j).index) (dvd_mul_left _ _)).Normal
    infer_instance
  have hidxL : ∀ j, ∃ e, (L j).index = p ^ e := by
    intro j
    obtain ⟨e, he⟩ := hidx j
    have h := index_residualSubgroup_dvd S (c j) (p ^ j * (c j).index) (dvd_mul_left _ _)
    have hpow : (c j).index ^ (p ^ j * (c j).index) * (p ^ j * (c j).index) =
        p ^ (e * (p ^ j * p ^ e) + (j + e)) := by
      rw [he, ← pow_mul, ← pow_add, ← pow_add]
    rw [hpow] at h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨k, hk⟩
  have hfull : ∀ w : wreathSubgroup S, (∀ j, w ∈ (diagonalEmbedding hS).range ⊔ L j) →
      w.1.right = 1 ∧ ∀ t, w.1.left t = w.1.left 1 := by
    intro w hw
    have hj : ∀ j, ((p ^ j * (c j).index : ℕ) : ℤ) ∣ toAdd w.1.right ∧
        ∀ t, (w.1.left 1)⁻¹ * w.1.left t ∈ c j := by
      intro j
      have h := hw j
      rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at h
      obtain ⟨_, ⟨f, rfl⟩, y, hy, rfl⟩ := h
      rw [SetLike.mem_coe, hmem] at hy
      refine ⟨?_, fun t => ?_⟩
      · simpa [diagonalEmbedding_val, constDiagonal_right] using hy.1
      · have e1 : ((diagonalEmbedding hS f * y : wreathSubgroup S) : F ≀ᵣ Multiplicative ℤ).left t =
            f * y.1.left t := by
          simp [diagonalEmbedding_val, constDiagonal_left, constDiagonal_right]
        have e2 : ((diagonalEmbedding hS f * y : wreathSubgroup S) : F ≀ᵣ Multiplicative ℤ).left 1 =
            f * y.1.left 1 := by
          simp [diagonalEmbedding_val, constDiagonal_left, constDiagonal_right]
        rw [e1, e2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact (c j).mul_mem ((c j).inv_mem (hy.2 1)) (hy.2 t)
    refine ⟨?_, fun t => ?_⟩
    · have h0 := eq_zero_of_forall_dvd hp hidx (fun j => (hj j).1)
      exact Multiplicative.toAdd.injective (by rw [h0, toAdd_one])
    · have h1 : (w.1.left 1)⁻¹ * w.1.left t ∈ ⨅ j, c j := Subgroup.mem_iInf.mpr fun j => (hj j).2 t
      rw [hc.2.2.2, Subgroup.mem_bot, inv_mul_eq_one] at h1
      exact h1.symm
  refine ⟨L, ⟨hLn, fun j => ?_, ?_, ?_⟩, hidxL, fun j => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hidxL j
    exact ⟨by rw [he]; exact pow_ne_zero _ hp.ne_zero⟩
  · refine antitone_nat_of_succ_le fun j => ?_
    intro w hw
    rw [hmem] at hw ⊢
    refine ⟨dvd_trans ?_ hw.1, fun t => hc.2.2.1 (Nat.le_succ j) (hw.2 t)⟩
    exact Int.natCast_dvd_natCast.mpr (mul_dvd_mul (pow_dvd_pow p (Nat.le_succ j))
      (Subgroup.index_dvd_of_le (hc.2.2.1 (Nat.le_succ j))))
  · rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    rw [Subgroup.mem_iInf] at hw
    have hr : w.1.right = 1 := by
      have h0 := eq_zero_of_forall_dvd hp hidx (fun j => ((hmem j w).mp (hw j)).1)
      exact Multiplicative.toAdd.injective (by rw [h0, toAdd_one])
    have hl : ∀ t, w.1.left t = 1 := by
      intro t
      have h1 : w.1.left t ∈ ⨅ j, c j := Subgroup.mem_iInf.mpr fun j => ((hmem j w).mp (hw j)).2 t
      rwa [hc.2.2.2, Subgroup.mem_bot] at h1
    apply Subtype.ext
    ext t
    · exact hl t
    · exact hr
  · ext f
    rw [Subgroup.mem_comap, hmem]
    constructor
    · intro h
      exact h.2 1
    · intro h
      exact ⟨by simp [diagonalEmbedding_val, constDiagonal_right], fun _ => h⟩
  · apply le_antisymm
    · intro w hw
      rw [Subgroup.mem_iInf] at hw
      obtain ⟨hr, hl⟩ := hfull w hw
      refine ⟨w.1.left 1, Subtype.ext ?_⟩
      ext t
      · exact (hl t).symm
      · exact hr.symm
    · exact le_iInf fun j => le_sup_left

end

end B0080
