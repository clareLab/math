module

public import B0191.Thompson.FiniteWords
public import B0191.Thompson.InjectiveWalks
public import B0190.Groups.SoficCombination
public import B0191.Thompson.Obstruction

@[expose] public section

namespace B0191

universe v

open B0190 (IsApproximation isSofic_of_separating)
open Statements
open B0062.Statements (IsSofic)
open B0062 (hammingDist fixCount)

noncomputable section

theorem exists_bound (g : wordStabilizer) : ∃ K : ℕ,
    IsBoundedPrefixReplacement (wordAction g) K ∧
      IsBoundedPrefixReplacement (wordAction g)⁻¹ K := by
  obtain ⟨K₁, h₁⟩ := exists_shift_bound g
  obtain ⟨K₂, h₂⟩ := exists_shift_bound g⁻¹
  refine ⟨K₁ + K₂, ⟨wordAction_nil g, fun w => ?_⟩, ⟨?_, fun w => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h₁ w
    exact ⟨by omega, fun u hu => h2 u (by omega)⟩
  · rw [← map_inv]
    exact wordAction_nil g⁻¹
  · obtain ⟨h1, h2⟩ := h₂ w
    rw [← map_inv]
    exact ⟨by omega, fun u hu => h2 u (by omega)⟩

def replacementBound (g : wordStabilizer) : ℕ := Classical.choose (exists_bound g)

theorem replacementBound_spec (g : wordStabilizer) :
    IsBoundedPrefixReplacement (wordAction g) (replacementBound g) ∧
      IsBoundedPrefixReplacement (wordAction g)⁻¹ (replacementBound g) :=
  Classical.choose_spec (exists_bound g)

variable {n : ℕ}

theorem relabel_injOn (g : wordStabilizer) :
    Set.InjOn (relabel (n := n) (wordAction g)⁻¹ (replacementBound g))
      {z | IsInjectiveToDepth z (4 * replacementBound g)} := by
  intro z hz z' hz' h
  have hinv : IsBoundedPrefixReplacement ((wordAction g)⁻¹)⁻¹ (replacementBound g) := by
    rw [inv_inv]
    exact (replacementBound_spec g).1
  exact relabel_injective_of_depth (replacementBound_spec g).2 hinv le_rfl hz hz' le_rfl h

open Classical in
def graphModel (n : ℕ) (g : wordStabilizer) : Equiv.Perm (BinaryGraph n) :=
  if g = 1 then 1 else
    Equiv.extendSubtype (Equiv.Set.imageOfInjOn _ _ (relabel_injOn (n := n) g))

theorem graphModel_one : graphModel n 1 = 1 := by
  rw [graphModel, ite_eq_left rfl]

theorem graphModel_apply {g : wordStabilizer} {z : BinaryGraph n}
    (hz : IsInjectiveToDepth z (4 * replacementBound g)) :
    graphModel n g z = relabel (wordAction g)⁻¹ (replacementBound g) z := by
  by_cases hg : g = 1
  · rw [graphModel, ite_eq_left hg, hg, map_one, inv_one, relabel_one]
    rfl
  · rw [graphModel, ite_eq_right hg]
    classical
    rw [Equiv.extendSubtype_apply_of_mem
      (Equiv.Set.imageOfInjOn _ _ (relabel_injOn (n := n) g)) z hz]
    rfl

theorem graphModel_mul {g h : wordStabilizer} {z : BinaryGraph n} {r : ℕ}
    (hr : 6 * (replacementBound g + replacementBound h + replacementBound (g * h)) ≤ r)
    (hz : IsInjectiveToDepth z r) :
    graphModel n (g * h) z = graphModel n g (graphModel n h z) := by
  set K := replacementBound g + replacementBound h + replacementBound (g * h) with hK
  have hg := replacementBound_spec g
  have hh := replacementBound_spec h
  have hgh := replacementBound_spec (g * h)
  have hzh : IsInjectiveToDepth z (4 * replacementBound h) := hz.mono (by omega)
  have hzgh : IsInjectiveToDepth z (4 * replacementBound (g * h)) := hz.mono (by omega)
  have hz' : IsInjectiveToDepth (relabel (wordAction h)⁻¹ (replacementBound h) z)
      (4 * replacementBound g) :=
    (isInjectiveToDepth_relabel hh.2 hz (by omega)).mono (by omega)
  rw [graphModel_apply hzgh, graphModel_apply hzh, graphModel_apply hz']
  refine (relabel_relabel hg.2 hh.2 hgh.2 ?_ (K := K) (by omega) (by omega) (by omega)
    (fun y => ?_) hz hr).symm
  · rw [inv_inv]
    exact hgh.1.mono (by omega)
  · rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]

open Classical in
def movedWord (g : wordStabilizer) : List Bool :=
  if h : ∃ y : List Bool, wordAction g y ≠ y then wordAction g h.choose else []

theorem inv_movedWord {g : wordStabilizer} (hg : g ≠ 1) :
    (wordAction g)⁻¹ (movedWord g) ≠ movedWord g := by
  have hex : ∃ y : List Bool, wordAction g y ≠ y := by
    by_contra hne
    exact hg (wordAction_injective (by
      rw [map_one]
      exact Equiv.ext fun y => not_not.1 fun h => hne ⟨y, h⟩))
  have h2 : (wordAction g)⁻¹ (wordAction g hex.choose) = hex.choose :=
    (wordAction g).symm_apply_apply _
  rw [movedWord, dite_eq_left hex, h2]
  exact fun h => hex.choose_spec h.symm

theorem graphModel_ne {g : wordStabilizer} (hg : g ≠ 1) {z : BinaryGraph n} {r : ℕ}
    (hr : (movedWord g).length + 4 * replacementBound g ≤ r) (hz : IsInjectiveToDepth z r) :
    graphModel n g z ≠ z := by
  rw [graphModel_apply (hz.mono (by omega))]
  exact relabel_ne (replacementBound_spec g).2 hz (by omega) (inv_movedWord hg) (by omega)

theorem le_sum_sum {ι : Type*} (F : Finset ι) (f : ι → ι → ℕ) {a b : ι} (ha : a ∈ F)
    (hb : b ∈ F) : f a b ≤ ∑ x ∈ F, ∑ y ∈ F, f x y :=
  (Finset.single_le_sum (f := fun y => f a y) (fun _ _ => Nat.zero_le _) hb).trans
    (Finset.single_le_sum (f := fun x => ∑ y ∈ F, f x y) (fun _ _ => Nat.zero_le _) ha)

theorem exists_graphModel (F : Finset wordStabilizer) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (σ : wordStabilizer → Equiv.Perm (Fin m)), IsApproximation F ε σ ∧
      ∀ g ∈ F, g ≠ 1 → (fixCount (σ g) : ℝ) ≤ ε * m := by
  classical
  set r := ∑ g ∈ F, ∑ h ∈ F, (6 * (replacementBound g + replacementBound h +
    replacementBound (g * h)) + ((movedWord g).length + 4 * replacementBound g))
  have hr : ∀ {g h : wordStabilizer}, g ∈ F → h ∈ F →
      6 * (replacementBound g + replacementBound h + replacementBound (g * h)) +
        ((movedWord g).length + 4 * replacementBound g) ≤ r :=
    fun hg hh => le_sum_sum F (fun g h => 6 * (replacementBound g + replacementBound h +
      replacementBound (g * h)) + ((movedWord g).length + 4 * replacementBound g)) hg hh
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ (r + 1) * 2 ^ (r + 1) / ε)
  have hBad : ((Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveToDepth z r).card : ℝ)
      ≤ ε * Fintype.card (BinaryGraph n) := by
    have h1 : (((Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveToDepth z r).card *
        (n + 1) : ℕ) : ℝ) ≤
        ((2 ^ (r + 1) * 2 ^ (r + 1) * Fintype.card (BinaryGraph n) : ℕ) : ℝ) := by
      exact_mod_cast card_not_injectiveToDepth_le r
    push_cast at h1
    have hc : (0 : ℝ) ≤ Fintype.card (BinaryGraph n) := Nat.cast_nonneg _
    have hX : (2 : ℝ) ^ (r + 1) * 2 ^ (r + 1) ≤ ε * (n + 1) := by
      rw [div_lt_iff₀ hε] at hn
      linarith
    have hpos : (0 : ℝ) < n + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc ((Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveToDepth z r).card : ℝ) *
          (n + 1) ≤ (2 : ℝ) ^ (r + 1) * 2 ^ (r + 1) * Fintype.card (BinaryGraph n) := h1
      _ ≤ ε * (n + 1) * Fintype.card (BinaryGraph n) := mul_le_mul_of_nonneg_right hX hc
      _ = ε * Fintype.card (BinaryGraph n) * (n + 1) := by ring
  set e := Fintype.equivFin (BinaryGraph n)
  refine ⟨Fintype.card (BinaryGraph n), fun g => e.permCongr (graphModel n g), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Fintype.card_pos
  · show e.permCongr (graphModel n 1) = 1
    rw [graphModel_one]
    ext x
    simp
  · intro g hg h hh
    show (B0062.hammingDist (e.permCongr (graphModel n (g * h)))
      (e.permCongr (graphModel n g) * e.permCongr (graphModel n h)) : ℝ) ≤ _
    rw [← Equiv.permCongr_mul, B0062.hammingDist_permCongr]
    refine le_trans ?_ hBad
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hzr => hz.2 ?_⟩
    rw [Equiv.Perm.mul_apply]
    exact graphModel_mul (le_trans (by omega) (hr hg hh)) hzr
  · intro g hg hg1
    show (fixCount (e.permCongr (graphModel n g)) : ℝ) ≤ _
    rw [B0062.fixCount_permCongr]
    refine le_trans ?_ hBad
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hzr => graphModel_ne hg1 ?_ hzr hz.2⟩
    exact le_trans (by omega) (hr hg hg)

theorem isSofic_wordStabilizer : IsSofic wordStabilizer := by
  refine isSofic_of_separating fun F g hg hg1 => ⟨1 / 2, by norm_num, fun ε hε => ?_⟩
  obtain ⟨m, σ, hσ, hfix⟩ := exists_graphModel F (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨m, σ, ⟨hσ.1, hσ.2.1, fun a ha b hb => (hσ.2.2 a ha b hb).trans ?_⟩, ?_⟩
  · gcongr
    exact min_le_left _ _
  · refine (hfix g hg hg1).trans ?_
    have : min ε (1 / 2) ≤ 1 - 1 / 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact min_le_right _ _
    gcongr

theorem isSofic_thompsonV : IsSofic thompsonV :=
  B0190.isSofic_of_injective wordStabilizerEmbedding wordStabilizerEmbedding_injective
    isSofic_wordStabilizer

theorem thompsonSofic : ThompsonSofic :=
  ⟨thompsonV_fg, isSofic_thompsonV⟩

theorem thompsonObstruction_of_normalCentralizer (hT : NormalCentralizer) :
    ThompsonObstruction.{v} :=
  thompsonObstruction_of hT isSofic_thompsonV

end

end B0191
