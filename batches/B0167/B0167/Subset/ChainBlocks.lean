module

public import B0167.Subset.ChainCoupling

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def levelDensity (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (B : Finset (Fin n))
    (i : ℕ) (ω : Fin (J + 1) → Fin n) : ℝ :=
  if hi : i ≤ J then (n : ℝ) / m * ∑ x ∈ B, kernelProd T i x (ω ⟨i, by omega⟩) else 0

variable {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {B : Finset (Fin n)}

theorem levelDensity_congr {i : ℕ} {ω ω' : Fin (J + 1) → Fin n} (h : BlockEq i ω ω') :
    levelDensity J T m B i ω = levelDensity J T m B i ω' := by
  unfold levelDensity
  split_ifs with hi
  · rw [h ⟨i, by omega⟩ le_rfl]
  · rfl

theorem levelDensity_nonneg (hT : IsStochasticFrom T J) (i : ℕ) (ω : Fin (J + 1) → Fin n) :
    0 ≤ levelDensity J T m B i ω := by
  unfold levelDensity
  split_ifs with hi
  · have hT' : IsStochasticFrom T i := fun k hk hki => hT k hk (by omega)
    obtain ⟨h0, -, -⟩ := kernelProd_facts i hT'
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h0 _ _)
  · exact le_rfl

theorem stepCost_congr (v : Fin n → Pt n) {i : ℕ} {ω ω' : Fin (J + 1) → Fin n}
    (h : BlockEq i ω ω') : stepCost v J i ω = stepCost v J i ω' := by
  unfold stepCost stepDist
  split_ifs with hi
  · rw [h ⟨i, by omega⟩ le_rfl, h ⟨i + 1, by omega⟩ (by simp)]
  · rfl

theorem blockSum_chainLaw_eq (hT : IsStochasticFrom T J) {i : ℕ} (hi : i ≤ J)
    (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) i (chainLaw J T) ω = blockFactor J T i ω := by
  have hT' : IsStochasticFrom T i := fun k hk hki => hT k hk (by omega)
  obtain ⟨-, -, h2⟩ := kernelProd_facts i hT'
  have h := blockSum_chain T hi (fun _ => (1 : ℝ)) ω
  simp only [one_mul, h2] at h
  rw [← h]

theorem blockFactor_nonneg (hT : IsStochasticFrom T J) {i : ℕ} (hi : i ≤ J)
    (ω : Fin (J + 1) → Fin n) : 0 ≤ blockFactor J T i ω := by
  rw [← blockSum_chainLaw_eq hT hi ω]
  exact blockSum_nonneg (chainLaw_nonneg J T hT) ω

theorem blockSum_source_sub_eq (hT : IsStochasticFrom T J) {i : ℕ} (hi : i ≤ J)
    (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) i (fun x => subsetSource J T m B x - doubleLaw J T x) ω =
      (levelDensity J T m B i ω - 2) * blockFactor J T i ω := by
  have hT' : IsStochasticFrom T i := fun k hk hki => hT k hk (by omega)
  obtain ⟨-, -, h2⟩ := kernelProd_facts i hT'
  rw [source_sub_double_eq,
    blockSum_chain T hi (fun y => (n : ℝ) / m * (if y ∈ B then 1 else 0) - 2) ω]
  congr 1
  unfold levelDensity
  rw [dite_eq_left hi]
  have e : ∀ x, ((n : ℝ) / m * (if x ∈ B then 1 else 0) - 2) * kernelProd T i x (ω ⟨i, by omega⟩)
      = (n : ℝ) / m * (if x ∈ B then kernelProd T i x (ω ⟨i, by omega⟩) else 0) -
        2 * kernelProd T i x (ω ⟨i, by omega⟩) := fun x => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

theorem sub_min_eq_max (S C : ℝ) : S - min S C = max (S - C) 0 := by
  rcases le_total S C with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

theorem max_mul_nonneg (a U : ℝ) (hU : 0 ≤ U) : max (a * U) 0 = max a 0 * U := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hU), max_eq_right h, zero_mul]
  · rw [max_eq_left (mul_nonneg h hU), max_eq_left h]

theorem blockSum_sourceMass_succ_chain (hT : IsStochasticFrom T J) {i : ℕ} (hi : i ≤ J)
    (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) i
        (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1)) ω =
      max (levelDensity J T m B i ω - 2) 0 * blockFactor J T i ω := by
  have hs₀ := source_nonneg hT m B
  have hc₀ := doubleLaw_nonneg hT (J := J)
  rw [blockSum_sourceMass_succ hs₀ hc₀ i ω]
  unfold matchedMass
  rw [sub_min_eq_max, blockSum_sub_invariant hs₀ hc₀ i ω, blockSum_source_sub_eq hT hi ω,
    max_mul_nonneg _ _ (blockFactor_nonneg hT hi ω)]

theorem sum_stepCost_mul_sourceMass (v : Fin n → Pt n) (hT : IsStochasticFrom T J) {i : ℕ}
    (hi : i < J) :
    ∑ ω, stepCost v J i ω *
        sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω =
      ∑ ω, stepCost v J i ω * max (levelDensity J T m B i ω - 2) 0 * chainLaw J T ω := by
  refine sum_eq_of_blockSum_eq (Bk := chainBlocks n J) (h := i) fun ω => ?_
  rw [blockSum_mul_const _ (stepCost v J i) (fun x y hxy => stepCost_congr v hxy) ω,
    blockSum_sourceMass_succ_chain hT hi.le ω]
  have e : (fun x => stepCost v J i x * max (levelDensity J T m B i x - 2) 0 * chainLaw J T x) =
      fun x => (stepCost v J i x * max (levelDensity J T m B i x - 2) 0) * chainLaw J T x := rfl
  rw [e, blockSum_mul_const _ (fun x => stepCost v J i x * max (levelDensity J T m B i x - 2) 0)
    (fun x y hxy => by rw [stepCost_congr v hxy, levelDensity_congr hxy]) ω,
    blockSum_chainLaw_eq hT hi.le ω]
  ring

theorem blockSum_sourceMass_chain (hT : IsStochasticFrom T J) {k : ℕ} (hk : k + 1 ≤ J)
    (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) (k + 1)
        (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (k + 1)) ω =
      blockSum (chainBlocks n J) (k + 1)
        (fun x => max (levelDensity J T m B k x - 2) 0 * chainLaw J T x) ω := by
  refine blockSum_succ_congr (fun ω' => ?_) ω
  rw [blockSum_sourceMass_succ_chain hT (by omega) ω',
    blockSum_mul_const _ (fun x => max (levelDensity J T m B k x - 2) 0)
      (fun x y hxy => by rw [levelDensity_congr hxy]) ω',
    blockSum_chainLaw_eq hT (by omega) ω']

theorem capacityMass_le_init (hT : IsStochasticFrom T J) :
    ∀ h ω, capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω ≤
      doubleLaw J T ω := by
  have hs₀ := source_nonneg hT m B
  have hc₀ := doubleLaw_nonneg hT (J := J)
  intro h
  induction h with
  | zero => intro ω; exact le_rfl
  | succ h ih =>
    intro ω
    have hm := (masses_nonneg (Bk := chainBlocks n J) hs₀ hc₀) h
    have hμ := matchedMass_nonneg (Bk := chainBlocks n J) hs₀ hc₀ h ω
    have h1 := div_blockSum_mem hμ (min_le_right _ _ :
      matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω ≤ _)
    rw [capacityMass_succ]
    have := (hm ω).2
    have h2 : capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω *
        (1 - matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω /
          blockSum (chainBlocks n J) h
            (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω) ≤
        capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω := by
      nlinarith [h1.1]
    exact h2.trans (ih ω)

end

end B0167
