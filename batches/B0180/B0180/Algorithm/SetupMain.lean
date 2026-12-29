module

public import B0180.Algorithm.SetupSuffix

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def setupCommand : Command :=
  .seq (.seq setupConstants flagsCommand) (.seq positivePhase (.seq listCommand
    (.seq neighborLoop (.seq descentPrep descentCommand))))

structure SetupNumbers (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n)
    (Q base θ Y H W N capN : ℕ) (capU cap : ℕ → ℕ) : Prop where
  sizes : Sizes d n Q base
  lattice : LatticeBounds d (scl K j) Q
  constants : 2 ^ (4 * (d + 4) ^ 2) ≤ Q
  flags : (lev (latC s x (scl K j)) (2 * scl K j) + 1) * d < Q
  positive : (2 * d * positiveCount d (scl K j) + 1) * (d + 2) ≤ Q
  pairs : n * n + n < Q
  shift : d * (3 * c1B d * scl K j) ≤ Q
  upper : ∀ y ∈ earlierCenters s K j x, UpperBounds (latC s x (scl K j)) (levC s x (scl K j))
    (lev (latC s x (scl K j)) (scl K (jOf s K y))) (2 * scl K j) (radiusMultiplier d * scl K j)
    (kNorm d) θ Y H (neighborSet s x (scl K j) (scl K (jOf s K y)) (cfC s x (scl K j) y)) capU Q
  boxes : 2 * d * boxCount d (scl K j) ≤ capU 0
  boxRows : (2 * d * boxCount d (scl K j) + 1) * (d + 2) ≤ Q
  neighbor : capU d ≤ capN
  rows : (2 * d * positiveCount d (scl K j) + nNb d * capN + 1) * (d + 2) ≤ Q
  start : 2 * d * positiveCount d (scl K j) + nNb d * capN ≤ cap 0
  descent : DescentBounds (latC s x (scl K j)) (levC s x (scl K j)) (2 * scl K j)
    (radiusMultiplier d * scl K j) θ Y H (blockCuts s K j x) cap Q
  values : ∀ i ≤ levC s x (scl K j), θ + Y + sgB d * levelLength (latC s x (scl K j)) i ≤ W
  records : 3 * cap (levC s x (scl K j)) + 3 ≤ N

theorem setupOutput_of_done {θ Y H W N : ℕ} {cap : ℕ → ℕ}
    (hdb : DescentBounds (latC s x (scl K j)) (levC s x (scl K j)) (2 * scl K j)
      (radiusMultiplier d * scl K j) θ Y H (blockCuts s K j x) cap Q)
    (hW : ∀ i ≤ levC s x (scl K j), θ + Y + sgB d * levelLength (latC s x (scl K j)) i ≤ W)
    (hN : 3 * cap (levC s x (scl K j)) + 3 ≤ N) {σ : State}
    (h : DescentDone (latC s x (scl K j)) (levC s x (scl K j)) (radiusMultiplier d * scl K j)
      (blockCuts s K j x) cap (DescentReady s K j x) σ) :
    SetupOutput s K j x (BlockFrame s K j x) (radiusMultiplier d * scl K j) N W σ := by
  obtain ⟨hG, f, sg, hmono, hsegs, hrec, hent, hcap⟩ := h
  have hsm := segs_mono hmono
  refine ⟨hG.1.1.1.frame, fun i => sg (levC s x (scl K j) - i),
    fun i => sg (levC s x (scl K j) - i + 1) - sg (levC s x (scl K j) - i),
    fun i => segmentRecords (latC s x (scl K j)) i (levelLength (latC s x (scl K j)) i)
      (sg (levC s x (scl K j) - i)) f, ⟨hG.1.1.2.2.2, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, fun i hi u hu => ?_, fun i hi => ?_⟩⟩
  · have := hent (levC s x (scl K j) - i) (by omega)
    rwa [Nat.sub_sub_self hi] at this
  · exact hG.1.2 i (hi.trans (lev_mono _ (by omega)))
  · exact hG.1.1.1.tables i (Nat.lt_succ_of_le (hi.trans (lev_mono _ (by omega))))
  · have := hrec (levC s x (scl K j) - i) (by omega)
    rwa [Nat.sub_sub_self hi] at this
  · exact segment_records_image (hsegs (levC s x (scl K j) - i) (by omega))
      (hmono _ (by omega))
  · have hmem := (hsegs (levC s x (scl K j) - i) (by omega)).mem
      (u := sg (levC s x (scl K j) - i) + u) (by omega) (by omega)
    obtain ⟨-, hth, hy⟩ := hdb.rows _ (by omega) _ hmem
    rw [Nat.sub_sub_self hi] at hy
    have hW' := hW i hi
    have hq := entry_le hy (f (sg (levC s x (scl K j) - i) + u)).2.1
    have hth' : |(f (sg (levC s x (scl K j) - i) + u)).2.2| ≤ (θ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hth
    simp only [segmentRecords, cutRecord]
    have hW'' : (θ : ℤ) + Y + ((sgB d * levelLength (latC s x (scl K j)) i : ℕ) : ℤ) ≤ W := by
      exact_mod_cast hW'
    have hs0 : (0 : ℤ) ≤ ((sgB d * levelLength (latC s x (scl K j)) i : ℕ) : ℤ) := by positivity
    obtain ⟨hq1, hq2⟩ := abs_le.1 hq
    obtain ⟨ht1, ht2⟩ := abs_le.1 hth'
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · have h1 := hsm (levC s x (scl K j) - i + 1) (levC s x (scl K j) + 1) (by omega) le_rfl
    have h2 := hmono (levC s x (scl K j) - i) (by omega)
    omega

end B0180.Ram
