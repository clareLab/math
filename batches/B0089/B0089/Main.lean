module

public import B0089.LocalUpper
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds Finset

theorem linearLengthSpaceRange : Statements.LinearLengthSpaceRange := by
  refine ⟨?_, ?_⟩
  · refine ⟨threshold 1, factor 1 + Batch.stepLength 1, threshold_pos 1, ?_⟩
    intro r n hr hheight
    have hn := hr.trans_le hheight
    rw [substitutedPebblingFormula_eq 1 hr hn]
    intro Q
    obtain ⟨lo, hi, width⟩ := dimensions (by decide : 0 < 1) hr hn
    refine ⟨⟨lo, hi⟩, width, fun _ _ _ => baseline (by decide), ?_, ?_⟩
    · intro s hspace wide
      have pos := (threshold_pos 1).trans_le hspace
      obtain ⟨d, l, path, bound⟩ := upper (hr := hr) (hn := hn) (by omega) hspace
      exact ⟨fun _ _ => resolution_lower pos wide hheight, d, l, path,
        bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
    · obtain ⟨d, l, h, bound⟩ := upper_linear 1 hr hn
      rw [Nat.mul_comm (threshold 1)]
      rw [Nat.mul_comm] at bound
      exact ⟨d, l, h, bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩
  · intro k A r s n hk ha b small hheight d l h
    have hr : 0 < r := by omega
    have pos : 0 < 32 * A * (2 * r + 1) ^ 3 * (b + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha)
        (Nat.pow_pos (by omega : 0 < 2 * r + 1))) (by omega)
    have hn : 0 < n := pos.trans_le hheight
    rw [substitutedPebblingFormula_eq k hr hn] at h
    have e : intervalHeight A (2*r+1) k s =
        32 * A * (2*r+1)^3 * (supportBound k (k+1) s + 1) := by
      unfold intervalHeight
      ring
    have height := e.trans_le hheight
    refine ⟨?_, source_downloads h⟩
    have := downloads_gt_of_supportBound_lt hk ha hr hn small height h
    rwa [Nat.mul_comm n r] at this

theorem longSensitiveInterval : Statements.LongSensitiveInterval := by
  intro k hk
  refine ⟨threshold k, 3 * Batch.stepLength k, ?_, ?_⟩
  · intro r n hr hn
    rw [substitutedPebblingFormula_eq k hr hn]
    exact resolution_upper k hr hn
  · intro A m r s n ha hm hr b hheight
    have pos : 0 < 32 * A * m ^ 3 * (b + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.pow_pos hm)) (by omega)
    have hn : 0 < n := pos.trans_le hheight
    rw [substitutedPebblingFormula_eq k hr hn]
    intro T hdownloads
    have e : intervalHeight A m k s = 32 * A * m ^ 3 * (supportBound k (k+1) s + 1) := by
      unfold intervalHeight
      ring
    have height := e.trans_le hheight
    obtain ⟨a, c, H, keep, count, long⟩ :=
      long_interval ha hm hk hr hn height T (by rwa [Nat.mul_comm n r])
    refine ⟨a, c, H, keep.order, keep.le_last, keep.chains, count, ?_, ?_⟩
    · rwa [Nat.mul_comm r n]
    · intro t at' tc
      exact ⟨keep.card_le hk at' tc, keep.sensitive t at' tc⟩

theorem finalSegmentDepth : Statements.FinalSegmentDepth := by
  intro k hk
  refine ⟨localSpace k 1, 8 * Batch.stepLength k, ?_, ?_⟩
  · intro r n hr hheight
    have hn : 0 < n := hr.trans hheight
    obtain ⟨S, done, hlength, valid⟩ := local_upper k hr hheight
    rw [substitutedPebblingFormula_eq k hr hn]
    refine ⟨(S.toRefutation done).raiseSpace (localSpace_bounds k hr).2, ?_, ?_⟩
    · change S.length S.last ≤ _
      rwa [Nat.mul_comm r n]
    · intro t ht
      obtain ⟨i, loc⟩ := valid t ht
      exact ⟨i, fun j y _ hy _ key => loc.index_eq hy key⟩
  · intro A m r s n ha hm hr b hheight
    have pos : 0 < 8 * A * m ^ 2 * (b + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.pow_pos hm)) (by omega)
    have hn : 0 < n := pos.trans_le hheight
    rw [substitutedPebblingFormula_eq k hr hn]
    intro T hdownloads
    have e : finalDepth A m k s = 8 * A * m ^ 2 * (supportBound k (k+1) s + 1) := by
      unfold finalDepth
      ring
    have depth := e.trans_le hheight
    obtain ⟨a, c, H, keep, count, long⟩ :=
      final_segment_interval ha hm hk hr hn depth T (by rwa [Nat.mul_comm n r])
    refine ⟨a, c, H, keep.order, keep.le_last, keep.chains, count, long, ?_⟩
    intro t at' tc
    refine ⟨keep.card_le hk at' tc, fun i hi => ?_⟩
    obtain ⟨y, sy, yb, sens⟩ := keep.sensitive t at' tc i hi
    refine ⟨y, ?_, yb, sens⟩
    rwa [e] at sy

end B0089
