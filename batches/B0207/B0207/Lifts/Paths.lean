module

public import B0207.Lifts.System
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology Statements
open scoped RealInnerProductSpace

section Parts

variable {I J : Type*} {κ : J → ℕ}

def hPart (L : BlockLift I J κ) : PiLp 2 fun β : I × J => BlockHilbert (κ β.2) :=
  WithLp.toLp 2 fun β => (L β).1

def ellPart (L : BlockLift I J κ) : EuclideanSpace ℝ (I × J) :=
  WithLp.toLp 2 fun β => listLOneNorm (L β).2

theorem hPart_liftAdd (L L' : BlockLift I J κ) :
    hPart (liftAdd L L') = hPart L + hPart L' := rfl

theorem ellPart_liftAdd (L L' : BlockLift I J κ) :
    ellPart (liftAdd L L') = ellPart L + ellPart L' := by
  refine PiLp.ext fun β => ?_
  simp only [ellPart, liftAdd, PiLp.toLp_apply, PiLp.add_apply, listLOneNorm_append]

theorem hPart_liftSmul (c : ℝ) (L : BlockLift I J κ) :
    hPart (liftSmul c L) = c • hPart L := rfl

theorem ellPart_liftSmul_neg_one (L : BlockLift I J κ) :
    ellPart (liftSmul (-1) L) = ellPart L := by
  refine PiLp.ext fun β => ?_
  simp only [ellPart, liftSmul, PiLp.toLp_apply, listLOneNorm_smulPoints, abs_neg, abs_one,
    one_mul]

theorem norm_liftPair_liftSmul_neg_one [Fintype I] [Fintype J] (L : BlockLift I J κ) :
    ‖liftPair (liftSmul (-1) L)‖ = ‖liftPair L‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [norm_liftPair_apply_sq, norm_liftPair_apply_sq]
  simp only [liftSmul, listLOneNorm_smulPoints, abs_neg, abs_one, one_mul, neg_smul, one_smul,
    norm_neg]

theorem norm_parts_sub_le [Fintype I] [Fintype J] (L L' : BlockLift I J κ) (t : ℝ) :
    ‖hPart L - t • hPart L'‖ ≤ ‖liftPair L - t • liftPair L'‖ ∧
      ‖ellPart L - t • ellPart L'‖ ≤ ‖liftPair L - t • liftPair L'‖ := by
  have hβ : ∀ β, ‖(liftPair L - t • liftPair L') β‖ ^ 2 =
      ‖(L β).1 - t • (L' β).1‖ ^ 2 + (listLOneNorm (L β).2 - t * listLOneNorm (L' β).2) ^ 2 := by
    intro β
    simp only [liftPair, PiLp.sub_apply, PiLp.smul_apply]
    rw [← WithLp.toLp_smul, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : ‖liftPair L - t • liftPair L'‖ ^ 2 = ∑ β, (‖(L β).1 - t • (L' β).1‖ ^ 2 +
      (listLOneNorm (L β).2 - t * listLOneNorm (L' β).2) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun β _ => hβ β
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hsq, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun β _ => ?_
    simp only [hPart, PiLp.sub_apply, PiLp.smul_apply]
    nlinarith [sq_nonneg (listLOneNorm (L β).2 - t * listLOneNorm (L' β).2)]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hsq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun β _ => ?_
    simp only [ellPart, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖(L β).1 - t • (L' β).1‖]

end Parts

variable {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}

namespace TailSystem

variable (S : TailSystem Nk Dk)

def referenceLifts (i : Fin 2) : LiftSequence S.scaleCount :=
  minimalLifts S.weight (S.equivariantData.increment 0 i 1)

theorem isBoundedLiftSequence_referenceLifts (i : Fin 2) :
    IsBoundedLiftSequence (S.referenceLifts i) :=
  isBoundedLiftSequence_minimalLifts _ _

def segmentLift (g : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ) : LiftSequence S.scaleCount := by
  classical
  exact if 0 < t then minimalLifts S.weight (S.equivariantData.increment g i t)
    else if t < 0 then fun m => liftSmul (-1) (minimalLifts S.weight
      (S.equivariantData.increment (heisenbergMul g (horizontalStep i t)) i (-t)) m)
    else fun _ _ => (0, [])

theorem isBoundedLiftSequence_segmentLift (g : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ) :
    IsBoundedLiftSequence (S.segmentLift g i t) := by
  unfold segmentLift
  split_ifs with h1 h2
  · exact isBoundedLiftSequence_minimalLifts _ _
  · obtain ⟨B, hB⟩ := isBoundedLiftSequence_minimalLifts S.weight
      (S.equivariantData.increment (heisenbergMul g (horizontalStep i t)) i (-t))
    exact ⟨B, fun m => by
      show ‖liftPair (liftSmul (-1) _)‖ ≤ B
      rw [norm_liftPair_liftSmul_neg_one]
      exact hB m⟩
  · refine ⟨0, fun m => le_of_eq ?_⟩
    rw [norm_eq_zero]
    refine PiLp.ext fun β => ?_
    simp [liftPair, listLOneNorm]

theorem liftSequenceValue_segmentLift (g : ℝ × ℝ × ℝ) (i : Fin 2) (t : ℝ)
    (hb : IsBoundedLiftSequence (S.segmentLift g i t)) :
    liftSequenceValue S.weight (S.segmentLift g i t) hb = S.equivariantData.increment g i t := by
  by_cases h1 : 0 < t
  · have e : S.segmentLift g i t = minimalLifts S.weight (S.equivariantData.increment g i t) := by
      simp [segmentLift, h1]
    simp only [e]
    exact liftSequenceValue_minimalLifts _ _
  by_cases h2 : t < 0
  · set y := S.equivariantData.increment (heisenbergMul g (horizontalStep i t)) i (-t)
    have e : S.segmentLift g i t = fun m => liftSmul (-1) (minimalLifts S.weight y m) := by
      simp [segmentLift, h1, h2, y]
    have hback : heisenbergMul (heisenbergMul g (horizontalStep i t)) (horizontalStep i (-t)) =
        g := by
      rw [heisenbergMul_assoc, ← horizontalStep_add, add_neg_cancel, horizontalStep_zero,
        heisenbergMul_zero]
    have hy : S.equivariantData.increment g i t = -y := by
      simp only [y, EquivariantMapData.increment, hback, neg_sub]
    rw [hy, ← liftSequenceValue_minimalLifts S.weight y, liftSequenceValue, liftSequenceValue,
      ← ultraOf_neg]
    simp only [e]
    refine ultraOf_congr _ _ (funext fun m => ?_)
    rw [liftValue_liftSmul, neg_one_smul]
    rfl
  · have ht : t = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
    subst ht
    have e : S.segmentLift g i 0 = fun _ _ => (0, []) := by simp [segmentLift]
    have hz : S.equivariantData.increment g i 0 = 0 := by
      simp [EquivariantMapData.increment, horizontalStep_zero]
    rw [hz, ← ultraOf_zero]
    simp only [e]
    refine ultraOf_congr _ _ (funext fun m => PiLp.ext fun β => ?_)
    simp [liftValue]

theorem tendsto_segmentLift {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (i : Fin 2) {t : ℝ}
    (ht : t ∈ dyadicRationals) :
    Tendsto (fun m => ‖hPart (S.segmentLift g i t m) - t • hPart (S.referenceLifts i m)‖)
      (hyperfilterNat : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun m => ‖ellPart (S.segmentLift g i t m) - |t| • ellPart (S.referenceLifts i m)‖)
      (hyperfilterNat : Filter ℕ) (𝓝 0) := by
  have key : ∀ {g' : ℝ × ℝ × ℝ}, g' ∈ dyadicPoints → ∀ {s : ℝ}, s ∈ dyadicRationals → 0 < s →
      Tendsto (fun m => ‖liftPair (minimalLifts S.weight (S.equivariantData.increment g' i s) m) -
        s • liftPair (S.referenceLifts i m)‖) (hyperfilterNat : Filter ℕ) (𝓝 0) := by
    intro g' hg' s hs hspos
    refine tendsto_norm_sub_of_ultraOf_eq (isBoundedLiftSequence_minimalLifts _ _)
      (IsBoundedSequence.smul (S.isBoundedLiftSequence_referenceLifts i) s) ?_
    have h := S.equivariantData.R_increment hg' i hs hspos
    change minimalPair S.weight (S.equivariantData.increment g' i s) =
      s • minimalPair S.weight (S.equivariantData.increment 0 i 1) at h
    exact h.trans (ultraOf_smul (fun m => liftPair (S.referenceLifts i m))
      (S.isBoundedLiftSequence_referenceLifts i) s).symm
  by_cases h1 : 0 < t
  · have e : S.segmentLift g i t = minimalLifts S.weight (S.equivariantData.increment g i t) := by
      simp [segmentLift, h1]
    rw [e, abs_of_pos h1]
    have hk := key hg ht h1
    exact ⟨squeeze_zero (fun _ => norm_nonneg _)
      (fun m => (norm_parts_sub_le _ _ t).1) hk,
      squeeze_zero (fun _ => norm_nonneg _) (fun m => (norm_parts_sub_le _ _ t).2) hk⟩
  by_cases h2 : t < 0
  · set g' := heisenbergMul g (horizontalStep i t)
    have hg' : g' ∈ dyadicPoints :=
      heisenbergMul_mem_dyadicPoints hg (horizontalStep_mem_dyadicPoints i ht)
    have e : S.segmentLift g i t = fun m => liftSmul (-1) (minimalLifts S.weight
        (S.equivariantData.increment g' i (-t)) m) := by
      simp [segmentLift, h1, h2, g']
    rw [e, abs_of_neg h2]
    have hk := key hg' (neg_mem_dyadicRationals ht) (neg_pos.mpr h2)
    constructor
    · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hk
      rw [hPart_liftSmul, neg_one_smul, show -hPart (minimalLifts S.weight
        (S.equivariantData.increment g' i (-t)) m) - t • hPart (S.referenceLifts i m) =
          -(hPart (minimalLifts S.weight (S.equivariantData.increment g' i (-t)) m) -
            (-t) • hPart (S.referenceLifts i m)) by rw [neg_smul]; abel, norm_neg]
      exact (norm_parts_sub_le _ _ (-t)).1
    · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hk
      rw [ellPart_liftSmul_neg_one]
      exact (norm_parts_sub_le _ _ (-t)).2
  · have ht0 : t = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
    subst ht0
    have e : S.segmentLift g i 0 = fun _ _ => (0, []) := by simp [segmentLift]
    have hz : ∀ m, hPart (S.segmentLift g i 0 m) = 0 ∧ ellPart (S.segmentLift g i 0 m) = 0 := by
      intro m
      rw [e]
      exact ⟨rfl, PiLp.ext fun β => by simp [ellPart, listLOneNorm]⟩
    constructor
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun m => ?_
      rw [(hz m).1, zero_smul, sub_zero, norm_zero]
    · refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun m => ?_
      rw [(hz m).2, abs_zero, zero_smul, sub_zero, norm_zero]

def pathLift : ℝ × ℝ × ℝ → List (Fin 2 × ℝ) → LiftSequence S.scaleCount
  | _, [] => fun _ _ => (0, [])
  | g, s :: p => fun m => liftAdd (S.segmentLift g s.1 s.2 m)
      (pathLift (heisenbergMul g (horizontalStep s.1 s.2)) p m)

theorem isBoundedLiftSequence_pathLift (g : ℝ × ℝ × ℝ) (p : List (Fin 2 × ℝ)) :
    IsBoundedLiftSequence (S.pathLift g p) := by
  induction p generalizing g with
  | nil =>
    refine ⟨0, fun m => le_of_eq ?_⟩
    rw [norm_eq_zero]
    exact PiLp.ext fun β => by simp [pathLift, liftPair, listLOneNorm]
  | cons s p ih =>
    exact (S.isBoundedLiftSequence_segmentLift g s.1 s.2).add (ih _)

theorem liftSequenceValue_pathLift (g : ℝ × ℝ × ℝ) (p : List (Fin 2 × ℝ))
    (hb : IsBoundedLiftSequence (S.pathLift g p)) :
    liftSequenceValue S.weight (S.pathLift g p) hb =
      S.averaging.map (heisenbergMul g (pathProduct p)) - S.averaging.map g := by
  induction p generalizing g with
  | nil =>
    rw [pathProduct_nil, heisenbergMul_zero, sub_self, ← ultraOf_zero]
    exact ultraOf_congr _ _ (funext fun m => PiLp.ext fun β => by simp [pathLift, liftValue])
  | cons s p ih =>
    have hb1 := S.isBoundedLiftSequence_segmentLift g s.1 s.2
    have hb2 := S.isBoundedLiftSequence_pathLift (heisenbergMul g (horizontalStep s.1 s.2)) p
    have e := liftSequenceValue_add S.weight _ _ hb1 hb2
    rw [S.liftSequenceValue_segmentLift, ih] at e
    change liftSequenceValue S.weight (fun m => liftAdd (S.segmentLift g s.1 s.2 m)
      (S.pathLift (heisenbergMul g (horizontalStep s.1 s.2)) p m)) _ = _
    rw [e, pathProduct_cons, ← heisenbergMul_assoc]
    simp only [EquivariantMapData.increment]
    change S.averaging.map _ - S.averaging.map g + _ = _
    abel

def referenceHSum (p : List (Fin 2 × ℝ)) (m : ℕ) :
    PiLp 2 fun β : foelnerSet m × Fin (S.r m) => BlockHilbert (S.scaleCount m β.2) :=
  (p.map fun s => s.2 • hPart (S.referenceLifts s.1 m)).sum

def referenceEllSum (p : List (Fin 2 × ℝ)) (m : ℕ) :
    EuclideanSpace ℝ (foelnerSet m × Fin (S.r m)) :=
  (p.map fun s => |s.2| • ellPart (S.referenceLifts s.1 m)).sum

theorem tendsto_pathLift {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) {p : List (Fin 2 × ℝ)}
    (hp : ∀ s ∈ p, s.2 ∈ dyadicRationals) :
    Tendsto (fun m => ‖hPart (S.pathLift g p m) - S.referenceHSum p m‖)
      (hyperfilterNat : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun m => ‖ellPart (S.pathLift g p m) - S.referenceEllSum p m‖)
      (hyperfilterNat : Filter ℕ) (𝓝 0) := by
  induction p generalizing g with
  | nil =>
    have h1 : ∀ m, hPart (S.pathLift g [] m) - S.referenceHSum [] m = 0 := fun m => by
      simp only [referenceHSum, List.map_nil, List.sum_nil, sub_zero]
      rfl
    have h2 : ∀ m, ellPart (S.pathLift g [] m) - S.referenceEllSum [] m = 0 := fun m => by
      simp only [referenceEllSum, List.map_nil, List.sum_nil, sub_zero]
      exact PiLp.ext fun β => by simp [pathLift, ellPart, listLOneNorm]
    simp only [h1, h2, norm_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | cons s p ih =>
    have hs := hp s List.mem_cons_self
    have hg' : heisenbergMul g (horizontalStep s.1 s.2) ∈ dyadicPoints :=
      heisenbergMul_mem_dyadicPoints hg (horizontalStep_mem_dyadicPoints s.1 hs)
    obtain ⟨a1, a2⟩ := S.tendsto_segmentLift hg s.1 hs
    obtain ⟨b1, b2⟩ := ih hg' fun s' hs' => hp s' (List.mem_cons_of_mem _ hs')
    constructor
    · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using a1.add b1)
      change ‖hPart (S.segmentLift g s.1 s.2 m) + hPart (S.pathLift _ p m) -
        (s.2 • hPart (S.referenceLifts s.1 m) + S.referenceHSum p m)‖ ≤ _
      rw [show hPart (S.segmentLift g s.1 s.2 m) + hPart (S.pathLift _ p m) -
          (s.2 • hPart (S.referenceLifts s.1 m) + S.referenceHSum p m) =
          (hPart (S.segmentLift g s.1 s.2 m) - s.2 • hPart (S.referenceLifts s.1 m)) +
          (hPart (S.pathLift _ p m) - S.referenceHSum p m) by abel]
      exact norm_add_le _ _
    · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using a2.add b2)
      change ‖ellPart (liftAdd (S.segmentLift g s.1 s.2 m) (S.pathLift _ p m)) -
        (|s.2| • ellPart (S.referenceLifts s.1 m) + S.referenceEllSum p m)‖ ≤ _
      rw [ellPart_liftAdd, show ellPart (S.segmentLift g s.1 s.2 m) + ellPart (S.pathLift _ p m) -
          (|s.2| • ellPart (S.referenceLifts s.1 m) + S.referenceEllSum p m) =
          (ellPart (S.segmentLift g s.1 s.2 m) - |s.2| • ellPart (S.referenceLifts s.1 m)) +
          (ellPart (S.pathLift _ p m) - S.referenceEllSum p m) by abel]
      exact norm_add_le _ _

end TailSystem

end

end B0207
