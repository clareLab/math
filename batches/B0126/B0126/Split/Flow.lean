module

public import B0126.Split.Contraction

@[expose] public section

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

theorem netOutflow_const_mul {M : B0073.Network} (c : ℝ) (f : M.E → Bool → ℝ) (v : M.V) :
    M.netOutflow (fun e b => c * f e b) v = c * M.netOutflow f v := by
  unfold netOutflow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem netOutflow_sum {M : B0073.Network} {ι : Type*} (s : Finset ι) (f : ι → M.E → Bool → ℝ)
    (v : M.V) : M.netOutflow (fun e b => ∑ a ∈ s, f a e b) v = ∑ a ∈ s, M.netOutflow (f a) v := by
  unfold netOutflow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]

variable {N : B0073.Network} {k n : ℕ}

theorem netOutflow_fiber_splitNetwork (h : SplitEdge N k n → Bool → ℝ) (v : N.V) :
    ∑ w : SplitVertex N k n,
      (if splitVertexMap w = v then (splitNetwork N k n).netOutflow h w else 0) =
      N.netOutflow (fun e β => ∑ j : Fin n, h (.inl (e, j, false)) β) v := by
  unfold netOutflow
  have hterm : ∀ x : SplitEdge N k n, (h x true - h x false) *
      ((if splitVertexMap (splitEnds N k n x).1 = v then (1 : ℝ) else 0) -
        (if splitVertexMap (splitEnds N k n x).2 = v then 1 else 0)) =
      Sum.elim (fun p : N.E × Fin n × Bool => cond p.2.2 0
        ((h (.inl p) true - h (.inl p) false) *
          ((if (N.ends p.1).1 = v then (1 : ℝ) else 0) - (if (N.ends p.1).2 = v then 1 else 0))))
        (fun _ => 0) x := by
    rintro (⟨e, j, _ | _⟩ | y)
    · rfl
    · show _ = (0 : ℝ)
      rw [splitEdgeMap_none (.inl (e, j, true)) rfl, sub_self, mul_zero]
    · show _ = (0 : ℝ)
      rw [splitEdgeMap_none (.inr y) rfl, sub_self, mul_zero]
  calc ∑ w : SplitVertex N k n, (if splitVertexMap w = v then ∑ x : SplitEdge N k n,
        (h x true - h x false) * ((if (splitEnds N k n x).1 = w then 1 else 0) -
          (if (splitEnds N k n x).2 = w then 1 else 0)) else 0)
      = ∑ w : SplitVertex N k n, ∑ x : SplitEdge N k n, (h x true - h x false) *
          ((if splitVertexMap w = v then (if (splitEnds N k n x).1 = w then 1 else 0) else 0) -
            (if splitVertexMap w = v then (if (splitEnds N k n x).2 = w then 1 else 0)
              else 0)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
    _ = ∑ x : SplitEdge N k n, ∑ w : SplitVertex N k n, (h x true - h x false) *
          ((if splitVertexMap w = v then (if (splitEnds N k n x).1 = w then 1 else 0) else 0) -
            (if splitVertexMap w = v then (if (splitEnds N k n x).2 = w then 1 else 0)
              else 0)) := Finset.sum_comm
    _ = ∑ x : SplitEdge N k n, (h x true - h x false) *
          ((if splitVertexMap (splitEnds N k n x).1 = v then 1 else 0) -
            (if splitVertexMap (splitEnds N k n x).2 = v then 1 else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, B0083.Network.sum_ite_fiber,
          B0083.Network.sum_ite_fiber]
    _ = ∑ e, (∑ j : Fin n, h (.inl (e, j, false)) true -
          ∑ j : Fin n, h (.inl (e, j, false)) false) *
          ((if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0)) := by
        rw [Finset.sum_congr rfl fun x _ => hterm x, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        simp

theorem isMulticommodityFlow_of_splitNetwork (hcap : ∀ e, N.cap e = 1) (hn : 0 < n) {r : ℝ}
    {f : (splitNetwork N k n).S → (splitNetwork N k n).E → Bool → ℝ}
    (hf : (splitNetwork N k n).IsMulticommodityFlow r f) :
    N.IsMulticommodityFlow (k * r / n)
      (fun i e β => (n : ℝ)⁻¹ * ∑ a : Fin k, ∑ j : Fin n, f (i, a) (.inl (e, j, false)) β) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun i e β => ?_, fun e => ?_, fun i v => ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun j _ => hf.1 _ _ _)
  · have hj : ∀ j : Fin n, ∑ i, ∑ a : Fin k, (f (i, a) (.inl (e, j, false)) true +
        f (i, a) (.inl (e, j, false)) false) ≤ 1 := by
      intro j
      have := hf.2.1 (Sum.inl (e, j, false))
      rw [Fintype.sum_prod_type] at this
      simpa using this
    have hsum : ∑ i, ∑ a : Fin k, ∑ j : Fin n, (f (i, a) (.inl (e, j, false)) true +
        f (i, a) (.inl (e, j, false)) false) ≤ n := by
      calc _ = ∑ i, ∑ j : Fin n, ∑ a : Fin k, (f (i, a) (.inl (e, j, false)) true +
            f (i, a) (.inl (e, j, false)) false) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i, ∑ a : Fin k, (f (i, a) (.inl (e, j, false)) true +
            f (i, a) (.inl (e, j, false)) false) := Finset.sum_comm
        _ ≤ ∑ j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hj j
        _ = n := by simp
    calc ∑ i, ((n : ℝ)⁻¹ * ∑ a : Fin k, ∑ j : Fin n, f (i, a) (.inl (e, j, false)) true +
          (n : ℝ)⁻¹ * ∑ a : Fin k, ∑ j : Fin n, f (i, a) (.inl (e, j, false)) false)
        = (n : ℝ)⁻¹ * ∑ i, ∑ a : Fin k, ∑ j : Fin n, (f (i, a) (.inl (e, j, false)) true +
            f (i, a) (.inl (e, j, false)) false) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
      _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = N.cap e := by rw [inv_mul_cancel₀ hn0, hcap, Nat.cast_one]
  · have hfib : ∀ a : Fin k, N.netOutflow
        (fun e β => ∑ j : Fin n, f (i, a) (.inl (e, j, false)) β) v =
        (if N.src i = v then r else 0) - (if N.snk i = v then r else 0) := by
      intro a
      have hf' : ∀ w, (splitNetwork N k n).netOutflow (f (i, a)) w =
          (if (splitNetwork N k n).src (i, a) = w then r else 0) -
            (if (splitNetwork N k n).snk (i, a) = w then r else 0) := fun w => by
        rw [hf.2.2 (i, a) w]
        congr 1 <;> exact if_congr eq_comm rfl rfl
      rw [← netOutflow_fiber_splitNetwork (f (i, a)) v]
      calc ∑ w : SplitVertex N k n,
            (if splitVertexMap w = v then (splitNetwork N k n).netOutflow (f (i, a)) w else 0)
          = ∑ w : SplitVertex N k n,
            ((if splitVertexMap w = v then
                (if (splitNetwork N k n).src (i, a) = w then r else 0) else 0) -
              (if splitVertexMap w = v then
                (if (splitNetwork N k n).snk (i, a) = w then r else 0) else 0)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hf' w]
            split_ifs <;> simp
        _ = (if splitVertexMap ((splitNetwork N k n).src (i, a)) = v then r else 0) -
            (if splitVertexMap ((splitNetwork N k n).snk (i, a)) = v then r else 0) := by
            rw [Finset.sum_sub_distrib, B0083.Network.sum_ite_fiber, B0083.Network.sum_ite_fiber]
    show N.netOutflow (fun e β => (n : ℝ)⁻¹ * ∑ a : Fin k, ∑ j : Fin n,
      f (i, a) (.inl (e, j, false)) β) v = _
    rw [netOutflow_const_mul, netOutflow_sum, Finset.sum_congr rfl fun a _ => hfib a,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [eq_comm (a := v)]
    split_ifs <;> ring

theorem fractionalFlowRate_splitNetwork_le (hcap : ∀ e, N.cap e = 1) (hn : 0 < n) :
    (k : ℝ≥0∞) * (splitNetwork N k n).fractionalFlowRate ≤ n * N.fractionalFlowRate := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have key : ∀ r, 0 ≤ r → (∃ f, (splitNetwork N k n).IsMulticommodityFlow r f) →
      (k : ℝ≥0∞) * ENNReal.ofReal r ≤ n * N.fractionalFlowRate := by
    rintro r hr ⟨f, hf⟩
    have hg := isMulticommodityFlow_of_splitNetwork hcap hn hf
    have hle : ENNReal.ofReal (k * r / n) ≤ N.fractionalFlowRate := by
      unfold fractionalFlowRate
      exact le_iSup_of_le (k * r / n) (le_iSup_of_le
        (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hr) (Nat.cast_nonneg n))
        (le_iSup_of_le ⟨_, hg⟩ le_rfl))
    have heq : (k : ℝ≥0∞) * ENNReal.ofReal r = n * ENNReal.ofReal (k * r / n) := by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn0]
    rw [heq]
    exact mul_le_mul_right hle _
  calc (k : ℝ≥0∞) * (splitNetwork N k n).fractionalFlowRate
      = ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : ∃ f, (splitNetwork N k n).IsMulticommodityFlow r f),
          (k : ℝ≥0∞) * ENNReal.ofReal r := by
        unfold fractionalFlowRate
        simp only [ENNReal.mul_iSup]
    _ ≤ n * N.fractionalFlowRate :=
        iSup_le fun r => iSup_le fun hr => iSup_le fun hf => key r hr hf

end Network

end B0126
