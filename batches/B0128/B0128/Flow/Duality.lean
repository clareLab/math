module

public import B0128.Convex.FiniteCone
public import B0128.Statements.Main

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

namespace Network

variable (N : Network)

abbrev FlowCoordinate : Type := (N.S × N.V) ⊕ N.E

abbrev FlowGenerator : Type := (N.S × N.E × Bool) ⊕ N.E

def incidence (e : N.E) (v : N.V) : ℝ :=
  (if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0)

def flowGenerator : N.FlowGenerator → N.FlowCoordinate → ℝ
  | .inl (i, e, b), .inl (i', v) => if i = i' then (if b then 1 else -1) * N.incidence e v else 0
  | .inl (_, e, _), .inr e' => if e = e' then 1 else 0
  | .inr _, .inl _ => 0
  | .inr e, .inr e' => if e = e' then 1 else 0

def flowTarget (r : ℝ) : N.FlowCoordinate → ℝ
  | .inl (i, v) => r * ((if v = N.src i then 1 else 0) - (if v = N.snk i then 1 else 0))
  | .inr e => N.cap e

theorem sum_incidence_mul (e : N.E) (φ : N.V → ℝ) :
    ∑ v, N.incidence e v * φ v = φ (N.ends e).1 - φ (N.ends e).2 := by
  simp [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem sum_flowGenerator_inr (c : N.FlowGenerator → ℝ) (e : N.E) :
    ∑ g, c g * N.flowGenerator g (.inr e) =
      ∑ i, (c (.inl (i, e, true)) + c (.inl (i, e, false))) + c (.inr e) := by
  simp [flowGenerator, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib]

theorem sum_flowGenerator_inl (c : N.FlowGenerator → ℝ) (i : N.S) (v : N.V) :
    ∑ g, c g * N.flowGenerator g (.inl (i, v)) =
      ∑ e, (c (.inl (i, e, true)) - c (.inl (i, e, false))) * N.incidence e v := by
  rw [Fintype.sum_sum_type]
  have h2 : ∑ e, c (.inr e) * N.flowGenerator (.inr e) (.inl (i, v)) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      rw [show N.flowGenerator (.inr e) (.inl (i, v)) = 0 from rfl, mul_zero]
  rw [h2, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    show c (.inl (i, e, true)) * (if i = i then 1 * N.incidence e v else 0) +
      c (.inl (i, e, false)) * (if i = i then -1 * N.incidence e v else 0) = _
    rw [ite_eq_left rfl, ite_eq_left rfl]
    ring
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨e, b⟩ := q
    show c (.inl (i', e, b)) * (if i' = i then _ else 0) = 0
    rw [ite_eq_right hi', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

def unitVector (c : N.FlowCoordinate) : N.FlowCoordinate → ℝ :=
  fun j => if c = j then 1 else 0

theorem dual_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : StrongDual ℝ (ι → ℝ))
    (x : ι → ℝ) : f x = ∑ c, x c * f (fun j => if c = j then 1 else 0) := by
  conv_lhs => rw [pi_eq_sum_univ x]
  rw [map_sum]
  simp [map_smul, smul_eq_mul]

theorem dual_eq_sum_unitVector (f : StrongDual ℝ (N.FlowCoordinate → ℝ))
    (x : N.FlowCoordinate → ℝ) : f x = ∑ c, x c * f (N.unitVector c) :=
  dual_apply_eq_sum f x

theorem dual_flowGenerator_inr (f : StrongDual ℝ (N.FlowCoordinate → ℝ)) (e : N.E) :
    f (N.flowGenerator (.inr e)) = f (N.unitVector (.inr e)) := by
  rw [dual_eq_sum_unitVector, Fintype.sum_sum_type]
  have h1 : ∑ q : N.S × N.V, N.flowGenerator (.inr e) (.inl q) * f (N.unitVector (.inl q)) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      rw [show N.flowGenerator (.inr e) (.inl q) = 0 from rfl, zero_mul]
  rw [h1, zero_add]
  rw [Finset.sum_eq_single e]
  · rw [show N.flowGenerator (.inr e) (.inr e) = 1 from ite_eq_left rfl, one_mul]
  · intro e' _ he'
    rw [show N.flowGenerator (.inr e) (.inr e') = 0 from ite_eq_right (Ne.symm he'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem dual_flowGenerator_inl (f : StrongDual ℝ (N.FlowCoordinate → ℝ)) (i : N.S) (e : N.E)
    (b : Bool) :
    f (N.flowGenerator (.inl (i, e, b))) =
      (if b then 1 else -1) * (f (N.unitVector (.inl (i, (N.ends e).1))) -
        f (N.unitVector (.inl (i, (N.ends e).2)))) + f (N.unitVector (.inr e)) := by
  rw [dual_eq_sum_unitVector, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · have h1 : ∀ v, N.flowGenerator (.inl (i, e, b)) (.inl (i, v)) =
        (if b then 1 else -1) * N.incidence e v := fun v => ite_eq_left rfl
    rw [Finset.sum_congr rfl fun v _ => by rw [h1, mul_assoc], ← Finset.mul_sum,
      sum_incidence_mul (φ := fun v => f (N.unitVector (.inl (i, v))))]
    congr 1
    rw [Finset.sum_eq_single e]
    · rw [show N.flowGenerator (.inl (i, e, b)) (.inr e) = 1 from ite_eq_left rfl, one_mul]
    · intro e' _ he'
      rw [show N.flowGenerator (.inl (i, e, b)) (.inr e') = 0 from ite_eq_right (Ne.symm he'),
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ e) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [show N.flowGenerator (.inl (i, e, b)) (.inl (i', v)) = 0 from ite_eq_right (Ne.symm hi'),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem dual_flowTarget (f : StrongDual ℝ (N.FlowCoordinate → ℝ)) (r : ℝ) :
    f (N.flowTarget r) = r * ∑ i, (f (N.unitVector (.inl (i, N.src i))) -
      f (N.unitVector (.inl (i, N.snk i)))) + ∑ e, (N.cap e : ℝ) * f (N.unitVector (.inr e)) := by
  rw [dual_eq_sum_unitVector, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ v, r * ((if v = N.src i then 1 else 0) - (if v = N.snk i then 1 else 0)) *
    f (N.unitVector (.inl (i, v))) = _
  rw [Finset.sum_congr rfl fun v _ => mul_assoc _ _ _, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem exists_potentials_of_not_flow {r : ℝ} (h : ¬ ∃ f, N.IsMulticommodityFlow r f) :
    ∃ (ℓ : N.E → ℝ) (φ : N.S → N.V → ℝ), (∀ e, 0 ≤ ℓ e) ∧
      (∀ i e, |φ i (N.ends e).1 - φ i (N.ends e).2| ≤ ℓ e) ∧
      ∑ e, (N.cap e : ℝ) * ℓ e < r * ∑ i, (φ i (N.snk i) - φ i (N.src i)) := by
  classical
  have hnot : N.flowTarget r ∉ conicCombinations N.flowGenerator := by
    rintro ⟨c, hc, hsum⟩
    refine h ⟨fun i e b => c (.inl (i, e, b)), fun i e b => hc _, fun e => ?_, fun i v => ?_⟩
    · have he := congrFun hsum (.inr e)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      rw [sum_flowGenerator_inr] at he
      have := hc (.inr e)
      change _ = (N.cap e : ℝ) at he
      linarith
    · have hv := congrFun hsum (.inl (i, v))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
      rw [sum_flowGenerator_inl] at hv
      change _ = r * ((if v = N.src i then 1 else 0) - (if v = N.snk i then 1 else 0)) at hv
      unfold netOutflow
      rw [show (∑ e, (c (.inl (i, e, true)) - c (.inl (i, e, false))) *
          ((if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0))) =
          ∑ e, (c (.inl (i, e, true)) - c (.inl (i, e, false))) * N.incidence e v from rfl, hv]
      split_ifs <;> ring
  obtain ⟨f, hf, hft⟩ := exists_dual_of_notMem_conicCombinations N.flowGenerator hnot
  refine ⟨fun e => f (N.unitVector (.inr e)), fun i v => f (N.unitVector (.inl (i, v))),
    fun e => ?_, fun i e => ?_, ?_⟩
  · have h1 := hf (.inr e)
    rw [dual_flowGenerator_inr] at h1
    exact h1
  · have h1 := hf (.inl (i, e, true))
    have h2 := hf (.inl (i, e, false))
    rw [dual_flowGenerator_inl] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul,
      neg_one_mul] at h1 h2
    beta_reduce
    rw [abs_le]
    constructor <;> linarith
  · rw [dual_flowTarget] at hft
    have : r * ∑ i, (f (N.unitVector (.inl (i, N.snk i))) - f (N.unitVector (.inl (i, N.src i)))) =
        -(r * ∑ i, (f (N.unitVector (.inl (i, N.src i))) -
          f (N.unitVector (.inl (i, N.snk i))))) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    beta_reduce
    rw [this]
    linarith

theorem exists_pseudometric_of_not_flow {r : ℝ} (hr : 0 ≤ r)
    (h : ¬ ∃ f, N.IsMulticommodityFlow r f) :
    Nonempty N.S ∧ ∃ d : N.V → N.V → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      ∑ e, (N.cap e : ℝ) * d (N.ends e).1 (N.ends e).2 < r * ∑ i, d (N.src i) (N.snk i) := by
  classical
  obtain ⟨ℓ, φ, hℓ, hφ, hlt⟩ := N.exists_potentials_of_not_flow h
  have hne : Nonempty N.S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    have h0 : 0 ≤ ∑ e, (N.cap e : ℝ) * ℓ e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hℓ e)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero] at hlt
    linarith
  refine ⟨hne, ?_⟩
  obtain ⟨i₀⟩ := hne
  have hU : (Finset.univ : Finset N.S).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let d : N.V → N.V → ℝ := fun x y => Finset.univ.sup' hU fun i => |φ i x - φ i y|
  have hle : ∀ i x y, |φ i x - φ i y| ≤ d x y := fun i x y =>
    Finset.le_sup' (fun i => |φ i x - φ i y|) (Finset.mem_univ i)
  have hnn : ∀ x y, 0 ≤ d x y := fun x y => (abs_nonneg _).trans (hle i₀ x y)
  refine ⟨d, hnn, fun x => ?_, fun x y => ?_, fun x y z => ?_, ?_⟩
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (hnn x x)
    simp
  · refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (Finset.sup'_le _ _ fun i _ => ?_)
    · rw [abs_sub_comm]
      exact hle i y x
    · rw [abs_sub_comm]
      exact hle i x y
  · refine Finset.sup'_le _ _ fun i _ => ?_
    calc |φ i x - φ i z| ≤ |φ i x - φ i y| + |φ i y - φ i z| := abs_sub_le _ _ _
      _ ≤ d x y + d y z := add_le_add (hle i x y) (hle i y z)
  · have h1 : ∑ e, (N.cap e : ℝ) * d (N.ends e).1 (N.ends e).2 ≤ ∑ e, (N.cap e : ℝ) * ℓ e :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (Finset.sup'_le _ _ fun i _ => hφ i e) (Nat.cast_nonneg _)
    have h2 : r * ∑ i, (φ i (N.snk i) - φ i (N.src i)) ≤ r * ∑ i, d (N.src i) (N.snk i) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hr
      calc φ i (N.snk i) - φ i (N.src i) ≤ |φ i (N.src i) - φ i (N.snk i)| := by
            rw [abs_sub_comm]
            exact le_abs_self _
        _ ≤ _ := hle i _ _
    linarith

end Network

end B0128
