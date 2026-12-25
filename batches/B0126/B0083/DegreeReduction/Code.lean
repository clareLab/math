module

public import B0083.DegreeReduction.Basic
public import B0073.Code.Schedule
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

variable {N : Network} {F J : Type*} [Field F] [DecidableEq J]

omit [Field F] [DecidableEq J] in
theorem receiver_transmissionOf (direction : N.E → Bool) (vector : N.E → J → F) (e : N.E) :
    N.receiver (N.transmissionOf direction vector e) = tail N (e, !direction e) := by
  show (if direction e then (N.ends e).2 else (N.ends e).1) =
    if !direction e then (N.ends e).1 else (N.ends e).2
  cases direction e <;> rfl

theorem exists_coefficients_of_mem_earlierKnowledge {owner : J → N.S} {direction : N.E → Bool}
    {vector : N.E → J → F} {stage : N.E → ℕ} {e : N.E}
    (h : vector e ∈ N.earlierKnowledge owner direction vector stage
      (N.sender (N.transmissionOf direction vector e)) (stage e))
    (ht : ¬IsTerminal N (tail N (e, direction e))) :
    ∃ c : N.E → F, (∀ e', c e' ≠ 0 → stage e' < stage e ∧
      tail N (e', !direction e') = tail N (e, direction e)) ∧
      vector e = ∑ e', c e' • vector e' := by
  have hle : N.earlierKnowledge owner direction vector stage
      (N.sender (N.transmissionOf direction vector e)) (stage e) ≤
      Submodule.span F (vector '' {e' | stage e' < stage e ∧
        tail N (e', !direction e') = tail N (e, direction e)}) := by
    refine Submodule.span_le.mpr ?_
    rintro x (⟨j, hj, rfl⟩ | ⟨e', h1, h2, rfl⟩)
    · exact (ht ⟨owner j, Or.inl hj⟩).elim
    · exact Submodule.subset_span
        ⟨e', ⟨h1, (receiver_transmissionOf direction vector e').symm.trans h2⟩, rfl⟩
  obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination F).mp (hle h)
  rw [Finsupp.mem_supported] at hl
  refine ⟨l, fun e' he' => hl (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr he')), ?_⟩
  rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro i
  exact zero_smul F _

def dartSummand (direction : N.E → Bool) (vector : N.E → J → F) (c : N.E → F) (u : N.V)
    (τ : Dart N) : J → F :=
  if τ.2 ≠ direction τ.1 ∧ tail N τ = u then c τ.1 • vector τ.1 else 0

def summand (direction : N.E → Bool) (vector : N.E → J → F) (c : N.E → F) (u : N.V) (n : ℕ) :
    J → F :=
  if h : n < dartCount N then dartSummand direction vector c u ((dartRank N).symm ⟨n, h⟩) else 0

def partialSum (direction : N.E → Bool) (vector : N.E → J → F) (c : N.E → F) (u : N.V)
    (n : ℕ) : J → F :=
  ∑ m ∈ Finset.Ico n (dartCount N), summand direction vector c u m

variable {direction : N.E → Bool} {vector : N.E → J → F} {c : N.E → F} {u : N.V}

omit [DecidableEq J] in
theorem partialSum_eq_add {n : ℕ} (h : n < dartCount N) :
    partialSum direction vector c u n =
      summand direction vector c u n + partialSum direction vector c u (n + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot h _

omit [DecidableEq J] in
theorem partialSum_eq_zero {n : ℕ} (h : dartCount N ≤ n) :
    partialSum direction vector c u n = 0 := by
  unfold partialSum
  rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

omit [DecidableEq J] in
theorem partialSum_zero_eq :
    partialSum direction vector c u 0 =
      ∑ e, if tail N (e, !direction e) = u then c e • vector e else 0 := by
  unfold partialSum
  rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  have key : ∀ i : Fin (dartCount N), summand direction vector c u i =
      dartSummand direction vector c u ((dartRank N).symm i) := fun i => dite_eq_left i.isLt
  rw [Fintype.sum_congr _ _ key,
    Equiv.sum_comp (dartRank N).symm (dartSummand direction vector c u), Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun e => ?_
  rw [Fintype.sum_bool]
  unfold dartSummand
  cases direction e <;> simp

omit [DecidableEq J] in
theorem partialSum_zero_of_coefficients
    (hc : ∀ e', c e' ≠ 0 → tail N (e', !direction e') = u) :
    partialSum direction vector c u 0 = ∑ e', c e' • vector e' := by
  rw [partialSum_zero_eq]
  refine Fintype.sum_congr _ _ fun e' => ?_
  by_cases h : c e' = 0
  · simp [h]
  · rw [ite_eq_left (hc e' h)]

variable (N) in
def blockStart (stage : N.E → ℕ) (e : N.E) : ℕ := (2 * dartCount N + 4) * stage e

theorem blockStart_add_le {stage : N.E → ℕ} {e e' : N.E} (h : stage e' < stage e) :
    blockStart N stage e' + (2 * dartCount N + 4) ≤ blockStart N stage e := by
  unfold blockStart
  calc (2 * dartCount N + 4) * stage e' + (2 * dartCount N + 4)
      = (2 * dartCount N + 4) * (stage e' + 1) := by ring
    _ ≤ (2 * dartCount N + 4) * stage e := Nat.mul_le_mul_left _ h

variable (N) in
def degreeReductionDirection (direction : N.E → Bool) : DegreeReductionEdge N → Bool
  | .inl e => direction e
  | .inr (.inl _) => true
  | .inr (.inr (_, _, b)) => b

variable (N) in
def degreeReductionVector (direction : N.E → Bool) (vector : N.E → J → F) (coeff : N.E → N.E → F) :
    DegreeReductionEdge N → J → F
  | .inl e => vector e
  | .inr (.inl x) => if x.1.1.1.2 = direction x.1.1.1.1 then 0 else vector x.1.1.1.1
  | .inr (.inr (π, _, true)) => if π.1.2 = direction π.1.1 then 0 else vector π.1.1
  | .inr (.inr (π, i, false)) =>
      if π.1.2 = direction π.1.1 then
        partialSum direction vector (coeff π.1.1) (tail N π.1) i.val
      else 0

variable (N) in
def degreeReductionStage (stage : N.E → ℕ) : DegreeReductionEdge N → ℕ
  | .inl e => blockStart N stage e + dartCount N + 1
  | .inr (.inl x) => blockStart N stage x.1.1.1.1 + dartCount N + 3 + (dartRank N x.1.2).val
  | .inr (.inr (π, i, true)) => blockStart N stage π.1.1 + dartCount N + 2 + i.val
  | .inr (.inr (π, i, false)) => blockStart N stage π.1.1 + dartCount N - i.val

section Endpoints

variable (direction) (w : DegreeReductionEdge N → J → F)

omit [Field F] [DecidableEq J] in
theorem degreeReduction_sender_inl (e : N.E) :
    (degreeReduction N).sender ((degreeReduction N).transmissionOf
      (degreeReductionDirection N direction) w (Sum.inl e : DegreeReductionEdge N)) =
      dartImage N (e, direction e) := by
  show (if direction e then dartImage N (e, true) else dartImage N (e, false)) = _
  cases direction e <;> rfl

omit [Field F] [DecidableEq J] in
theorem degreeReduction_receiver_inl (e : N.E) :
    (degreeReduction N).receiver ((degreeReduction N).transmissionOf
      (degreeReductionDirection N direction) w (Sum.inl e : DegreeReductionEdge N)) =
      dartImage N (e, !direction e) := by
  show (if direction e then dartImage N (e, false) else dartImage N (e, true)) = _
  cases direction e <;> rfl

end Endpoints

theorem mem_earlierKnowledge_of_edge {M : Network} {owner : J → M.S} {d : M.E → Bool}
    {w : M.E → J → F} {st : M.E → ℕ} {y : M.E} {v : M.V} {μ : ℕ} {a : J → F}
    (hr : M.receiver (M.transmissionOf d w y) = v) (hs : st y < μ) (ha : w y = a) :
    a ∈ M.earlierKnowledge owner d w st v μ := by
  subst hr ha
  exact vector_mem_earlierKnowledge hs

variable {owner : J → N.S} {stage : N.E → ℕ} {coeff : N.E → N.E → F}

theorem degreeReductionVector_mem
    (hcausal : ∀ e, vector e ∈ N.earlierKnowledge owner direction vector stage
      (N.sender (N.transmissionOf direction vector e)) (stage e))
    (hcoeff : ∀ e, ¬IsTerminal N (tail N (e, direction e)) →
      (∀ e', coeff e e' ≠ 0 → stage e' < stage e ∧
        tail N (e', !direction e') = tail N (e, direction e)) ∧
      vector e = ∑ e', coeff e e' • vector e')
    (x : DegreeReductionEdge N) :
    degreeReductionVector N direction vector coeff x ∈ (degreeReduction N).earlierKnowledge owner
      (degreeReductionDirection N direction) (degreeReductionVector N direction vector coeff)
      (degreeReductionStage N stage)
      ((degreeReduction N).sender ((degreeReduction N).transmissionOf
        (degreeReductionDirection N direction) (degreeReductionVector N direction vector coeff) x))
      (degreeReductionStage N stage x) := by
  rcases x with e | x | ⟨π, i, b⟩
  · rw [degreeReduction_sender_inl]
    show vector e ∈ _
    by_cases ht : IsTerminal N (tail N (e, direction e))
    · rw [dartImage_terminal ht]
      refine Submodule.span_le.mpr ?_ (hcausal e)
      rintro y (⟨j, hj, rfl⟩ | ⟨e', h1, h2, rfl⟩)
      all_goals rw [SetLike.mem_coe]
      · have hv : (degreeReduction N).src (owner j) =
            (Sum.inl ⟨tail N (e, direction e), ht⟩ : DegreeReductionVertex N) :=
          congrArg Sum.inl (Subtype.ext hj)
        have := single_mem_earlierKnowledge (N := degreeReduction N) (owner := owner)
          (direction := degreeReductionDirection N direction)
          (vector := degreeReductionVector N direction vector coeff)
          (stage := degreeReductionStage N stage) j (degreeReductionStage N stage (Sum.inl e))
        rw [hv] at this
        exact this
      · have h2' : tail N (e', !direction e') = tail N (e, direction e) :=
          (receiver_transmissionOf direction vector e').symm.trans h2
        have ht' : IsTerminal N (tail N (e', !direction e')) := h2'.symm ▸ ht
        refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
          (y := (Sum.inl e' : DegreeReductionEdge N)) ?_ ?_ rfl
        · rw [degreeReduction_receiver_inl, dartImage_terminal ht']
          exact congrArg Sum.inl (Subtype.ext h2')
        · have := blockStart_add_le (stage := stage) h1
          show blockStart N stage e' + dartCount N + 1 < blockStart N stage e + dartCount N + 1
          omega
    · have hP := dartCount_pos (e, direction e)
      rw [dartImage_nonterminal ⟨(e, direction e), ht⟩]
      obtain ⟨hc1, hc2⟩ := hcoeff e ht
      refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
        (y := (Sum.inr (Sum.inr (⟨(e, direction e), ht⟩, ⟨0, hP⟩, false)) : DegreeReductionEdge N))
        ?_ ?_ ?_
      · show predecessor N ⟨(e, direction e), ht⟩ ⟨0, hP⟩ false = _
        exact predecessor_eq_nonterminal_iff.mpr ⟨rfl, rfl⟩
      · show blockStart N stage e + dartCount N - 0 < blockStart N stage e + dartCount N + 1
        omega
      · show (if direction e = direction e then
          partialSum direction vector (coeff e) (tail N (e, direction e)) 0 else 0) = vector e
        rw [ite_eq_left rfl, partialSum_zero_of_coefficients (fun e' h => (hc1 e' h).2), ← hc2]
  · show (if x.1.1.1.2 = direction x.1.1.1.1 then 0 else vector x.1.1.1.1) ∈ _
    split_ifs with hs
    · exact Submodule.zero_mem _
    · refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
        (y := (Sum.inr (Sum.inr (x.1.1, dartRank N x.1.2, true)) : DegreeReductionEdge N)) rfl ?_ ?_
      · show blockStart N stage x.1.1.1.1 + dartCount N + 2 + (dartRank N x.1.2).val <
          blockStart N stage x.1.1.1.1 + dartCount N + 3 + (dartRank N x.1.2).val
        omega
      · show (if x.1.1.1.2 = direction x.1.1.1.1 then 0 else vector x.1.1.1.1) = _
        rw [ite_eq_right hs]
  · cases b
    · show (if π.1.2 = direction π.1.1 then
        partialSum direction vector (coeff π.1.1) (tail N π.1) i.val else 0) ∈ _
      split_ifs with hs
      · rw [partialSum_eq_add i.isLt]
        refine Submodule.add_mem _ ?_ ?_
        · unfold summand dartSummand
          rw [dite_eq_left i.isLt]
          set τ := (dartRank N).symm ⟨i.val, i.isLt⟩ with hτdef
          split_ifs with hτ
          · by_cases hc : coeff π.1.1 τ.1 = 0
            · rw [hc, zero_smul]
              exact Submodule.zero_mem _
            · have hσ : π.1 = (π.1.1, direction π.1.1) := Prod.ext rfl hs
              have ht : ¬IsTerminal N (tail N (π.1.1, direction π.1.1)) := hσ ▸ π.2
              have h1 := ((hcoeff π.1.1 ht).1 τ.1 hc).1
              have hτi : ¬IsTerminal N (tail N τ) := by
                rw [hτ.2]
                exact π.2
              have hne : π.1 ≠ τ := fun h => hτ.1 (by rw [← h]; exact hs)
              have hr : dartRank N τ = i := by
                rw [hτdef, Equiv.apply_symm_apply]
              refine Submodule.smul_mem _ _ (mem_earlierKnowledge_of_edge (M := degreeReduction N)
                (y := (Sum.inr (Sum.inl ⟨(⟨τ, hτi⟩, π.1), hτ.2.symm, hne⟩) : DegreeReductionEdge N))
                ?_ ?_ ?_)
              · exact congrArg
                  (fun r => (Sum.inr (Sum.inr (π, r, false)) : DegreeReductionVertex N)) hr
              · have hb := blockStart_add_le (stage := stage) h1
                have hi := i.isLt
                have hr' := (dartRank N π.1).isLt
                show blockStart N stage τ.1 + dartCount N + 3 + (dartRank N π.1).val <
                  blockStart N stage π.1.1 + dartCount N - i.val
                omega
              · show (if τ.2 = direction τ.1 then 0 else vector τ.1) = _
                rw [ite_eq_right hτ.1]
          · exact Submodule.zero_mem _
        · by_cases hlt : i.val + 1 < dartCount N
          · refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
              (y := (Sum.inr (Sum.inr (π, ⟨i.val + 1, hlt⟩, false)) : DegreeReductionEdge N))
              ?_ ?_ ?_
            · show predecessor N π ⟨i.val + 1, hlt⟩ false = Sum.inr (Sum.inr (π, i, false))
              exact predecessor_eq_path_iff.mpr ⟨rfl, rfl, rfl⟩
            · show blockStart N stage π.1.1 + dartCount N - (i.val + 1) <
                blockStart N stage π.1.1 + dartCount N - i.val
              omega
            · show (if π.1.2 = direction π.1.1 then
                partialSum direction vector (coeff π.1.1) (tail N π.1) (i.val + 1) else 0) = _
              rw [ite_eq_left hs]
          · rw [partialSum_eq_zero (by omega)]
            exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
    · show (if π.1.2 = direction π.1.1 then 0 else vector π.1.1) ∈ _
      split_ifs with hs
      · exact Submodule.zero_mem _
      · change vector π.1.1 ∈ (degreeReduction N).earlierKnowledge owner _ _ _
          (predecessor N π i true) _
        by_cases h0 : i.val = 0
        · rw [predecessor_eq_nonterminal_iff.mpr ⟨h0, rfl⟩]
          refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
            (y := (Sum.inl π.1.1 : DegreeReductionEdge N)) ?_ ?_ rfl
          · rw [degreeReduction_receiver_inl]
            have hπ : (π.1.1, !direction π.1.1) = π.1 := Prod.ext rfl (Bool.eq_not_of_ne hs).symm
            rw [hπ]
            exact dartImage_nonterminal π
          · show blockStart N stage π.1.1 + dartCount N + 1 <
              blockStart N stage π.1.1 + dartCount N + 2 + i.val
            omega
        · have hj : i.val - 1 < dartCount N := by
            have := i.isLt
            omega
          have hp : predecessor N π i true = Sum.inr (Sum.inr (π, ⟨i.val - 1, hj⟩, true)) :=
            predecessor_eq_path_iff.mpr ⟨rfl, by show i.val - 1 + 1 = i.val; omega, rfl⟩
          rw [hp]
          refine mem_earlierKnowledge_of_edge (M := degreeReduction N)
            (y := (Sum.inr (Sum.inr (π, ⟨i.val - 1, hj⟩, true)) : DegreeReductionEdge N)) rfl ?_ ?_
          · show blockStart N stage π.1.1 + dartCount N + 2 + (i.val - 1) <
              blockStart N stage π.1.1 + dartCount N + 2 + i.val
            omega
          · show (if π.1.2 = direction π.1.1 then 0 else vector π.1.1) = _
            rw [ite_eq_right hs]

theorem degreeReduction_decode
    (hdecode : ∀ j, ∃ e, N.receiver (N.transmissionOf direction vector e) = N.snk (owner j) ∧
      vector e = Pi.single j 1) (j : J) :
    ∃ y, (degreeReduction N).receiver ((degreeReduction N).transmissionOf
      (degreeReductionDirection N direction) (degreeReductionVector N direction vector coeff) y) =
      (degreeReduction N).snk (owner j) ∧
      degreeReductionVector N direction vector coeff y = Pi.single j 1 := by
  obtain ⟨e, hr, hv⟩ := hdecode j
  refine ⟨(Sum.inl e : DegreeReductionEdge N), ?_, hv⟩
  rw [degreeReduction_receiver_inl]
  have h' : tail N (e, !direction e) = N.snk (owner j) :=
    (receiver_transmissionOf direction vector e).symm.trans hr
  have ht : IsTerminal N (tail N (e, !direction e)) := ⟨owner j, Or.inr h'.symm⟩
  rw [dartImage_terminal ht]
  exact congrArg Sum.inl (Subtype.ext h')

theorem degreeReduction_achievesRate {m : ℕ} {direction : N.E → Bool}
    {vector : N.E → N.S × Fin m → F} {stage : N.E → ℕ}
    (hcausal : ∀ e, vector e ∈ N.earlierKnowledge Prod.fst direction vector stage
      (N.sender (N.transmissionOf direction vector e)) (stage e))
    (hdecode : ∀ j, ∃ e, N.receiver (N.transmissionOf direction vector e) = N.snk j.1 ∧
      vector e = Pi.single j 1) :
    (degreeReduction N).AchievesRate F m 1 := by
  have hex : ∀ e, ∃ c : N.E → F, ¬IsTerminal N (tail N (e, direction e)) →
      (∀ e', c e' ≠ 0 → stage e' < stage e ∧
        tail N (e', !direction e') = tail N (e, direction e)) ∧
      vector e = ∑ e', c e' • vector e' := by
    intro e
    by_cases ht : IsTerminal N (tail N (e, direction e))
    · exact ⟨0, fun h => (h ht).elim⟩
    · obtain ⟨c, hc⟩ := exists_coefficients_of_mem_earlierKnowledge (hcausal e) ht
      exact ⟨c, fun _ => hc⟩
  choose coeff hcoeff using hex
  refine ⟨(degreeReduction N).scheduledCode (degreeReductionDirection N direction)
    (degreeReductionVector N direction vector coeff) (degreeReductionStage N stage),
    isLinearCode_scheduledCode (degreeReductionVector_mem hcausal hcoeff)
      (degreeReduction_decode hdecode),
    fun x => ?_⟩
  exact le_of_eq (load_scheduledCode (N := degreeReduction N) _ _ _ x)

end

end Network

end B0083
