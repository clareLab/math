module

public import B0126.Flow.Decomposition
public import B0126.Flow.Forwarding
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.GetD

@[expose] public section

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

theorem sum_range_getD {β : Type*} (h : β → ℕ) (b : β) :
    ∀ Q : List β, ∑ α ∈ Finset.range Q.length, h (Q.getD α b) = (Q.map h).sum
  | [] => by simp
  | x :: Q => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD h b Q, List.map_cons,
      List.sum_cons]
    ring

theorem sum_getD_le {β : Type*} (h : β → ℕ) (b : β) (Q : List β) {K : ℕ}
    (hK : K ≤ Q.length) : ∑ α : Fin K, h (Q.getD α b) ≤ (Q.map h).sum := by
  calc ∑ α : Fin K, h (Q.getD α b) = ∑ α ∈ Finset.range K, h (Q.getD α b) :=
        Fin.sum_univ_eq_sum_range (fun α => h (Q.getD α b)) K
    _ ≤ ∑ α ∈ Finset.range Q.length, h (Q.getD α b) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hK)
    _ = (Q.map h).sum := sum_range_getD h b Q

theorem sum_map_flatMap_replicate {β γ : Type*} (m : β × γ → ℕ) (h : β → ℕ) :
    ∀ P : List (β × γ),
      ((P.flatMap fun p => List.replicate (m p) p.1).map h).sum = (P.map fun p => m p * h p.1).sum
  | [] => by simp
  | p :: P => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap_replicate m h P,
      List.map_replicate, List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]

theorem length_flatMap_replicate {β γ : Type*} (m : β × γ → ℕ) :
    ∀ P : List (β × γ), (P.flatMap fun p => List.replicate (m p) p.1).length = (P.map m).sum
  | [] => by simp
  | p :: P => by
    rw [List.flatMap_cons, List.length_append, List.length_replicate,
      length_flatMap_replicate m P, List.map_cons, List.sum_cons]

theorem mul_sum_le_sum_floor_add_length {β : Type*} (D : ℝ) :
    ∀ P : List (β × ℝ),
      D * (P.map Prod.snd).sum ≤ ((P.map fun p => ⌊D * p.2⌋₊).sum : ℝ) + P.length
  | [] => by simp
  | p :: P => by
    have h1 := Nat.lt_floor_add_one (D * p.2)
    have h2 := mul_sum_le_sum_floor_add_length D P
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem sum_floor_mul_le {β : Type*} {D : ℝ} (hD : 0 ≤ D) (c : β × ℝ → ℕ) :
    ∀ P : List (β × ℝ), (∀ p ∈ P, 0 ≤ p.2) →
      ((P.map fun p => ⌊D * p.2⌋₊ * c p).sum : ℝ) ≤ D * (P.map fun p => p.2 * (c p : ℝ)).sum
  | [], _ => by simp
  | p :: P, hP => by
    have h1 := Nat.floor_le (mul_nonneg hD (hP p List.mem_cons_self))
    have h2 := sum_floor_mul_le hD c P fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have h3 : (⌊D * p.2⌋₊ : ℝ) * c p ≤ D * p.2 * c p :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    linarith

variable (N : B0073.Network)

theorem achievesRate_of_flow {r : ℝ} {f : N.S → N.E → Bool → ℝ} (hf : N.IsMulticommodityFlow r f)
    (P : N.S → List (List (N.E × Bool) × ℝ))
    (hPwalk : ∀ i, ∀ p ∈ P i, IsWalk N (N.src i) p.1 (N.snk i) ∧ 0 ≤ p.2)
    (hPsum : ∀ i, ((P i).map Prod.snd).sum = r)
    (hPle : ∀ i e b, ((P i).map fun p => p.2 * (p.1.count (e, b) : ℝ)).sum ≤ f i e b)
    (F : Type*) [Field F] (D : ℕ) :
    N.AchievesRate F (⌊(D : ℝ) * r⌋₊ - ∑ i, (P i).length) D := by
  set K := ⌊(D : ℝ) * r⌋₊ - ∑ i, (P i).length with hKdef
  let walks : N.S → List (List (N.E × Bool)) := fun i =>
    (P i).flatMap fun p => List.replicate ⌊(D : ℝ) * p.2⌋₊ p.1
  have hlen : ∀ i, K ≤ (walks i).length := by
    intro i
    have h1 := mul_sum_le_sum_floor_add_length (D : ℝ) (P i)
    rw [hPsum i] at h1
    have h2 : ⌊(D : ℝ) * r⌋₊ ≤ ((P i).map fun p => ⌊(D : ℝ) * p.2⌋₊).sum + (P i).length :=
      Nat.floor_le_of_le (by exact_mod_cast h1)
    have h4 : (P i).length ≤ ∑ i, (P i).length :=
      Finset.single_le_sum (f := fun i => (P i).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [walks, length_flatMap_replicate]
    omega
  have hmem : ∀ j : N.S × Fin K, ∃ p ∈ P j.1, (walks j.1).getD j.2 [] = p.1 := by
    intro j
    have hj : (j.2 : ℕ) < (walks j.1).length := lt_of_lt_of_le j.2.2 (hlen j.1)
    rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨p, hp, hpw⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
    exact ⟨p, hp, (List.mem_replicate.mp hpw).2⟩
  refine achievesRate_of_walks (fun j => (walks j.1).getD j.2 []) (fun j => ?_) (fun e => ?_)
  · obtain ⟨p, hp, hpw⟩ := hmem j
    rw [hpw]
    exact (hPwalk j.1 p hp).1
  · have hb : ∀ i b, ∑ α : Fin K, ((walks i).getD α []).count (e, b) ≤
        ((P i).map fun p => ⌊(D : ℝ) * p.2⌋₊ * p.1.count (e, b)).sum := by
      intro i b
      refine (sum_getD_le (fun W => W.count (e, b)) [] (walks i) (hlen i)).trans_eq ?_
      exact sum_map_flatMap_replicate (fun p => ⌊(D : ℝ) * p.2⌋₊) (fun W => W.count (e, b)) (P i)
    have hr : ∀ i b, ((∑ α : Fin K, ((walks i).getD α []).count (e, b) : ℕ) : ℝ) ≤
        D * f i e b := by
      intro i b
      refine (Nat.cast_le.mpr (hb i b)).trans ?_
      refine (sum_floor_mul_le (Nat.cast_nonneg D) (fun p => p.1.count (e, b)) (P i)
        fun p hp => (hPwalk i p hp).2).trans ?_
      exact mul_le_mul_of_nonneg_left (hPle i e b) (Nat.cast_nonneg D)
    have hreal : ((∑ j : N.S × Fin K, (((walks j.1).getD j.2 []).count (e, true) +
        ((walks j.1).getD j.2 []).count (e, false)) : ℕ) : ℝ) ≤ ((N.cap e * D : ℕ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      push_cast
      calc ∑ i, ∑ α : Fin K, (((((walks i).getD α []).count (e, true) : ℕ) : ℝ) +
            ((((walks i).getD α []).count (e, false) : ℕ) : ℝ))
          = ∑ i, (((∑ α : Fin K, ((walks i).getD α []).count (e, true) : ℕ) : ℝ) +
            ((∑ α : Fin K, ((walks i).getD α []).count (e, false) : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast
            rw [Finset.sum_add_distrib]
        _ ≤ ∑ i, ((D : ℝ) * f i e true + D * f i e false) :=
            Finset.sum_le_sum fun i _ => add_le_add (hr i true) (hr i false)
        _ = D * ∑ i, (f i e true + f i e false) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ D * N.cap e := mul_le_mul_of_nonneg_left (hf.2.1 e) (Nat.cast_nonneg D)
        _ = N.cap e * D := mul_comm _ _
    exact Nat.cast_le.mp hreal

theorem ofReal_le_linearCodingCapacity {r : ℝ} (hr : 0 ≤ r) {f : N.S → N.E → Bool → ℝ}
    (hf : N.IsMulticommodityFlow r f) (F : Type*) [Field F] :
    ENNReal.ofReal r ≤ N.linearCodingCapacity F := by
  have hdec : ∀ i, ∃ P : List (List (N.E × Bool) × ℝ),
      (∀ p ∈ P, IsWalk N (N.src i) p.1 (N.snk i) ∧ 0 ≤ p.2) ∧ (P.map Prod.snd).sum = r ∧
      ∀ e b, (P.map fun p => p.2 * (p.1.count (e, b) : ℝ)).sum ≤ f i e b := fun i =>
    exists_walk_decomposition _ (f i) r le_rfl (hf.1 i) hr (N.src i) (N.snk i) fun v => by
      rw [hf.2.2 i v]
      congr 1 <;> exact if_congr eq_comm rfl rfl
  choose P hPwalk hPsum hPle using hdec
  set M := ∑ i, (P i).length
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨D, hD⟩ := exists_nat_gt (((M : ℝ) + 1) / ε)
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hDpos : (0 : ℝ) < D := lt_of_le_of_lt (by positivity) hD
  have hDnat : 0 < D := Nat.cast_pos.mp hDpos
  have hach := achievesRate_of_flow N hf P hPwalk hPsum hPle F D
  set K := ⌊(D : ℝ) * r⌋₊ - M
  have hK : (⌊(D : ℝ) * r⌋₊ : ℝ) ≤ K + M := by
    exact_mod_cast (le_tsub_add : ⌊(D : ℝ) * r⌋₊ ≤ ⌊(D : ℝ) * r⌋₊ - M + M)
  have hfl := Nat.lt_floor_add_one ((D : ℝ) * r)
  have hD' : (M : ℝ) + 1 < ε * D := (div_lt_iff₀ hεpos).mp hD |>.trans_eq (mul_comm _ _)
  have hreal : r ≤ (K : ℝ) / D + ε := by
    have : r - ε ≤ (K : ℝ) / D := by
      rw [le_div_iff₀ hDpos]
      linarith
    linarith
  calc ENNReal.ofReal r ≤ ENNReal.ofReal ((K : ℝ) / D + ε) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((K : ℝ) / D) + ε := by
        rw [ENNReal.ofReal_add (by positivity) hεpos.le, ENNReal.ofReal_coe_nnreal]
    _ = (K : ℝ≥0∞) / D + ε := by
        rw [ENNReal.ofReal_div_of_pos hDpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ N.linearCodingCapacity F + ε := by
        gcongr
        unfold linearCodingCapacity
        exact le_iSup₂_of_le K D (le_iSup₂_of_le hDnat hach le_rfl)

theorem fractionalFlowRate_le_linearCodingCapacity (F : Type*) [Field F] :
    N.fractionalFlowRate ≤ N.linearCodingCapacity F := by
  unfold fractionalFlowRate
  exact iSup_le fun r => iSup_le fun hr => iSup_le fun ⟨f, hf⟩ =>
    ofReal_le_linearCodingCapacity N hr hf F

end Network

end B0126
