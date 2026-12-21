module

public import B0035.Parity
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

theorem adjMatrix_blowup {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (x y : V × Fin b) : (blowup G b).adjMatrix ℝ x y = G.adjMatrix ℝ x.1 y.1 := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  rfl

variable {n a b : ℕ} [NeZero n]

def countM (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) (i u : ZMod n) : ℕ :=
  (univ.filter fun s : Fin b => (σ (i, s)).1 = u).card

noncomputable def countQ (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) :
    Matrix (ZMod n) (ZMod n) ℝ := fun i u => (countM σ i u : ℝ) / b

theorem sum_fiber (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) (g : ZMod n → ZMod n → ℝ) :
    ∑ x : ZMod n × Fin b, g x.1 (σ x).1 = ∑ i, ∑ u, (countM σ i u : ℝ) * g i u := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_fiberwise univ (fun s : Fin b => (σ (i, s)).1) (fun s => g i (σ (i, s)).1)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : ∀ s ∈ univ.filter (fun s : Fin b => (σ (i, s)).1 = u), g i (σ (i, s)).1 = g i u :=
    fun s hs => by rw [(Finset.mem_filter.1 hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem sum_countM_row (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) (i : ZMod n) :
    ∑ u, countM σ i u = b := by
  unfold countM
  have h := Finset.sum_fiberwise univ (fun s : Fin b => (σ (i, s)).1) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem sum_countM_col (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) (u : ZMod n) :
    ∑ i, (countM σ i u : ℝ) = b := by
  have h := sum_fiber σ (fun _ u' => if u' = u then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  rw [Fintype.sum_equiv σ (fun x => if (σ x).1 = u then (1 : ℝ) else 0)
    (fun y => if y.1 = u then (1 : ℝ) else 0) (fun x => rfl), Fintype.sum_prod_type]
  have e : ∀ i' : ZMod n, ∑ t : Fin b, (if (i', t).1 = u then (1 : ℝ) else 0)
      = if i' = u then (b : ℝ) else 0 := by
    intro i'
    by_cases h' : i' = u <;> simp [h']
  rw [Finset.sum_congr rfl fun i' _ => e i', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem countQ_mem (hb : 1 ≤ b) (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) :
    countQ σ ∈ doublyStochastic ℝ (ZMod n) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i u => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun i => ?_, fun u => ?_⟩
  · unfold countQ
    rw [← Finset.sum_div]
    have h := sum_countM_row σ i
    have h' : ∑ u, (countM σ i u : ℝ) = b := by exact_mod_cast h
    rw [h', div_self hb']
  · unfold countQ
    rw [← Finset.sum_div, sum_countM_col σ u, div_self hb']

omit [NeZero n] in
theorem countQ_isBInt (hb : 1 ≤ b) (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) :
    IsBInt n b (countQ σ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro i u
  refine ⟨countM σ i u, ?_⟩
  unfold countQ
  rw [mul_div_cancel₀ _ hb']
  rfl

theorem costPerm_blowup (P : Params n a) (hb : 1 ≤ b) (σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b)) :
    costPerm (blowup (graphG n a) b) (blowup (graphH n a) b) σ =
      (b : ℝ) ^ 2 * cost n a (countQ σ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold costPerm
  simp only [adjMatrix_blowup, adjMatrix_graphG P, adjMatrix_graphH P]
  calc ∑ x : ZMod n × Fin b, ∑ x' : ZMod n × Fin b,
        |(aadj n a x.1 x'.1 : ℝ) - badj n a (σ x).1 (σ x').1|
      = ∑ i, ∑ u, (countM σ i u : ℝ)
          * ∑ x' : ZMod n × Fin b, |(aadj n a i x'.1 : ℝ) - badj n a u (σ x').1| :=
        sum_fiber σ (fun i u => ∑ x' : ZMod n × Fin b,
          |(aadj n a i x'.1 : ℝ) - badj n a u (σ x').1|)
    _ = ∑ i, ∑ u, (countM σ i u : ℝ)
          * ∑ j, ∑ v, (countM σ j v : ℝ) * |(aadj n a i j : ℝ) - badj n a u v| := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
        rw [sum_fiber σ (fun j v => |(aadj n a i j : ℝ) - badj n a u v|)]
    _ = (b : ℝ) ^ 2 * cost n a (countQ σ) := by
        unfold cost countQ
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => ?_
        field_simp

theorem exists_perm_of_count (K : ZMod n → ZMod n → ℕ) (hr : ∀ i, ∑ u, K i u = b)
    (hc : ∀ u, ∑ i, K i u = b) :
    ∃ σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b), ∀ i u, countM σ i u = K i u := by
  have hK : ∀ i u, K i u ≤ b := fun i u => by
    rw [← hr i]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  have hfin : ∀ m : ℕ, m ≤ b → ∑ k : Fin b, (if k.val < m then 1 else 0) = m := by
    intro m hm
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then 1 else 0) b]
    rw [sum_range_boole_eq b (range m) (fun k => k < m) fun k => by
      simp only [Finset.mem_range]; omega, Finset.card_range, Nat.cast_id]
  let T := {x : ZMod n × ZMod n × Fin b // x.2.2.val < K x.1 x.2.1}
  have hcount : ∀ (p : ZMod n → ZMod n → Prop) [∀ i u, Decidable (p i u)],
      Fintype.card {t : T // p t.1.1 t.1.2.1} = ∑ i, ∑ u, if p i u then K i u else 0 := by
    intro p _
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : ZMod n × ZMod n × Fin b => x.2.2.val < K x.1 x.2.1)
      (fun x : ZMod n × ZMod n × Fin b => p x.1 x.2.1)), Fintype.card_subtype,
      Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hp : p i u
    · simp only [hp, and_true, ite_true]
      exact hfin (K i u) (hK i u)
    · simp [hp]
  have hsrc : ∀ i, Fintype.card {t : T // t.1.1 = i} = b := by
    intro i
    rw [hcount (fun i' _ => i' = i), Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hr i
  have htgt : ∀ u, Fintype.card {t : T // t.1.2.1 = u} = b := by
    intro u
    rw [hcount (fun _ u' => u' = u)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hc u
  let e1 : T ≃ ZMod n × Fin b :=
    (Equiv.sigmaFiberEquiv (fun t : T => t.1.1)).symm.trans
      ((Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (hsrc i)).trans
        (Equiv.sigmaEquivProd _ _))
  let e2 : T ≃ ZMod n × Fin b :=
    (Equiv.sigmaFiberEquiv (fun t : T => t.1.2.1)).symm.trans
      ((Equiv.sigmaCongrRight fun u => Fintype.equivFinOfCardEq (htgt u)).trans
        (Equiv.sigmaEquivProd _ _))
  have he1 : ∀ t, (e1 t).1 = t.1.1 := fun t => rfl
  have he2 : ∀ t, (e2 t).1 = t.1.2.1 := fun t => rfl
  refine ⟨e1.symm.trans e2, fun i u => ?_⟩
  have hc1 : countM (e1.symm.trans e2) i u
      = ∑ x : ZMod n × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0) := by
    have hR : ∑ x : ZMod n × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0)
        = ∑ s : Fin b, (if (e2 (e1.symm (i, s))).1 = u then 1 else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun i' _ hi' => by simp [hi'])
        (by simp)]
      exact Finset.sum_congr rfl fun s _ => by simp
    rw [hR]
    unfold countM
    rw [Finset.card_filter]
    rfl
  have hc2 : ∑ x : ZMod n × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0)
      = ∑ t : T, (if t.1.1 = i ∧ t.1.2.1 = u then 1 else 0) := by
    refine Fintype.sum_equiv e1.symm _ _ fun x => ?_
    have hx1 : x.1 = (e1.symm x).1.1 := by rw [← he1 (e1.symm x), Equiv.apply_symm_apply]
    rw [he2, hx1]
  have hc3 : ∑ t : T, (if t.1.1 = i ∧ t.1.2.1 = u then 1 else 0) = K i u := by
    have h := hcount (fun i' u' => i' = i ∧ u' = u)
    rw [Fintype.card_subtype, Finset.card_filter] at h
    rw [h, Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
      Finset.sum_eq_single u (fun u' _ hu' => by simp [hu']) (by simp)]
    simp
  rw [hc1, hc2, hc3]

theorem exists_countQ (hb : 1 ≤ b) {Q : Matrix (ZMod n) (ZMod n) ℝ}
    (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hI : IsBInt n b Q) :
    ∃ σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b), countQ σ = Q := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  choose K hK using hI
  have hK0 : ∀ i u, 0 ≤ K i u := by
    intro i u
    have h0 : (0 : ℝ) ≤ K i u := by
      rw [← hK i u]; exact mul_nonneg hb'.le (nonneg_of_mem_doublyStochastic hQ)
    exact_mod_cast h0
  have hKr : ∀ i u, (((K i u).toNat : ℕ) : ℝ) = b * Q i u := by
    intro i u
    have h1 : ((K i u).toNat : ℤ) = K i u := Int.toNat_of_nonneg (hK0 i u)
    have h2 : (((K i u).toNat : ℕ) : ℝ) = ((K i u : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2, hK i u]
  have hr : ∀ i, ∑ u, (K i u).toNat = b := by
    intro i
    have h : ((∑ u, (K i u).toNat : ℕ) : ℝ) = b := by
      push_cast
      simp only [hKr]
      rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hQ, mul_one]
    exact_mod_cast h
  have hc : ∀ u, ∑ i, (K i u).toNat = b := by
    intro u
    have h : ((∑ i, (K i u).toNat : ℕ) : ℝ) = b := by
      push_cast
      simp only [hKr]
      rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hQ, mul_one]
    exact_mod_cast h
  obtain ⟨σ, hσ⟩ := exists_perm_of_count (fun i u => (K i u).toNat) hr hc
  refine ⟨σ, ?_⟩
  ext i u
  unfold countQ
  rw [hσ, hKr]
  field_simp

theorem deltaEd_blowup_eq_db (P : Params n a) (hb : 1 ≤ b) :
    deltaEd (blowup (graphG n a) b) (blowup (graphH n a) b) = db n a b / (n : ℝ) ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hbdd : BddBelow (Set.range fun σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b) =>
      costPerm (blowup (graphG n a) b) (blowup (graphH n a) b) σ) := (Set.finite_range _).bddBelow
  obtain ⟨hm, hI, -⟩ := shift_cost_exact P b hb
  have hne : Nonempty {Q : Matrix (ZMod n) (ZMod n) ℝ //
      Q ∈ doublyStochastic ℝ (ZMod n) ∧ IsBInt n b Q} := ⟨⟨_, hm, hI⟩⟩
  have key : (⨅ σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b),
      costPerm (blowup (graphG n a) b) (blowup (graphH n a) b) σ) = (b : ℝ) ^ 2 * db n a b := by
    apply le_antisymm
    · have h : (⨅ σ : (ZMod n × Fin b) ≃ (ZMod n × Fin b),
          costPerm (blowup (graphG n a) b) (blowup (graphH n a) b) σ) / (b : ℝ) ^ 2 ≤ db n a b := by
        refine le_ciInf fun Q => ?_
        obtain ⟨σ, hσ⟩ := exists_countQ hb Q.2.1 Q.2.2
        rw [div_le_iff₀ (by positivity), mul_comm, ← hσ, ← costPerm_blowup P hb σ]
        exact ciInf_le hbdd σ
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    · refine le_ciInf fun σ => ?_
      rw [costPerm_blowup P hb σ]
      exact mul_le_mul_of_nonneg_left
        (ciInf_le bdd_db ⟨countQ σ, countQ_mem hb σ, countQ_isBInt hb σ⟩) (sq_nonneg _)
  unfold deltaEd
  rw [key, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  field_simp

theorem blowup_bounds (P : Params n a) (hb : 1 ≤ b) :
    ((n : ℝ) + a + (n - a) * eta b ^ 2 - 256 * n / Real.logb 2 n ≤
        (n : ℝ) ^ 2 * deltaEd (blowup (graphG n a) b) (blowup (graphH n a) b) ∧
      (n : ℝ) ^ 2 * deltaEd (blowup (graphG n a) b) (blowup (graphH n a) b) ≤
        n + a - 1 + (n - a - 1) * eta b ^ 2) ∧
    ((n : ℝ) + a - 256 * n / Real.logb 2 n ≤ (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ∧
      (n : ℝ) ^ 2 * deltaOT (graphG n a) (graphH n a) ≤ n + a - 1) := by
  have hn : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rw [deltaEd_blowup_eq_db P hb, deltaOT_eq_dinf P, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
  exact ⟨db_bounds P b hb, dinf_bounds P⟩

end B0035
