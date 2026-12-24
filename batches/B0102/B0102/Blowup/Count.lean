module

public import B0102.Statements.Main

@[expose] public section

open Finset

namespace B0102.Blowup

open B0035.Statements

theorem adjMatrix_blowup {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (x y : V × Fin b) : (blowup G b).adjMatrix ℝ x y = G.adjMatrix ℝ x.1 y.1 := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}

def fiberCount (σ : (V × Fin b) ≃ (V × Fin b)) (i u : V) : ℕ :=
  (univ.filter fun s : Fin b => (σ (i, s)).1 = u).card

theorem sum_eq_sum_fiberCount (σ : (V × Fin b) ≃ (V × Fin b)) (g : V → V → ℝ) :
    ∑ x : V × Fin b, g x.1 (σ x).1 = ∑ i, ∑ u, (fiberCount σ i u : ℝ) * g i u := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.sum_fiberwise univ (fun s : Fin b => (σ (i, s)).1) (fun s => g i (σ (i, s)).1)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h : ∀ s ∈ univ.filter (fun s : Fin b => (σ (i, s)).1 = u), g i (σ (i, s)).1 = g i u :=
    fun s hs => by rw [(Finset.mem_filter.1 hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem sum_fiberCount_row (σ : (V × Fin b) ≃ (V × Fin b)) (i : V) :
    ∑ u, fiberCount σ i u = b := by
  unfold fiberCount
  have h := Finset.sum_fiberwise univ (fun s : Fin b => (σ (i, s)).1) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem sum_fiberCount_col (σ : (V × Fin b) ≃ (V × Fin b)) (u : V) :
    ∑ i, (fiberCount σ i u : ℝ) = b := by
  have h := sum_eq_sum_fiberCount σ (fun _ u' => if u' = u then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [← h]
  rw [Fintype.sum_equiv σ (fun x => if (σ x).1 = u then (1 : ℝ) else 0)
    (fun y => if y.1 = u then (1 : ℝ) else 0) (fun x => rfl), Fintype.sum_prod_type]
  have e : ∀ i' : V, ∑ t : Fin b, (if (i', t).1 = u then (1 : ℝ) else 0)
      = if i' = u then (b : ℝ) else 0 := by
    intro i'
    by_cases h' : i' = u <;> simp [h']
  rw [Finset.sum_congr rfl fun i' _ => e i', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem exists_perm_of_fiberCount (K : V → V → ℕ) (hr : ∀ i, ∑ u, K i u = b)
    (hc : ∀ u, ∑ i, K i u = b) :
    ∃ σ : (V × Fin b) ≃ (V × Fin b), ∀ i u, fiberCount σ i u = K i u := by
  have hK : ∀ i u, K i u ≤ b := fun i u => by
    rw [← hr i]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  have hfin : ∀ m : ℕ, m ≤ b → ∑ k : Fin b, (if k.val < m then 1 else 0) = m := by
    intro m hm
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then 1 else 0) b]
    rw [sum_boole]
    have e : (range b).filter (fun k => k < m) = range m := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [e, card_range, Nat.cast_id]
  let T := {x : V × V × Fin b // x.2.2.val < K x.1 x.2.1}
  have hcount : ∀ (p : V → V → Prop) [∀ i u, Decidable (p i u)],
      Fintype.card {t : T // p t.1.1 t.1.2.1} = ∑ i, ∑ u, if p i u then K i u else 0 := by
    intro p _
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : V × V × Fin b => x.2.2.val < K x.1 x.2.1)
      (fun x : V × V × Fin b => p x.1 x.2.1)), Fintype.card_subtype,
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
  let e1 : T ≃ V × Fin b :=
    (Equiv.sigmaFiberEquiv (fun t : T => t.1.1)).symm.trans
      ((Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (hsrc i)).trans
        (Equiv.sigmaEquivProd _ _))
  let e2 : T ≃ V × Fin b :=
    (Equiv.sigmaFiberEquiv (fun t : T => t.1.2.1)).symm.trans
      ((Equiv.sigmaCongrRight fun u => Fintype.equivFinOfCardEq (htgt u)).trans
        (Equiv.sigmaEquivProd _ _))
  have he1 : ∀ t, (e1 t).1 = t.1.1 := fun t => rfl
  have he2 : ∀ t, (e2 t).1 = t.1.2.1 := fun t => rfl
  refine ⟨e1.symm.trans e2, fun i u => ?_⟩
  have hc1 : fiberCount (e1.symm.trans e2) i u
      = ∑ x : V × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0) := by
    have hR : ∑ x : V × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0)
        = ∑ s : Fin b, (if (e2 (e1.symm (i, s))).1 = u then 1 else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun i' _ hi' => by simp [hi'])
        (by simp)]
      exact Finset.sum_congr rfl fun s _ => by simp
    rw [hR]
    unfold fiberCount
    rw [Finset.card_filter]
    rfl
  have hc2 : ∑ x : V × Fin b, (if x.1 = i ∧ (e2 (e1.symm x)).1 = u then 1 else 0)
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

end B0102.Blowup
