module

public import B0155.Chain.Interchange
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem two_mul_interchangeRates {k : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (x y : Fin k ↪ Fin n) :
    2 * interchangeRates k w x y = ∑ a, ∑ b,
      if a ≠ b ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0 := by
  have hsplit : ∀ a b : Fin n,
      (if a ≠ b ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0) =
        (if a < b ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0) +
        (if b < a ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, lt_asymm h]
    · simp [h]
    · simp [h, h.ne', lt_asymm h]
  have hB : (∑ a : Fin n, ∑ b : Fin n,
      if b < a ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b else 0) =
        interchangeRates k w x y := by
    unfold interchangeRates
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Equiv.swap_comm b a, hw.apply a b]
  simp only [hsplit, Finset.sum_add_distrib, hB]
  unfold interchangeRates
  ring

def relabelEmbedding {k : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) where
  toFun x := x.trans σ.toEmbedding
  invFun x := x.trans σ.symm.toEmbedding
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem swap_apply_relabel (σ : Equiv.Perm (Fin n)) (a b z : Fin n) :
    Equiv.swap (σ a) (σ b) (σ z) = σ (Equiv.swap a b z) := by
  rw [Equiv.swap_apply_apply]
  simp

theorem interchangeRates_relabel {k : ℕ} {w w' : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (hw' : w'.IsSymm) (σ : Equiv.Perm (Fin n)) (h : ∀ i j, w' (σ i) (σ j) = w i j)
    (x y : Fin k ↪ Fin n) :
    interchangeRates k w' (relabelEmbedding σ x) (relabelEmbedding σ y) =
      interchangeRates k w x y := by
  have h1 := two_mul_interchangeRates hw x y
  have h2 := two_mul_interchangeRates hw' (relabelEmbedding σ x) (relabelEmbedding σ y)
  have hsum : (∑ a, ∑ b, if a ≠ b ∧ ((relabelEmbedding σ y : Fin k ↪ Fin n) : Fin k → Fin n) =
      Equiv.swap a b ∘ (relabelEmbedding σ x : Fin k ↪ Fin n) ∧
        relabelEmbedding σ y ≠ relabelEmbedding σ x then w' a b else 0) =
      ∑ a, ∑ b, if a ≠ b ∧ (y : Fin k → Fin n) = Equiv.swap a b ∘ x ∧ y ≠ x then w a b
        else 0 := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b _ => if_congr ?_ (h a b) rfl
    have e2 : ((relabelEmbedding σ y : Fin k ↪ Fin n) : Fin k → Fin n) =
        Equiv.swap (σ a) (σ b) ∘ (relabelEmbedding σ x : Fin k ↪ Fin n) ↔
        (y : Fin k → Fin n) = Equiv.swap a b ∘ x := by
      constructor
      · intro hh
        funext i
        have hi := congrFun hh i
        simp only [relabelEmbedding, Equiv.coe_fn_mk, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.comp_apply, swap_apply_relabel] at hi
        exact σ.injective hi
      · intro hh
        funext i
        simp only [relabelEmbedding, Equiv.coe_fn_mk, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.comp_apply, swap_apply_relabel, hh]
    exact and_congr σ.injective.ne_iff (and_congr e2 (relabelEmbedding σ).injective.ne_iff)
  linarith

def relabelFunction {k : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin k → Fin n) ≃ (Fin k → Fin n) where
  toFun x := σ ∘ x
  invFun x := σ.symm ∘ x
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem independentWalksRates_relabel {k : ℕ} {w w' : Matrix (Fin n) (Fin n) ℝ}
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, w' (σ i) (σ j) = w i j) (x y : Fin k → Fin n) :
    independentWalksRates k w' (relabelFunction σ x) (relabelFunction σ y) =
      independentWalksRates k w x y := by
  unfold independentWalksRates
  refine Finset.sum_congr rfl fun ν _ => if_congr ?_ (h (x ν) (y ν)) rfl
  exact forall_congr' fun μ => imp_congr_right fun _ => σ.injective.eq_iff

theorem unitRates_relabel {G G' : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, G'.Adj (σ i) (σ j) ↔ G.Adj i j) (i j : Fin n) :
    unitRates G' (σ i) (σ j) = unitRates G i j := by
  classical
  rw [unitRates_apply, unitRates_apply]
  exact if_congr (h i j) rfl rfl

theorem worstCaseDistance_interchange_relabel {G G' : SimpleGraph (Fin n)} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, G'.Adj (σ i) (σ j) ↔ G.Adj i j) (t : ℝ) :
    worstCaseDistance (generator (interchangeRates k (unitRates G'))) t =
      worstCaseDistance (generator (interchangeRates k (unitRates G))) t :=
  worstCaseDistance_equiv (relabelEmbedding σ) (interchangeRates_relabel (unitRates_isSymm G)
    (unitRates_isSymm G') σ (unitRates_relabel σ h)) t

theorem worstCaseDistance_independentWalks_relabel {G G' : SimpleGraph (Fin n)} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, G'.Adj (σ i) (σ j) ↔ G.Adj i j) (t : ℝ) :
    worstCaseDistance (generator (independentWalksRates k (unitRates G'))) t =
      worstCaseDistance (generator (independentWalksRates k (unitRates G))) t :=
  worstCaseDistance_equiv (relabelFunction σ)
    (independentWalksRates_relabel σ (unitRates_relabel σ h)) t

theorem mixingTime_interchange_relabel {G G' : SimpleGraph (Fin n)} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, G'.Adj (σ i) (σ j) ↔ G.Adj i j) (ε : ℝ) :
    mixingTime (generator (interchangeRates k (unitRates G'))) ε =
      mixingTime (generator (interchangeRates k (unitRates G))) ε :=
  mixingTime_equiv (relabelEmbedding σ) (interchangeRates_relabel (unitRates_isSymm G)
    (unitRates_isSymm G') σ (unitRates_relabel σ h)) ε

theorem mixingTime_independentWalks_relabel {G G' : SimpleGraph (Fin n)} (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, G'.Adj (σ i) (σ j) ↔ G.Adj i j) (ε : ℝ) :
    mixingTime (generator (independentWalksRates k (unitRates G'))) ε =
      mixingTime (generator (independentWalksRates k (unitRates G))) ε :=
  mixingTime_equiv (relabelFunction σ)
    (independentWalksRates_relabel σ (unitRates_relabel σ h)) ε

theorem eq_of_reachable_of_forall_not_adj {V : Type} {G : SimpleGraph V} {v w : V}
    (hv : ∀ u, ¬ G.Adj v u) (h : G.Reachable v w) : v = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons ha _ => exact absurd ha (hv _)

theorem eq_top_of_connected_fin_two (G : SimpleGraph (Fin 2)) (hG : G.Connected) : G = ⊤ := by
  have h01 : G.Adj 0 1 := by
    by_contra hne
    have hv : ∀ u, ¬ G.Adj 0 u := by
      intro u
      fin_cases u
      · exact G.irrefl
      · exact hne
    exact absurd (eq_of_reachable_of_forall_not_adj hv (hG.preconnected 0 1)) (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h01.symm]

theorem connected_fin_three (G : SimpleGraph (Fin 3)) (hG : G.Connected) :
    G = ⊤ ∨ ∃ σ : Equiv.Perm (Fin 3), ∀ i j,
      G.Adj (σ i) (σ j) ↔ (SimpleGraph.pathGraph 3).Adj i j := by
  have isolated : ∀ v w : Fin 3, v ≠ w → ¬ ∀ u, ¬ G.Adj v u := fun v w hvw hv =>
    hvw (eq_of_reachable_of_forall_not_adj hv (hG.preconnected v w))
  have h10 : G.Adj 1 0 ↔ G.Adj 0 1 := G.adj_comm 1 0
  have h20 : G.Adj 2 0 ↔ G.Adj 0 2 := G.adj_comm 2 0
  have h21 : G.Adj 2 1 ↔ G.Adj 1 2 := G.adj_comm 2 1
  by_cases h01 : G.Adj 0 1 <;> by_cases h02 : G.Adj 0 2 <;> by_cases h12 : G.Adj 1 2
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h01, h02, h12]
  · right
    refine ⟨Equiv.swap 0 1, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def, SimpleGraph.pathGraph_adj, h10, h20, h21, h01, h02, h12]
  · right
    refine ⟨1, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.pathGraph_adj, h10, h20, h21, h01, h02, h12]
  · exact (isolated 2 0 (by decide) fun u => by
      fin_cases u <;> simp [h20, h21, h02, h12]).elim
  · right
    refine ⟨Equiv.swap 1 2, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def, SimpleGraph.pathGraph_adj, h10, h20, h21, h01, h02, h12]
  · exact (isolated 1 0 (by decide) fun u => by
      fin_cases u <;> simp [h10, h01, h12]).elim
  · exact (isolated 0 1 (by decide) fun u => by
      fin_cases u <;> simp [h01, h02]).elim
  · exact (isolated 0 1 (by decide) fun u => by
      fin_cases u <;> simp [h01, h02]).elim

end

end B0155
