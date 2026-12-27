module

public import B0047.Cut.Contraction

@[expose] public section

namespace B0170

open B0047

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem exists_minGeneralizedEntropy_eq (w : V ⊕ L → V ⊕ L → ℝ) (h : Finset V → ℝ)
    (S : Finset L) :
    ∃ W : Finset V, cutWeight w (W.disjSum S) + h W = minGeneralizedEntropy w h S := by
  obtain ⟨W, -, hW⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun W : Finset V => cutWeight w (W.disjSum S) + h W)
  exact ⟨W, hW.symm⟩

theorem minGeneralizedEntropy_le (w : V ⊕ L → V ⊕ L → ℝ) (h : Finset V → ℝ) (S : Finset L)
    (W : Finset V) : minGeneralizedEntropy w h S ≤ cutWeight w (W.disjSum S) + h W :=
  Finset.inf'_le (fun W : Finset V => cutWeight w (W.disjSum S) + h W) (Finset.mem_univ W)

theorem le_of_contraction_bulk {l r : ℕ} (I : Fin l → Finset L) (J : Fin r → Finset L)
    (a : Fin l → ℕ) (b : Fin r → ℕ) (f : (Fin l → Bool) → Fin r → Bool)
    (hbd : ∀ p, f (fun i => decide (p ∈ I i)) = fun j => decide (p ∈ J j))
    (hc : ∀ x x', ∑ j, b j * (if f x j = f x' j then 0 else 1) ≤
      ∑ i, a i * (if x i = x' i then 0 else 1))
    {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u) (hn : ∀ u v, 0 ≤ w u v)
    (h : Finset V → ℝ)
    (hbulk : ∀ (W : Fin l → Finset V) (U : Fin r → Finset V),
      (∀ j v, v ∈ U j ↔ f (fun i => decide (v ∈ W i)) j = true) →
      ∑ j, (b j : ℝ) * h (U j) ≤ ∑ i, (a i : ℝ) * h (W i)) :
    ∑ j, (b j : ℝ) * minGeneralizedEntropy w h (J j) ≤
      ∑ i, (a i : ℝ) * minGeneralizedEntropy w h (I i) := by
  choose W hW using fun i => exists_minGeneralizedEntropy_eq w h (I i)
  obtain ⟨x, hx⟩ : ∃ x : V ⊕ L → Fin l → Bool,
      ∀ u i, x u i = decide (u ∈ (W i).disjSum (I i)) :=
    ⟨fun u i => decide (u ∈ (W i).disjSum (I i)), fun _ _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin r → Finset V,
      ∀ j v, v ∈ U j ↔ f (fun i => decide (v ∈ W i)) j = true :=
    ⟨fun j => Finset.univ.filter fun v => f (fun i => decide (v ∈ W i)) j = true,
      fun j v => by simp⟩
  have hxl : ∀ v, x (Sum.inl v) = fun i => decide (v ∈ W i) := by
    intro v
    funext i
    rw [hx]
    simp
  have hxr : ∀ p, x (Sum.inr p) = fun i => decide (p ∈ I i) := by
    intro p
    funext i
    rw [hx]
    simp
  have hUJ : ∀ j u, u ∈ (U j).disjSum (J j) ↔ f (x u) j = true := by
    intro j u
    rcases u with v | p
    · rw [Finset.inl_mem_disjSum, hxl, hU]
    · rw [Finset.inr_mem_disjSum, hxr, hbd p]
      simp
  have hsep' : ∀ j u v, sep ((U j).disjSum (J j)) u v =
      if f (x u) j = f (x v) j then 0 else 1 := by
    intro j u v
    simp only [sep, hUJ]
    cases f (x u) j <;> cases f (x v) j <;> simp
  have hsep : ∀ i u v, sep ((W i).disjSum (I i)) u v = if x u i = x v i then 0 else 1 := by
    intro i u v
    simp only [sep, hx]
    by_cases hu : u ∈ (W i).disjSum (I i) <;> by_cases hv : v ∈ (W i).disjSum (I i) <;>
      simp [hu, hv]
  have hcR : ∀ y y' : Fin l → Bool, ∑ j, (b j : ℝ) * (if f y j = f y' j then 0 else 1) ≤
      ∑ i, (a i : ℝ) * (if y i = y' i then 0 else 1) := by
    intro y y'
    exact_mod_cast hc y y'
  have e1 : 2 * ∑ j, (b j : ℝ) * cutWeight w ((U j).disjSum (J j)) =
      ∑ u, ∑ v, w u v * ∑ j, (b j : ℝ) * (if f (x u) j = f (x v) j then 0 else 1) := by
    rw [← sum_mul_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, two_mul_cutWeight hs]
    simp only [hsep']
  have e2 : 2 * ∑ i, (a i : ℝ) * cutWeight w ((W i).disjSum (I i)) =
      ∑ u, ∑ v, w u v * ∑ i, (a i : ℝ) * (if x u i = x v i then 0 else 1) := by
    rw [← sum_mul_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, two_mul_cutWeight hs]
    simp only [hsep]
  have e3 : ∑ u, ∑ v, w u v * ∑ j, (b j : ℝ) * (if f (x u) j = f (x v) j then 0 else 1) ≤
      ∑ u, ∑ v, w u v * ∑ i, (a i : ℝ) * (if x u i = x v i then 0 else 1) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hcR (x u) (x v)) (hn u v)
  have e4 : ∑ j, (b j : ℝ) * minGeneralizedEntropy w h (J j) ≤
      ∑ j, (b j : ℝ) * (cutWeight w ((U j).disjSum (J j)) + h (U j)) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (minGeneralizedEntropy_le w h (J j) (U j)) (Nat.cast_nonneg _)
  have e5 : ∑ i, (a i : ℝ) * minGeneralizedEntropy w h (I i) =
      ∑ i, (a i : ℝ) * (cutWeight w ((W i).disjSum (I i)) + h (W i)) :=
    Finset.sum_congr rfl fun i _ => by rw [hW]
  have e6 := hbulk W U hU
  simp only [mul_add, Finset.sum_add_distrib] at e4 e5
  rw [e5]
  linarith

end B0170
