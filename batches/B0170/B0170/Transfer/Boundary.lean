module

public import B0170.Closure.Separation
public import B0170.Statements.Main
public import B0170.Transfer.Bulk

@[expose] public section

namespace B0170

open B0047

section Bulk

variable {V : Type} [Fintype V] [DecidableEq V] {h : Finset V → ℝ}

theorem IsSymTable.univ (hP : IsSymTable h) : h Finset.univ = 0 := by
  rw [← Finset.compl_empty, hP.2, hP.1]

theorem IsSymTable.nonneg (hP : IsSymTable h) (hS : IsStronglySubadditive h) (X : Finset V) :
    0 ≤ h X := by
  have h1 := hS X Xᶜ
  rw [Finset.union_compl, Finset.inter_compl, hP.2 X, hP.univ, hP.1] at h1
  linarith

theorem IsSymTable.subadditive (hP : IsSymTable h) (hS : IsStronglySubadditive h)
    (X Y : Finset V) : h (X ∪ Y) ≤ h X + h Y := by
  have h1 := hS X Y
  have h2 := hP.nonneg hS (X ∩ Y)
  linarith

theorem IsSymTable.weak_monotone (hP : IsSymTable h) (hS : IsStronglySubadditive h)
    {A B G : Finset V} (hAB : Disjoint A B) (hAG : Disjoint A G) (hBG : Disjoint B G) :
    h A + h B ≤ h (A ∪ G) + h (B ∪ G) := by
  have dAB : ∀ v, v ∈ A → v ∉ B := fun _ hv => Finset.disjoint_left.mp hAB hv
  have dAG : ∀ v, v ∈ A → v ∉ G := fun _ hv => Finset.disjoint_left.mp hAG hv
  have dBG : ∀ v, v ∈ B → v ∉ G := fun _ hv => Finset.disjoint_left.mp hBG hv
  have e1 : (A ∪ G)ᶜ = B ∪ (A ∪ B ∪ G)ᶜ := by
    ext v
    have := dAB v
    have := dBG v
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  have e2 : Aᶜ = B ∪ (A ∪ B ∪ G)ᶜ ∪ (B ∪ G) := by
    ext v
    have := dAB v
    have := dAG v
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  have e3 : (B ∪ (A ∪ B ∪ G)ᶜ) ∩ (B ∪ G) = B := by
    ext v
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
    tauto
  have h1 := hS (B ∪ (A ∪ B ∪ G)ᶜ) (B ∪ G)
  rw [e3, ← e2, hP.2] at h1
  have h2 := hP.2 (A ∪ G)
  rw [e1] at h2
  linarith

end Bulk

section Boundary

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem cutWeight_compl {U : Type} [Fintype U] [DecidableEq U] {w : U → U → ℝ}
    (hs : ∀ u v, w u v = w v u) (X : Finset U) : cutWeight w Xᶜ = cutWeight w X := by
  unfold cutWeight
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs v u

theorem disjSum_compl (W : Finset V) (S : Finset L) : (W.disjSum S)ᶜ = Wᶜ.disjSum Sᶜ := by
  ext u
  rcases u with v | p <;> simp

theorem minGeneralizedEntropy_compl {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u)
    {h : Finset V → ℝ} (hP : IsSymTable h) (S : Finset L) :
    minGeneralizedEntropy w h Sᶜ = minGeneralizedEntropy w h S := by
  have key : ∀ (S : Finset L) (W : Finset V),
      cutWeight w (Wᶜ.disjSum Sᶜ) + h Wᶜ = cutWeight w (W.disjSum S) + h W := by
    intro S W
    rw [← disjSum_compl, cutWeight_compl hs, hP.2]
  apply le_antisymm
  · obtain ⟨W, hW⟩ := exists_minGeneralizedEntropy_eq w h S
    rw [← hW, ← key S W]
    exact minGeneralizedEntropy_le w h Sᶜ Wᶜ
  · obtain ⟨W, hW⟩ := exists_minGeneralizedEntropy_eq w h Sᶜ
    calc minGeneralizedEntropy w h S ≤ cutWeight w (Wᶜ.disjSum S) + h Wᶜ :=
          minGeneralizedEntropy_le w h S Wᶜ
      _ = cutWeight w (W.disjSum Sᶜ) + h W := by rw [← key Sᶜ W, compl_compl]
      _ = _ := hW

theorem minGeneralizedEntropy_nonneg {w : V ⊕ L → V ⊕ L → ℝ} (hn : ∀ u v, 0 ≤ w u v)
    {h : Finset V → ℝ} (hh : ∀ W, 0 ≤ h W) (S : Finset L) : 0 ≤ minGeneralizedEntropy w h S :=
  Finset.le_inf' _ _ fun W _ => add_nonneg (cutWeight_nonneg hn _) (hh W)

theorem minGeneralizedEntropy_empty {w : V ⊕ L → V ⊕ L → ℝ} (hn : ∀ u v, 0 ≤ w u v)
    {h : Finset V → ℝ} (hP : IsSymTable h) (hS : IsStronglySubadditive h) :
    minGeneralizedEntropy w h ∅ = 0 := by
  refine le_antisymm ((minGeneralizedEntropy_le w h ∅ ∅).trans (le_of_eq ?_))
    (minGeneralizedEntropy_nonneg hn (hP.nonneg hS) ∅)
  rw [hP.1]
  simp [cutWeight]

theorem isSymTable_minGeneralizedEntropy {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ} (hP : IsSymTable h)
    (hS : IsStronglySubadditive h) : IsSymTable (minGeneralizedEntropy w h) :=
  ⟨minGeneralizedEntropy_empty hn hP hS, minGeneralizedEntropy_compl hs hP⟩

theorem minGeneralizedEntropy_subadditive {w : V ⊕ L → V ⊕ L → ℝ} (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ} (hP : IsSymTable h)
    (hS : IsStronglySubadditive h) (S₁ S₂ : Finset L) :
    minGeneralizedEntropy w h (S₁ ∪ S₂) ≤
      minGeneralizedEntropy w h S₁ + minGeneralizedEntropy w h S₂ := by
  have hc : ∀ x x' : Fin 2 → Bool,
      ∑ j : Fin 1, 1 * (if (x 0 || x 1) = (x' 0 || x' 1) then 0 else 1) ≤
        ∑ i : Fin 2, 1 * (if x i = x' i then 0 else 1) := by
    decide +kernel
  have hbd : ∀ p, (fun (x : Fin 2 → Bool) (_ : Fin 1) => x 0 || x 1)
      (fun i => decide (p ∈ ![S₁, S₂] i)) = fun j => decide (p ∈ ![S₁ ∪ S₂] j) := by
    intro p
    funext j
    fin_cases j
    by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;> simp [h1, h2]
  have key := le_of_contraction_bulk ![S₁, S₂] ![S₁ ∪ S₂] (fun _ => 1) (fun _ => 1)
    (fun x _ => x 0 || x 1) hbd hc hs hn h (fun W U hU => by
      have e : U 0 = W 0 ∪ W 1 := by
        ext v
        rw [hU]
        simp
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Nat.cast_one, one_mul, e]
      exact hP.subadditive hS _ _)
  simpa [Fin.sum_univ_two] using key

end Boundary

end B0170
