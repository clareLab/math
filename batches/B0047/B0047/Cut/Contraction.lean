module

public import B0047.Cut.Basic
public import B0047.Bits

@[expose] public section

namespace B0047

theorem sum_mul_sum_sum {ι V : Type} [Fintype ι] [Fintype V] (c : ι → ℝ) (w : V → V → ℝ)
    (s : ι → V → V → ℝ) :
    ∑ j, c j * ∑ u, ∑ v, w u v * s j u v = ∑ u, ∑ v, w u v * ∑ j, c j * s j u v := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {L : Type} [Fintype L] [DecidableEq L]

theorem le_of_contraction {l r : ℕ} (I : Fin l → Finset L) (J : Fin r → Finset L)
    (a : Fin l → ℕ) (b : Fin r → ℕ) (f : (Fin l → Bool) → Fin r → Bool)
    (hbd : ∀ p, f (fun i => decide (p ∈ I i)) = fun j => decide (p ∈ J j))
    (hc : ∀ x x', ∑ j, b j * (if f x j = f x' j then 0 else 1) ≤
      ∑ i, a i * (if x i = x' i then 0 else 1))
    {t : Finset L → ℝ} (ht : IsMinCutTable t) :
    ∑ j, (b j : ℝ) * t (J j) ≤ ∑ i, (a i : ℝ) * t (I i) := by
  obtain ⟨X, _, _, w, hs, hn, rfl⟩ := ht.exists_minCut
  choose W hWadm hWcut using fun i => (isLeast_minCut w (I i)).1
  obtain ⟨x, hx⟩ : ∃ x : L ⊕ X → Fin l → Bool, ∀ v i, x v i = decide (v ∈ W i) :=
    ⟨fun v i => decide (v ∈ W i), fun _ _ => rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : Fin r → Finset (L ⊕ X), ∀ j v, v ∈ W' j ↔ f (x v) j = true :=
    ⟨fun j => Finset.univ.filter fun v => f (x v) j = true, fun j v => by simp⟩
  have hadm : ∀ j p, Sum.inl p ∈ W' j ↔ p ∈ J j := by
    intro j p
    have hxp : x (Sum.inl p) = fun i => decide (p ∈ I i) := by
      funext i
      rw [hx]
      exact decide_eq_decide.mpr (hWadm i p)
    rw [hW', hxp, hbd p]
    simp
  have hsep' : ∀ j u v, sep (W' j) u v = if f (x u) j = f (x v) j then 0 else 1 := by
    intro j u v
    simp only [sep, hW']
    cases f (x u) j <;> cases f (x v) j <;> simp
  have hsep : ∀ i u v, sep (W i) u v = if x u i = x v i then 0 else 1 := by
    intro i u v
    simp only [sep, hx]
    by_cases hu : u ∈ W i <;> by_cases hv : v ∈ W i <;> simp [hu, hv]
  have hcR : ∀ y y' : Fin l → Bool, ∑ j, (b j : ℝ) * (if f y j = f y' j then 0 else 1) ≤
      ∑ i, (a i : ℝ) * (if y i = y' i then 0 else 1) := by
    intro y y'
    exact_mod_cast hc y y'
  have e1 : 2 * ∑ j, (b j : ℝ) * cutWeight w (W' j) =
      ∑ u, ∑ v, w u v * ∑ j, (b j : ℝ) * (if f (x u) j = f (x v) j then 0 else 1) := by
    rw [← sum_mul_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, two_mul_cutWeight hs]
    simp only [hsep']
  have e2 : 2 * ∑ i, (a i : ℝ) * cutWeight w (W i) =
      ∑ u, ∑ v, w u v * ∑ i, (a i : ℝ) * (if x u i = x v i then 0 else 1) := by
    rw [← sum_mul_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, two_mul_cutWeight hs]
    simp only [hsep]
  have e3 : ∑ u, ∑ v, w u v * ∑ j, (b j : ℝ) * (if f (x u) j = f (x v) j then 0 else 1) ≤
      ∑ u, ∑ v, w u v * ∑ i, (a i : ℝ) * (if x u i = x v i then 0 else 1) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hcR (x u) (x v)) (hn u v)
  have e4 : ∑ j, (b j : ℝ) * minCut w (J j) ≤ ∑ j, (b j : ℝ) * cutWeight w (W' j) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((isLeast_minCut w (J j)).2 ⟨W' j, hadm j, rfl⟩)
        (Nat.cast_nonneg _)
  have e5 : ∑ i, (a i : ℝ) * cutWeight w (W i) = ∑ i, (a i : ℝ) * minCut w (I i) :=
    Finset.sum_congr rfl fun i _ => by rw [hWcut]
  rw [← e5]
  linarith

theorem le_of_contraction_bits {l r : ℕ} (I : Fin l → Finset L) (J : Fin r → Finset L)
    (aN bN : ℕ → ℕ) (code : ℕ → ℕ)
    (hbd : ∀ p : L, ∀ j : Fin r,
      (code (enc fun i => decide (p ∈ I i))).testBit j = decide (p ∈ J j))
    (hcontr : allBelow (fun m => allBelow (fun m' =>
      decide (wsum bN (code m ^^^ code m') r ≤ wsum aN (m ^^^ m') l)) (2 ^ l)) (2 ^ l) = true)
    {t : Finset L → ℝ} (ht : IsMinCutTable t) :
    ∑ j : Fin r, (bN j : ℝ) * t (J j) ≤ ∑ i : Fin l, (aN i : ℝ) * t (I i) := by
  refine le_of_contraction I J (fun i => aN i) (fun j => bN j)
    (fun x j => (code (enc x)).testBit j) (fun p => funext fun j => hbd p j) ?_ ht
  intro x x'
  have e1 : ∑ j : Fin r, bN j *
      (if (code (enc x)).testBit j = (code (enc x')).testBit j then 0 else 1) =
      wsum bN (code (enc x) ^^^ code (enc x')) r :=
    sum_fin_testBit bN _ _ r
  have e2 : ∑ i : Fin l, aN i * (if x i = x' i then 0 else 1) = wsum aN (enc x ^^^ enc x') l := by
    rw [← sum_fin_testBit]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [testBit_enc, testBit_enc]
  show ∑ j : Fin r, bN j *
      (if (code (enc x)).testBit j = (code (enc x')).testBit j then 0 else 1) ≤
    ∑ i : Fin l, aN i * (if x i = x' i then 0 else 1)
  rw [e1, e2]
  exact of_decide_eq_true (of_allBelow (of_allBelow hcontr (enc x) (enc_lt x)) (enc x') (enc_lt x'))

end B0047
