module

public import B0139.Statements.Main
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace B0139

open Finset

theorem card_filter_apply_mem {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (i : Fin k)
    (B : Finset X) :
    (univ.filter fun x : Fin k → X => x i ∈ B).card * Fintype.card X =
      B.card * Fintype.card X ^ k := by
  classical
  have h : (univ.filter fun x : Fin k → X => x i ∈ B) =
      Fintype.piFinset (Function.update (fun _ => (univ : Finset X)) i B) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst hj
        simpa using hx
      · simp [Function.update_of_ne hj]
    · intro hx
      simpa using hx i
  rw [h, Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl i, Function.update_self,
    Finset.prod_congr rfl (g := fun _ => Fintype.card X) fun j hj => by
      rw [Function.update_of_ne (by simpa using hj), card_univ],
    prod_const, card_compl, card_singleton, Fintype.card_fin, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel i.pos]

theorem isSofic_of_models {G : Type*} [Group G]
    (h : ∀ F : Finset G, ∃ β : ℝ, 0 < β ∧ ∀ α : ℝ, 0 < α →
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (φ : G → Equiv.Perm X),
        0 < Fintype.card X ∧ φ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F,
          ((univ.filter fun x => φ (g * h) x ≠ φ g (φ h x)).card : ℝ) ≤ α * Fintype.card X) ∧
        ∀ g ∈ F, g ≠ 1 → β * Fintype.card X ≤ (univ.filter fun x => φ g x ≠ x).card) :
    B0062.Statements.IsSofic G := by
  classical
  intro F ε hε
  obtain ⟨β, hβ, hmod⟩ := h F
  have hβ1 : 0 < min β 1 := lt_min hβ one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show 1 - min β 1 < 1 by linarith)
  obtain ⟨X, _, _, φ, hX, h1, hdef, hsep⟩ := hmod (ε / (k + 1)) (by positivity)
  have : Nonempty X := Fintype.card_pos_iff.mp hX
  set e := Fintype.equivFin (Fin k → X) with he
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  have hcard : ((Fintype.card (Fin k → X) : ℕ) : ℝ) = (Fintype.card X : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  refine ⟨Fintype.card (Fin k → X), fun g => e.permCongr (Equiv.piCongrRight fun _ => φ g),
    Fintype.card_pos, ?_, ?_, ?_⟩
  · have hpi : (Equiv.piCongrRight fun _ : Fin k => φ 1) = 1 := by
      ext x i
      simp [h1]
    show e.permCongr (Equiv.piCongrRight fun _ => φ 1) = 1
    rw [hpi]
    ext y
    simp [Equiv.permCongr_apply]
  · intro g hg g' hg'
    set B := univ.filter fun x : X => φ (g * g') x ≠ φ g (φ g' x) with hB
    have hBle : (B.card : ℝ) ≤ ε / (k + 1) * Fintype.card X := hdef g hg g' hg'
    have heq : (univ.filter fun y : Fin (Fintype.card (Fin k → X)) =>
        e.permCongr (Equiv.piCongrRight fun _ => φ (g * g')) y ≠
          e.permCongr (Equiv.piCongrRight fun _ => φ g)
            (e.permCongr (Equiv.piCongrRight fun _ => φ g') y)).card =
        (univ.filter fun x : Fin k → X => ∃ i, x i ∈ B).card := by
      refine card_equiv e.symm fun y => ?_
      simp [Equiv.permCongr_apply, funext_iff, hB]
    rw [heq, hcard]
    have hsub : (univ.filter fun x : Fin k → X => ∃ i, x i ∈ B) ⊆
        univ.biUnion fun i => univ.filter fun x : Fin k → X => x i ∈ B := by
      intro x hx
      obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ x, hi⟩⟩
    have h2 := (card_le_card hsub).trans card_biUnion_le
    have h3 : (∑ i : Fin k, (univ.filter fun x : Fin k → X => x i ∈ B).card) *
        Fintype.card X = k * (B.card * Fintype.card X ^ k) := by
      rw [sum_mul, sum_congr rfl fun i _ => card_filter_apply_mem i B, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h4 : ((univ.filter fun x : Fin k → X => ∃ i, x i ∈ B).card : ℝ) * Fintype.card X ≤
        k * (B.card * (Fintype.card X : ℝ) ^ k) := by
      have := Nat.mul_le_mul_right (Fintype.card X) h2
      rw [h3] at this
      exact_mod_cast this
    have hk1 : (k : ℝ) * (ε / (k + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hpow : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ k := by positivity
    have h5 : ((univ.filter fun x : Fin k → X => ∃ i, x i ∈ B).card : ℝ) * Fintype.card X ≤
        ε * (Fintype.card X : ℝ) ^ k * Fintype.card X := by
      calc _ ≤ k * (B.card * (Fintype.card X : ℝ) ^ k) := h4
        _ ≤ k * (ε / (k + 1) * Fintype.card X * (Fintype.card X : ℝ) ^ k) := by gcongr
        _ = (k * (ε / (k + 1))) * ((Fintype.card X : ℝ) ^ k * Fintype.card X) := by ring
        _ ≤ ε * ((Fintype.card X : ℝ) ^ k * Fintype.card X) := by gcongr
        _ = ε * (Fintype.card X : ℝ) ^ k * Fintype.card X := by ring
    exact le_of_mul_le_mul_right h5 hXpos
  · intro g hg hg1
    have hmov := hsep g hg hg1
    set Fx := univ.filter fun x : X => φ g x = x with hFx
    have hsplit : Fx.card + (univ.filter fun x : X => φ g x ≠ x).card = Fintype.card X := by
      rw [← card_univ]
      exact card_filter_add_card_filter_not _
    have heq : (univ.filter fun y : Fin (Fintype.card (Fin k → X)) =>
        e.permCongr (Equiv.piCongrRight fun _ => φ g) y = y).card =
        (Fintype.piFinset fun _ : Fin k => Fx).card := by
      refine card_equiv e.symm fun y => ?_
      rw [mem_filter, Fintype.mem_piFinset, Equiv.permCongr_apply]
      simp only [mem_univ, true_and, hFx, mem_filter]
      constructor
      · intro hy i
        have h2 := congrArg e.symm hy
        rw [Equiv.symm_apply_apply] at h2
        exact congrFun h2 i
      · intro hy
        have h2 : (Equiv.piCongrRight fun _ : Fin k => φ g) (e.symm y) = e.symm y :=
          funext hy
        rw [h2, Equiv.apply_symm_apply]
    rw [heq, Fintype.card_piFinset_const, hcard]
    have hFx_le : (Fx.card : ℝ) ≤ (1 - min β 1) * Fintype.card X := by
      have hs : (Fx.card : ℝ) + (univ.filter fun x : X => φ g x ≠ x).card = Fintype.card X := by
        exact_mod_cast hsplit
      have hm : min β 1 * Fintype.card X ≤ β * Fintype.card X :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hXpos.le
      linarith
    push_cast
    calc (Fx.card : ℝ) ^ k ≤ ((1 - min β 1) * Fintype.card X) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hFx_le k
      _ = (1 - min β 1) ^ k * (Fintype.card X : ℝ) ^ k := mul_pow _ _ _
      _ ≤ ε * (Fintype.card X : ℝ) ^ k := by
          exact mul_le_mul_of_nonneg_right hk.le (by positivity)

end B0139
