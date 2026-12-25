module

public import B0120.Heisenberg.FiberBounds
public import B0120.Heisenberg.Eigenvalues
public import Mathlib.FieldTheory.Finite.Basic
public import B0120.CharacterSharpness

@[expose] public section

namespace B0120

open Module Matrix

theorem exists_sign_character {F K : Type*} [Field F] [Fintype F] [Field K]
    (hF : ringChar F = 2) : ∃ ψ : AddChar F K, ψ 1 = -1 ∧ ∀ x, ψ x = 1 ∨ ψ x = -1 := by
  have : CharP F 2 := ringChar.of_eq hF
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) F, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1 fun φ => by
      by_contra hφ
      exact h ⟨φ, hφ⟩)
  let g : ZMod 2 → K := fun a => if a = 0 then 1 else -1
  have hg : ∀ a b, g (a + b) = g a * g b := by
    intro a b
    have e1 : (1 + 1 : ZMod 2) = 0 := rfl
    have e2 : (1 : ZMod 2) ≠ 0 := by decide
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp [g, e1, e2]
  let ψ : AddChar F K :=
    { toFun := fun x => g (f x)
      map_zero_eq_one' := (by simp [g])
      map_add_eq_mul' := fun x y => (by rw [map_add]; exact hg _ _) }
  refine ⟨ψ, ?_, ?_⟩
  · show g (f 1) = -1
    simp [g, hf]
  · intro x
    show g (f x) = 1 ∨ g (f x) = -1
    simp only [g]
    split_ifs <;> simp

theorem sum_pairs_le {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → ℕ) (g : α → ℕ)
    (hdiag : ∀ s, f s s = 0) (h : ∀ s s', f s s' ≤ g s + g s') :
    ∑ s, ∑ s', f s s' + 2 * ∑ s, g s ≤ 2 * Fintype.card α * ∑ s, g s := by
  have key : ∀ s, ∑ s', f s s' + (g s + g s) ≤ ∑ s', (g s + g s') := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ (fun s' => g s + g s') (Finset.mem_univ s), hdiag]
    have : ∑ s' ∈ Finset.univ.erase s, f s s' ≤ ∑ s' ∈ Finset.univ.erase s, (g s + g s') :=
      Finset.sum_le_sum fun s' _ => h s s'
    omega
  have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at h1
  linarith

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

theorem rank_sub_le_add (X Y : Matrix (Fin b) (Fin b) K) : (X - Y).rank ≤ X.rank + Y.rank := by
  have := finrank_range_sub_le X.mulVecLin Y.mulVecLin
  have e : (X - Y).mulVecLin = X.mulVecLin - Y.mulVecLin :=
    LinearMap.ext fun v => by simp
  rw [← e] at this
  exact this

omit [Fintype F] [DecidableEq F] in
theorem centralCharacter_const (ψ : AddChar F K) (c l : F) :
    centralCharacter ψ (fun _ : Fin b => c) l = ψ (l * c) • (1 : Matrix (Fin b) (Fin b) K) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [centralCharacter]
  · simp [centralCharacter, hij]

theorem sum_rank_sub_add_le (ψ : AddChar F K) (A B : F → Matrix (Fin b) (Fin b) K) :
    Fintype.card F * ∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank +
        2 * ∑ ρ, ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank ≤
      2 * Fintype.card F * ∑ ρ, ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank := by
  have h := sum_pairs_le
    (fun s s' => Fintype.card F * (characterSum ψ A s - characterSum ψ A s').rank)
    (fun s => ∑ σ, (1 + characterSum ψ A s + characterSum ψ B σ).rank)
    (fun s => by simp)
    (fun s s' => by
      rw [← Finset.sum_add_distrib]
      calc Fintype.card F * (characterSum ψ A s - characterSum ψ A s').rank =
            ∑ _σ : F, (characterSum ψ A s - characterSum ψ A s').rank := by simp
        _ ≤ _ := Finset.sum_le_sum fun σ _ => by
          have e : characterSum ψ A s - characterSum ψ A s' =
              (1 + characterSum ψ A s + characterSum ψ B σ) -
                (1 + characterSum ψ A s' + characterSum ψ B σ) := by abel
          rw [e]
          exact rank_sub_le_add _ _)
  simpa [Finset.mul_sum] using h

omit [DecidableEq F] in
theorem sum_shift_eq (r : F → F → ℕ) (μ : F) (_hμ : μ ≠ 0) :
    ∑ v, ∑ u, r u (v + μ * u) = ∑ s, ∑ t, r s t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Equiv.sum_comp (Equiv.addRight (μ * u)) (r u)

theorem sum_rank_sub_le_fiber (ψ : AddChar F K) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (l : F) (hl : l ≠ 0) :
    ∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank ≤
      2 * (Fintype.card F - 1) * finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := by
  have hv : ∀ v, ∑ u, (characterSum ψ A u - characterSum ψ A (v + 1 * u)).rank ≤
      2 * finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := fun v => by
    have := sum_rank_le_fiber ψ c A B l l v hl hl
    simp only [sub_self, zero_add, div_self hl] at this
    omega
  rw [← sum_shift_eq (fun s t => (characterSum ψ A s - characterSum ψ A t).rank) 1 one_ne_zero,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  simp only [one_mul, zero_add, sub_self, Matrix.rank_zero, Finset.sum_const_zero]
  calc ∑ v ∈ Finset.univ.erase 0, ∑ u, (characterSum ψ A u - characterSum ψ A (v + u)).rank
      ≤ ∑ _v ∈ Finset.univ.erase (0 : F),
          2 * finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) :=
        Finset.sum_le_sum fun v _ => by simpa using hv v
    _ = 2 * (Fintype.card F - 1) * finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          smul_eq_mul]
        ring

omit [DecidableEq F] in
theorem sum_rank_two_add_sub_le_fiber (ψ : AddChar F K) (c : F) (A B : F → Matrix (Fin b) (Fin b) K)
    (l l' : F) (hl : l ≠ 0) (hl' : l' ≠ 0) (h1 : ψ (l * c) = 1) (h2 : ψ (l' * c) = -1) :
    ∑ s, ∑ t, ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank ≤
      Fintype.card F * (finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) +
        finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l'))) := by
  rw [← sum_shift_eq (fun s t => ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank)
    (l' / l) (div_ne_zero hl' hl)]
  calc _ ≤ ∑ _v : F, (finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) +
        finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l'))) :=
        Finset.sum_le_sum fun v _ => by
          have := sum_rank_le_fiber ψ (fun _ => c) A B l l' v hl hl'
          simp only [centralCharacter_const, h1, h2] at this
          have e : ∀ u, (1 : K) • (1 : Matrix (Fin b) (Fin b) K) - (-1 : K) • 1 +
              characterSum ψ A u - characterSum ψ A (v + l' / l * u) =
              (2 : K) • 1 + characterSum ψ A u - characterSum ψ A (v + l' / l * u) := fun u => by
            congr 2
            rw [neg_smul, sub_neg_eq_add, ← add_smul]
            norm_num
          simpa only [e] using this
    _ = _ := by simp

theorem sum_rank_neg_add_le_fiber (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    (c : F) (A B : F → Matrix (Fin b) (Fin b) K) (l : F) (hl : l ≠ 0) (h : ψ (l * c) = -1) :
    ∑ s, ∑ σ, ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ).rank ≤
      Fintype.card F * finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) +
        ∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank := by
  have hs : ∀ s, ∑ σ, ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ).rank ≤
      finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) +
        ∑ u, (characterSum ψ A u - characterSum ψ A s).rank := fun s => by
    have := sum_rank_le_fiber_add ψ hψ hq (fun _ => c) A B l s hl
    simpa only [centralCharacter_const, h] using this
  calc _ ≤ ∑ s, (finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) +
        ∑ u, (characterSum ψ A u - characterSum ψ A s).rank) :=
        Finset.sum_le_sum fun s _ => hs s
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_comm (f := fun s u => (characterSum ψ A u - characterSum ψ A s).rank)]

theorem rank_two_smul_one (h2 : (2 : K) ≠ 0) :
    ((2 : K) • (1 : Matrix (Fin b) (Fin b) K)).rank = b := by
  have e : ((2 : K) • (1 : Matrix (Fin b) (Fin b) K)).mulVecLin =
      (2 : K) • (LinearMap.id : (Fin b → K) →ₗ[K] Fin b → K) := by
    refine LinearMap.ext fun v => ?_
    simp
  show finrank K ↥(LinearMap.range _) = b
  rw [e, finrank_range_smul_id_of_ne K b h2]

omit [DecidableEq F] in
theorem card_sq_mul_le_sum_rank (A B : F → Matrix (Fin b) (Fin b) K) (h2 : (2 : K) ≠ 0)
    (ψ : AddChar F K) :
    Fintype.card F * Fintype.card F * b ≤
      ∑ s, ∑ σ, (1 + characterSum ψ A s + characterSum ψ B σ).rank +
        ∑ s, ∑ σ, ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ).rank := by
  have h : ∀ s σ, b ≤ (1 + characterSum ψ A s + characterSum ψ B σ).rank +
      ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ).rank := fun s σ => by
    have e : (1 + characterSum ψ A s + characterSum ψ B σ) -
        ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ) =
        (2 : K) • (1 : Matrix (Fin b) (Fin b) K) := by
      rw [neg_smul, one_smul, two_smul]
      abel
    have := rank_sub_le_add (1 + characterSum ψ A s + characterSum ψ B σ)
      ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ)
    rwa [e, rank_two_smul_one h2] at this
  calc Fintype.card F * Fintype.card F * b = ∑ _s : F, ∑ _σ : F, b := by
        simp [mul_assoc]
    _ ≤ _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun σ _ => h s σ

omit [DecidableEq F] in
theorem card_sq_mul_le_sum_rank_sub (ψ : AddChar F K) (A : F → Matrix (Fin b) (Fin b) K)
    (h2 : (2 : K) ≠ 0) :
    2 * Fintype.card F * Fintype.card F * b ≤
      ∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank +
        2 * ∑ s, ∑ t, ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank := by
  have h : ∀ s t, 2 * b ≤ (characterSum ψ A s - characterSum ψ A t).rank +
      ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank +
        ((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s).rank := fun s t => by
    have := two_mul_le_rank_add (characterSum ψ A s - characterSum ψ A t) h2
    have e1 : characterSum ψ A s - characterSum ψ A t + (2 : K) • 1 =
        (2 : K) • 1 + characterSum ψ A s - characterSum ψ A t := by abel
    have e2 : characterSum ψ A s - characterSum ψ A t - (2 : K) • 1 =
        -((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s) := by abel
    have e3 : (-((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s)).mulVecLin =
        -((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s).mulVecLin :=
      LinearMap.ext fun v => by simp
    have e4 : (-((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s)).rank =
        ((2 : K) • 1 + characterSum ψ A t - characterSum ψ A s).rank := by
      show finrank K ↥(LinearMap.range _) = finrank K ↥(LinearMap.range _)
      rw [e3, finrank_range_neg]
    rwa [e1, e2, e4] at this
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h s t
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Finset.sum_comm (f := fun s t => ((2 : K) • 1 + characterSum ψ A t -
    characterSum ψ A s).rank)] at hsum
  linarith

end B0120
