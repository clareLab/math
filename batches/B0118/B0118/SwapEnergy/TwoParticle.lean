module

public import B0118.SwapEnergy.Basic

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def pairIndicator (x y : V) : V → Fin 2 := fun z => if z = x ∨ z = y then 1 else 0

omit [Fintype V] in
theorem pairIndicator_eq_iff {x y x' y' : V} (hxy : x ≠ y) :
    pairIndicator x y = pairIndicator x' y' ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  constructor
  · intro h
    have hx := congrFun h x
    have hy := congrFun h y
    simp only [pairIndicator, true_or, or_true, ite_true] at hx hy
    split_ifs at hx with h1
    · split_ifs at hy with h2
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hxy
      · exact absurd hy (by decide)
    · exact absurd hx (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · funext z
      simp only [pairIndicator, or_comm]

omit [Fintype V] in
theorem pairIndicator_comp_swap (x y i j : V) :
    pairIndicator x y ∘ Equiv.swap i j =
      pairIndicator (Equiv.swap i j x) (Equiv.swap i j y) := by
  funext z
  simp only [Function.comp, pairIndicator, Equiv.swap_apply_eq_iff]

theorem twoParticleVector_pairIndicator (u : V → V → ℝ) (hu : ∀ x y, u x y = u y x) {a b : V}
    (hab : a ≠ b) : twoParticleVector u (pairIndicator a b) = (u a b : ℂ) := by
  have h : ∀ q : V × V, (if q.1 ≠ q.2 ∧
      pairIndicator a b = (fun z => if z = q.1 ∨ z = q.2 then 1 else 0)
      then ((u q.1 q.2 / 2 : ℝ) : ℂ) else 0) =
      (if q = (a, b) then ((u a b / 2 : ℝ) : ℂ) else 0) +
        (if q = (b, a) then ((u b a / 2 : ℝ) : ℂ) else 0) := by
    rintro ⟨x, y⟩
    have hc : (fun z => if z = x ∨ z = y then (1 : Fin 2) else 0) = pairIndicator x y := rfl
    simp only [Prod.mk.injEq]
    rw [hc]
    by_cases h1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hab, Ne.symm hab]
    by_cases h2 : x = b ∧ y = a
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨Ne.symm hab, (pairIndicator_eq_iff hab).2 (Or.inr ⟨rfl, rfl⟩)⟩)]
      simp [hab, Ne.symm hab]
    have n1 : ¬ (x ≠ y ∧ pairIndicator a b = pairIndicator x y) := by
      rintro ⟨_, h3⟩
      rcases (pairIndicator_eq_iff hab).1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h1 ⟨h4.symm, h5.symm⟩
      · exact h2 ⟨h5.symm, h4.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false n1), ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
  unfold twoParticleVector
  rw [← Fintype.sum_prod_type']
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hu b a]
  push_cast
  ring

theorem sum_star_twoParticleVector_mul (u : V → V → ℝ) (F : (V → Fin 2) → ℂ) :
    ∑ c, star (twoParticleVector u c) * F c =
      ∑ x, ∑ y, if x ≠ y then ((u x y / 2 : ℝ) : ℂ) * F (pairIndicator x y) else 0 := by
  unfold twoParticleVector
  simp_rw [star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, Ne, not_false_eq_true, true_and, ite_true]
    have hc : (fun z => if z = x ∨ z = y then (1 : Fin 2) else 0) = pairIndicator x y := rfl
    rw [hc]
    simp only [apply_ite star, star_zero, ite_mul, zero_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [Finset.sum_ite_eq']
    simp

theorem swapEnergy_twoParticleVector (u : V → V → ℝ) (hu : ∀ x y, u x y = u y x)
    (hd : ∀ x, u x x = 0) (i j : V) :
    swapEnergy 2 (twoParticleVector u) i j =
      (∑ x, ∑ y, (u x y - u (Equiv.swap i j x) (Equiv.swap i j y)) ^ 2) / 4 := by
  have h1 : swapEnergy 2 (twoParticleVector u) i j =
      ∑ x, ∑ y, u x y / 2 * (u x y - u (Equiv.swap i j x) (Equiv.swap i j y)) := by
    unfold swapEnergy
    rw [sum_star_twoParticleVector_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy, hd]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      rw [pairIndicator_comp_swap, twoParticleVector_pairIndicator u hu hxy,
        twoParticleVector_pairIndicator u hu ((Equiv.swap i j).injective.ne hxy)]
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : ∑ x, ∑ y, u (Equiv.swap i j x) (Equiv.swap i j y) ^ 2 = ∑ x, ∑ y, u x y ^ 2 := by
    rw [Equiv.sum_comp (Equiv.swap i j) (fun x => ∑ y, u x (Equiv.swap i j y) ^ 2)]
    exact Finset.sum_congr rfl fun x _ =>
      Equiv.sum_comp (Equiv.swap i j) (fun y => u x y ^ 2)
  rw [h1]
  have eL : ∑ x, ∑ y, u x y / 2 * (u x y - u (Equiv.swap i j x) (Equiv.swap i j y)) =
      1 / 2 * ∑ x, ∑ y, u x y ^ 2 -
        1 / 2 * ∑ x, ∑ y, u x y * u (Equiv.swap i j x) (Equiv.swap i j y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have eR : ∑ x, ∑ y, (u x y - u (Equiv.swap i j x) (Equiv.swap i j y)) ^ 2 =
      ∑ x, ∑ y, u x y ^ 2 -
        2 * ∑ x, ∑ y, u x y * u (Equiv.swap i j x) (Equiv.swap i j y) +
          ∑ x, ∑ y, u (Equiv.swap i j x) (Equiv.swap i j y) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [eL, eR, h2]
  ring

theorem sum_eq_add_add_sum_erase {W M : Type} [Fintype W] [DecidableEq W] [AddCommMonoid M]
    (f : W → M) {i j : W} (hij : i ≠ j) :
    ∑ x, f x = f i + f j + ∑ x ∈ (univ.erase i).erase j, f x := by
  rw [← Finset.add_sum_erase univ f (mem_univ i),
    ← Finset.add_sum_erase (univ.erase i) f (Finset.mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    add_assoc]

theorem swapEnergy_twoParticleVector_eq (u : V → V → ℝ) (hu : ∀ x y, u x y = u y x)
    (hd : ∀ x, u x x = 0) {i j : V} (hij : i ≠ j) :
    swapEnergy 2 (twoParticleVector u) i j = ∑ y, (u i y - u j y) ^ 2 - 2 * u i j ^ 2 := by
  rw [swapEnergy_twoParticleVector u hu hd]
  have memR : ∀ x ∈ (univ.erase i).erase j, x ≠ i ∧ x ≠ j := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact ⟨hx.2, hx.1⟩
  have hσ : ∀ x ∈ (univ.erase i).erase j, Equiv.swap i j x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (memR x hx).1 (memR x hx).2
  have Hi : ∑ y, (u i y - u (Equiv.swap i j i) (Equiv.swap i j y)) ^ 2 =
      ∑ y ∈ (univ.erase i).erase j, (u i y - u j y) ^ 2 := by
    rw [sum_eq_add_add_sum_erase _ hij]
    have : ∑ y ∈ (univ.erase i).erase j, (u i y - u (Equiv.swap i j i) (Equiv.swap i j y)) ^ 2 =
        ∑ y ∈ (univ.erase i).erase j, (u i y - u j y) ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [hσ y hy, Equiv.swap_apply_left]
    rw [this]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hd, hu j i]
    ring
  have Hj : ∑ y, (u j y - u (Equiv.swap i j j) (Equiv.swap i j y)) ^ 2 =
      ∑ y ∈ (univ.erase i).erase j, (u i y - u j y) ^ 2 := by
    rw [sum_eq_add_add_sum_erase _ hij]
    have : ∑ y ∈ (univ.erase i).erase j, (u j y - u (Equiv.swap i j j) (Equiv.swap i j y)) ^ 2 =
        ∑ y ∈ (univ.erase i).erase j, (u i y - u j y) ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [hσ y hy, Equiv.swap_apply_right]; ring
    rw [this]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hd, hu j i]
    ring
  have Hx : ∀ x ∈ (univ.erase i).erase j,
      ∑ y, (u x y - u (Equiv.swap i j x) (Equiv.swap i j y)) ^ 2 = 2 * (u i x - u j x) ^ 2 := by
    intro x hx
    rw [hσ x hx, sum_eq_add_add_sum_erase _ hij]
    have : ∑ y ∈ (univ.erase i).erase j, (u x y - u x (Equiv.swap i j y)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hσ y hy, sub_self]; ring
    rw [this]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hu x i, hu x j]
    ring
  rw [sum_eq_add_add_sum_erase _ hij, Hi, Hj, Finset.sum_congr rfl Hx, ← Finset.mul_sum,
    sum_eq_add_add_sum_erase (fun y => (u i y - u j y) ^ 2) hij]
  simp only [hd, hu j i]
  ring

end

end B0118
