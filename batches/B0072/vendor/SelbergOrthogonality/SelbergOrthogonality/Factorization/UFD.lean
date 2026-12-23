module

public import SelbergOrthogonality.Factorization.NoPrime
public import SelbergOrthogonality.Factorization.Dirichlet
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

theorem Archimedean.join_degree (A B : Archimedean) :
    (A.join B).degree = A.degree + B.degree := by
  unfold Archimedean.degree
  change 2 * ∑ i : Fin (A.r + B.r), Fin.append A.weight B.weight i = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

def StripZeros (g : ℂ → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2

section Aux

variable {Q : ℝ} (X : AuxProduct (5 / 2) 0 (fun _ : Fin 1 => (1 : ℝ)) Q)

theorem ufd_hD : (0 : ℝ) < 5 / 2 := by norm_num

theorem ufd_polar : Polar (twistI 0 X.coeff) (X.arch le_rfl ufd_hD 0) (-1) (X.hT 0) := by
  have := X.polar rfl (fun _ => one_pos) le_rfl ufd_hD 0
  convert this using 1
  simp [AuxProduct.pole]

theorem ufd_hz : X.hT 0 (-1) ≠ 0 := by
  unfold AuxProduct.hT
  apply X.h_ne
  · simp
    norm_num
  · intro k hk
    have := congrArg Complex.re hk
    simp at this
    have h' : ((2 * k : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h'
    omega

theorem ufd_E1 : twistI 0 X.coeff 1 = 1 := by simp [AuxProduct.coeff, cmult_one]

theorem ufd_Er : Ramanujan (twistI 0 X.coeff) := twistI_ramanujan X.coeff_ramanujan 0

theorem ufd_Ee : GlobalEuler (twistI 0 X.coeff) :=
  globalEuler_of_local (twistI_mult X.coeff_mult 0) (ufd_Er X) (twistI_euler X.coeff_euler 0)

theorem ufd_Enot : ¬ SelbergClass (twistI 0 X.coeff) :=
  (ufd_polar X).not_selbergClass (ufd_hz X) (by norm_num)

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem ufd_U (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ (A : Archimedean) (g : ℂ → ℂ), Continuation (dirichletCoeff χ * twistI 0 X.coeff) A 0 g ∧
      A.degree = 6 ∧ StripZeros g := by
  set B := X.arch le_rfl ufd_hD 0
  set Aχ := charArch χ hp
  have hl : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  set j0 : Fin Aχ.r := ⟨0, one_pos⟩
  set A' := Aχ.surgery B j0 1 one_pos (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℂ) + 1)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (Aχ.root * B.root * ((((1 / 2 : ℝ) : ℂ)⁻¹)⁻¹ / conj (((1 / 2 : ℝ) : ℂ)⁻¹)⁻¹))
    (by rw [norm_mul, norm_mul, Aχ.hr, B.hr, norm_div_conj (inv_ne_zero (inv_ne_zero hl))]; ring)
  have hc : Continuation (dirichletCoeff χ * twistI 0 X.coeff) A' 0
      (fun s => dslope (twistFinitePart Aχ charC (charF χ)) (-1) s * X.hT 0 s) := by
    refine (char_continuation χ hp hodd h2).absorb (ufd_polar X) (char_pole χ hp hodd h2)
      (by norm_num) (inv_ne_zero (inv_ne_zero hl)) (fun s h1 _ => ?_) rfl
    apply Aχ.surgery_factor B j0 _ _ _ _ _ _ _ _ (inv_ne_zero hl)
    have hz : ((1 / 2 : ℝ) : ℂ) * (-1) + (1 / 2 : ℂ) = 0 := by push_cast; ring
    have hs : ((1 / 2 : ℝ) : ℂ) * s + (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have key := gamma_shift_one (l := (1 / 2 : ℝ)) (by norm_num) hz hs
    exact key
  refine ⟨A', _, hc, ?_, dslope_mul_zeros (by norm_num) (char_pole χ hp hodd h2)
    (fun s h1 h2 h0 => hGRH s h1 h2 (char_zero χ hp h1 h0))
    (fun s h1 _ h0 => X.hT_strip_zero le_rfl ufd_hD 0 h1 h0)⟩
  rw [Archimedean.surgery_degree, charArch_degree, X.arch_degree]
  change (1 : ℝ) - 2 * (1 / 2) + 2 * ∑ _i : Unit, (1 / 2 : ℝ) + 2 * (5 / 2) = 6
  simp
  norm_num

theorem ufd_U_selbergClass (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1)
    {A : Archimedean} {g : ℂ → ℂ} (hc : Continuation (dirichletCoeff χ * twistI 0 X.coeff) A 0 g) :
    SelbergClass (dirichletCoeff χ * twistI 0 X.coeff) :=
  have hS := char_selbergClass χ hp hodd h2
  selbergClass_mul_of hS.1 (ufd_E1 X) hS.2.1 (ufd_Er X) hS.2.2.1 (ufd_Ee X) hc

theorem ufd_not_dvd (hp : χ.IsPrimitive) (hodd : χ.Odd) (h2 : χ ^ 2 = 1) :
    ¬ ∃ H : Coeff, SelbergClass H ∧ dirichletCoeff χ * twistI 0 X.coeff = dirichletCoeff χ * H := by
  rintro ⟨H, hH, he⟩
  apply ufd_Enot X
  rw [mul_left_cancel_of_one (char_selbergClass χ hp hodd h2).1 he]
  exact hH

end Aux

theorem not_mem_factors {U L : Coeff} (hU : ¬ ∃ H : Coeff, SelbergClass H ∧ U = L * H)
    {m : ℕ} {f : Fin m → Coeff} (hf : ∀ i, Primitive (f i)) (hprod : ∏ i, f i = U) :
    L ∉ List.ofFn f := by
  intro hL
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hL
  apply hU
  refine ⟨∏ j : {j // j ≠ i}, f j, SelbergClass.prod _ fun j =>
    ((primitive_iff_selbergClass _).mp (hf j)).1, ?_⟩
  rw [← hprod, Fintype.prod_eq_mul_prod_subtype_ne _ i, hi]

theorem ufd_core {M N : ℕ} [NeZero M] [NeZero N] (χ : DirichletCharacter ℂ M)
    (ψ : DirichletCharacter ℂ N) (hpχ : χ.IsPrimitive) (hoχ : χ.Odd) (h2χ : χ ^ 2 = 1)
    (hpψ : ψ.IsPrimitive) (hoψ : ψ.Odd) (h2ψ : ψ ^ 2 = 1) (hne : dirichletCoeff χ ≠ dirichletCoeff ψ)
    (hGχ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (hGψ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2) :
    ∃ U V : Coeff, SelbergClass U ∧ SelbergClass V ∧
      (∃ (A : Archimedean) (g : ℂ → ℂ), Continuation U A 0 g ∧ A.degree = 6 ∧ StripZeros g) ∧
      (∃ (A : Archimedean) (g : ℂ → ℂ), Continuation V A 0 g ∧ A.degree = 6 ∧ StripZeros g) ∧
      U * dirichletCoeff ψ = V * dirichletCoeff χ ∧
      (¬ ∃ H : Coeff, SelbergClass H ∧ U = dirichletCoeff χ * H) ∧
      (¬ ∃ H : Coeff, SelbergClass H ∧ V = dirichletCoeff ψ * H) ∧
      (∃ (A : Archimedean) (g : ℂ → ℂ), Continuation (U * dirichletCoeff ψ) A 0 g ∧ A.degree = 7 ∧
        StripZeros g) ∧
      ∃ l₁ l₂ : List Coeff, (∀ P ∈ l₁, Primitive P) ∧ (∀ P ∈ l₂, Primitive P) ∧
        l₁.prod = U * dirichletCoeff ψ ∧ l₂.prod = U * dirichletCoeff ψ ∧
        dirichletCoeff χ ∈ l₁ ∧ dirichletCoeff χ ∉ l₂ := by
  obtain ⟨Q, ⟨X⟩⟩ := (aux_exists (by norm_num : (2 : ℝ) < 5 / 2) le_rfl
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos)).exists
  obtain ⟨A, g, hcU, hdU, hzU⟩ := ufd_U X χ hpχ hoχ h2χ hGχ
  obtain ⟨B, h, hcV, hdV, hzV⟩ := ufd_U X ψ hpψ hoψ h2ψ hGψ
  have hU := ufd_U_selbergClass X χ hpχ hoχ h2χ hcU
  have hV := ufd_U_selbergClass X ψ hpψ hoψ h2ψ hcV
  have hcψ := char_continuation ψ hpψ hoψ h2ψ
  obtain ⟨m₃, f₃, hf₃, hp₃⟩ := ((member_iff_selbergClass _).mpr hU).factors
  obtain ⟨m₄, f₄, hf₄, hp₄⟩ := ((member_iff_selbergClass _).mpr hV).factors
  have hnU := ufd_not_dvd X χ hpχ hoχ h2χ
  refine ⟨_, _, hU, hV, ⟨A, g, hcU, hdU, hzU⟩, ⟨B, h, hcV, hdV, hzV⟩, by ring, hnU,
    ufd_not_dvd X ψ hpψ hoψ h2ψ, ⟨_, _, hcU.mul hcψ, ?_, ?_⟩,
    dirichletCoeff χ :: List.ofFn f₄, dirichletCoeff ψ :: List.ofFn f₃, ?_, ?_, ?_, ?_,
    List.mem_cons_self, ?_⟩
  · rw [Archimedean.join_degree, hdU, charArch_degree]
    norm_num
  · intro s h1 h2 h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hzU s h1 h2 h0
    · exact hGψ s h1 h2 (char_zero ψ hpψ h1 h0)
  · intro P hP
    rcases List.mem_cons.mp hP with hP | hP
    · rw [hP]; exact char_primitive χ hpχ hoχ h2χ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP; exact hf₄ i
  · intro P hP
    rcases List.mem_cons.mp hP with hP | hP
    · rw [hP]; exact char_primitive ψ hpψ hoψ h2ψ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP; exact hf₃ i
  · rw [List.prod_cons, List.prod_ofFn, hp₄]
    ring
  · rw [List.prod_cons, List.prod_ofFn, hp₃]
    ring
  · intro hm
    rcases List.mem_cons.mp hm with hm | hm
    · exact hne hm
    · exact not_mem_factors hnU hf₃ hp₃ hm

theorem dirichletCoeff_ne (χ₃ : DirichletCharacter ℂ 3) (h₃ : χ₃.Odd) (χ₄ : DirichletCharacter ℂ 4) :
    dirichletCoeff χ₃ ≠ dirichletCoeff χ₄ := by
  intro h
  have := congrArg (fun a : Coeff => a 2) h
  change (if (2 : ℕ) = 0 then 0 else χ₃ (2 : ℕ)) = (if (2 : ℕ) = 0 then 0 else χ₄ (2 : ℕ)) at this
  have e₃ : ((2 : ℕ) : ZMod 3) = -1 := by decide
  have u₄ : ¬ IsUnit ((2 : ℕ) : ZMod 4) := by
    rw [ZMod.isUnit_iff_coprime]
    decide
  rw [ite_eq_right two_ne_zero, ite_eq_right two_ne_zero, e₃, h₃, χ₄.map_nonunit u₄] at this
  norm_num at this

theorem small_odd_quadratic (n : ℕ) [NeZero n] (hn : n = 3 ∨ n = 4) :
    ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧ χ.Odd ∧ χ ^ 2 = 1 := by
  have hm : (-1 : ZMod n) ≠ 1 := by rcases hn with rfl | rfl <;> decide
  obtain ⟨χ,hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hm
  refine ⟨χ, ?_, ?_, ?_⟩
  · change χ.conductor = n
    by_contra h
    have hd := χ.conductor_dvd_level
    have hd2 : χ.conductor ∣ 2 := by
      have aux (m : ℕ) (e : m ∣ n) (hne : m ≠ n) : m ∣ 2 := by
        have hm := Nat.le_of_dvd (NeZero.pos n) e
        rcases hn with rfl | rfl <;> interval_cases m <;> norm_num at *
      exact aux _ hd h
    have he : (-1 : ZMod χ.conductor) = 1 := by
      have h2 := (ZMod.natCast_eq_zero_iff 2 χ.conductor).mpr hd2
      norm_num at h2
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := -1) (isCoprime_one_left.neg_left)
    simp only [Int.cast_neg, Int.cast_one, he, map_one] at e
    exact hχ e.symm
  · have e : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_sq, one_pow, map_one]
    exact (sq_eq_one_iff.mp e).resolve_left hχ
  · apply MulChar.ext
    intro a
    have ha : (a : ZMod n) ^ 2 = 1 := by
      have h (u v : ZMod n) : u * v = 1 → u * u = 1 := by
        revert u v
        rcases hn with rfl | rfl <;> decide
      rw [sq]
      exact h a a.inv a.val_inv
    rw [MulChar.pow_apply' _ (by decide : 2 ≠ 0), ← map_pow, ha, map_one, MulChar.one_apply a.isUnit]

theorem ufd_theorem_of_grh
    (hG : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) : UFDTheorem := by
  obtain ⟨χ₃,hp₃,ho₃,h₃⟩ := small_odd_quadratic 3 (Or.inl rfl)
  obtain ⟨χ₄,hp₄,ho₄,h₄⟩ := small_odd_quadratic 4 (Or.inr rfl)
  refine ⟨χ₃,hp₃,ho₃,h₃,χ₄,hp₄,ho₄,h₄,?_⟩
  obtain ⟨U, V, hU, hV, ⟨A, g, hcU, hdU, hzU⟩, ⟨B, h, hcV, hdV, hzV⟩, he, hnU, hnV,
    ⟨C, k, hcW, hdW, hzW⟩, l₁, l₂, hl₁, hl₂, hp₁, hp₂, hm₁, hm₂⟩ :=
    ufd_core χ₃ χ₄ hp₃ ho₃ h₃ hp₄ ho₄ h₄ (dirichletCoeff_ne χ₃ ho₃ χ₄) (hG 3 χ₃) (hG 4 χ₄)
  refine ⟨U, V, hU, hV, ⟨A, g, hcU⟩, ⟨B, h, hcV⟩, ⟨A, 0, g, hcU, hdU⟩, ⟨B, 0, h, hcV, hdV⟩, he,
    ⟨A, 0, g, hcU, hzU⟩, ⟨B, 0, h, hcV, hzV⟩, hnU, hnV, ⟨C, 0, k, hcW, hdW⟩,
    ⟨C, 0, k, hcW, hzW⟩, l₁, l₂, fun P hP => (primitive_iff_selbergClass P).mp (hl₁ P hP),
    fun P hP => (primitive_iff_selbergClass P).mp (hl₂ P hP), hp₁, hp₂, hm₁, hm₂⟩

end Selberg
