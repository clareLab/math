module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0174

open Finset

variable {p : ℕ}

def shearFst (t : ZMod p) (θ : ZMod p × ZMod p) : ZMod p × ZMod p := (θ.1 + t * θ.2, θ.2)

def shearSnd (t : ZMod p) (θ : ZMod p × ZMod p) : ZMod p × ZMod p := (θ.1, θ.2 + t * θ.1)

theorem shearFst_injective (t : ZMod p) : Function.Injective (shearFst t) := by
  intro x y h
  simp only [shearFst, Prod.mk.injEq] at h
  refine Prod.ext ?_ h.2
  have h1 := h.1
  rwa [h.2, add_left_inj] at h1

theorem shearSnd_injective (t : ZMod p) : Function.Injective (shearSnd t) := by
  intro x y h
  simp only [shearSnd, Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  have h2 := h.2
  rwa [h.1, add_left_inj] at h2

def IsCentral (θ : ZMod p × ZMod p) : Prop :=
  4 * |θ.1.valMinAbs| < (p : ℤ) ∧ 4 * |θ.2.valMinAbs| < (p : ℤ)

instance (θ : ZMod p × ZMod p) : Decidable (IsCentral θ) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem bounds_of_four_mul_abs_lt {x n : ℤ} (h : 4 * |x| < n) : -n < 4 * x ∧ 4 * x < n := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> constructor <;> linarith

theorem valMinAbs_eq_of_cast_eq (x : ZMod p) (y : ℤ) (hxy : ((y : ℤ) : ZMod p) = x)
    (hx : 4 * |x.valMinAbs| < p) (hy : 4 * |y| < 3 * p) : x.valMinAbs = y := by
  have hd : (p : ℤ) ∣ x.valMinAbs - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, hxy, sub_self]
  have h1 := bounds_of_four_mul_abs_lt hx
  have h2 := bounds_of_four_mul_abs_lt hy
  have hlt : |x.valMinAbs - y| < p := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hlt)

theorem shear_aux_pos (a b : ℤ) (h : |b| < |a| ∨ (b = a ∧ a ≠ 0)) :
    |a| < |b + 2 * a| ∧ 0 < a * (b + 2 * a) := by
  rcases h with h | ⟨rfl, ha⟩
  · rcases abs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases abs_cases b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      rcases abs_cases (b + 2 * a) with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
      constructor <;> nlinarith
  · rcases lt_or_gt_of_ne ha with ha | ha
    · rw [abs_of_neg ha, abs_of_neg (by linarith)]
      constructor <;> nlinarith
    · rw [abs_of_pos ha, abs_of_pos (by linarith)]
      constructor <;> nlinarith

theorem shear_aux_neg (a b : ℤ) (h : |b| < |a| ∨ (b = -a ∧ a ≠ 0)) :
    |a| < |b - 2 * a| ∧ a * (b - 2 * a) < 0 := by
  have h' : |-b| < |a| ∨ (-b = a ∧ a ≠ 0) := by
    rcases h with h | ⟨rfl, ha⟩
    · left
      rwa [abs_neg]
    · right
      exact ⟨neg_neg a, ha⟩
  obtain ⟨h1, h2⟩ := shear_aux_pos a (-b) h'
  refine ⟨?_, ?_⟩
  · rw [← abs_neg (b - 2 * a)]
    convert h1 using 2
    ring
  · nlinarith

theorem four_mul_abs_add_lt {a b k n : ℤ} (hk : k = 2 ∨ k = -2) (ha : 4 * |a| < n)
    (hb : 4 * |b| < n) : 4 * |b + k * a| < 3 * n := by
  obtain ⟨ha1, ha2⟩ := bounds_of_four_mul_abs_lt ha
  obtain ⟨hb1, hb2⟩ := bounds_of_four_mul_abs_lt hb
  rcases abs_cases (b + k * a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    rcases hk with rfl | rfl <;> linarith

theorem shearSnd_valMinAbs (θ : ZMod p × ZMod p) (k : ℤ) (hk : k = 2 ∨ k = -2)
    (hC : IsCentral θ) (hC' : IsCentral (shearSnd (k : ZMod p) θ)) :
    (shearSnd (k : ZMod p) θ).2.valMinAbs = θ.2.valMinAbs + k * θ.1.valMinAbs := by
  refine valMinAbs_eq_of_cast_eq _ _ ?_ hC'.2 (four_mul_abs_add_lt hk hC.1 hC.2)
  push_cast
  rfl

theorem shearFst_valMinAbs (θ : ZMod p × ZMod p) (k : ℤ) (hk : k = 2 ∨ k = -2)
    (hC : IsCentral θ) (hC' : IsCentral (shearFst (k : ZMod p) θ)) :
    (shearFst (k : ZMod p) θ).1.valMinAbs = θ.1.valMinAbs + k * θ.2.valMinAbs := by
  refine valMinAbs_eq_of_cast_eq _ _ ?_ hC'.1 (four_mul_abs_add_lt hk hC.2 hC.1)
  push_cast
  rfl

theorem shearSnd_two (θ : ZMod p × ZMod p) (hC : IsCentral θ)
    (hA : |θ.2.valMinAbs| < |θ.1.valMinAbs| ∨
      (θ.2.valMinAbs = θ.1.valMinAbs ∧ θ.1.valMinAbs ≠ 0))
    (hC' : IsCentral (shearSnd ((2 : ℤ) : ZMod p) θ)) :
    |(shearSnd ((2 : ℤ) : ZMod p) θ).1.valMinAbs| <
        |(shearSnd ((2 : ℤ) : ZMod p) θ).2.valMinAbs| ∧
      0 < (shearSnd ((2 : ℤ) : ZMod p) θ).1.valMinAbs *
        (shearSnd ((2 : ℤ) : ZMod p) θ).2.valMinAbs := by
  rw [shearSnd_valMinAbs θ 2 (Or.inl rfl) hC hC']
  exact shear_aux_pos _ _ hA

theorem shearSnd_neg_two (θ : ZMod p × ZMod p) (hC : IsCentral θ)
    (hA : |θ.2.valMinAbs| < |θ.1.valMinAbs| ∨
      (θ.2.valMinAbs = -θ.1.valMinAbs ∧ θ.1.valMinAbs ≠ 0))
    (hC' : IsCentral (shearSnd ((-2 : ℤ) : ZMod p) θ)) :
    |(shearSnd ((-2 : ℤ) : ZMod p) θ).1.valMinAbs| <
        |(shearSnd ((-2 : ℤ) : ZMod p) θ).2.valMinAbs| ∧
      (shearSnd ((-2 : ℤ) : ZMod p) θ).1.valMinAbs *
        (shearSnd ((-2 : ℤ) : ZMod p) θ).2.valMinAbs < 0 := by
  rw [shearSnd_valMinAbs θ (-2) (Or.inr rfl) hC hC']
  have h := shear_aux_neg _ _ hA
  have e : θ.2.valMinAbs + -2 * θ.1.valMinAbs = θ.2.valMinAbs - 2 * θ.1.valMinAbs := by ring
  rw [e]
  exact h

theorem shearFst_two (θ : ZMod p × ZMod p) (hC : IsCentral θ)
    (hA : |θ.1.valMinAbs| < |θ.2.valMinAbs|)
    (hC' : IsCentral (shearFst ((2 : ℤ) : ZMod p) θ)) :
    |(shearFst ((2 : ℤ) : ZMod p) θ).2.valMinAbs| <
        |(shearFst ((2 : ℤ) : ZMod p) θ).1.valMinAbs| ∧
      0 < (shearFst ((2 : ℤ) : ZMod p) θ).1.valMinAbs *
        (shearFst ((2 : ℤ) : ZMod p) θ).2.valMinAbs := by
  rw [shearFst_valMinAbs θ 2 (Or.inl rfl) hC hC']
  have h := shear_aux_pos _ _ (Or.inl hA)
  exact ⟨h.1, by rw [mul_comm]; exact h.2⟩

theorem shearFst_neg_two (θ : ZMod p × ZMod p) (hC : IsCentral θ)
    (hA : |θ.1.valMinAbs| < |θ.2.valMinAbs|)
    (hC' : IsCentral (shearFst ((-2 : ℤ) : ZMod p) θ)) :
    |(shearFst ((-2 : ℤ) : ZMod p) θ).2.valMinAbs| <
        |(shearFst ((-2 : ℤ) : ZMod p) θ).1.valMinAbs| ∧
      (shearFst ((-2 : ℤ) : ZMod p) θ).1.valMinAbs *
        (shearFst ((-2 : ℤ) : ZMod p) θ).2.valMinAbs < 0 := by
  rw [shearFst_valMinAbs θ (-2) (Or.inr rfl) hC hC']
  have h := shear_aux_neg _ _ (Or.inl hA)
  have e : θ.1.valMinAbs + -2 * θ.2.valMinAbs = θ.1.valMinAbs - 2 * θ.2.valMinAbs := by ring
  rw [e]
  exact ⟨h.1, by rw [mul_comm]; exact h.2⟩

variable [NeZero p]

theorem central_zero : IsCentral (0 : ZMod p × ZMod p) := by
  simpa [IsCentral] using Nat.pos_of_ne_zero (NeZero.ne p)

theorem sum_le_sum_image_add (f : ZMod p × ZMod p → ℝ) (hf : ∀ θ, 0 ≤ f θ)
    (g : ZMod p × ZMod p → ZMod p × ZMod p) (hg : Function.Injective g)
    (A : Finset (ZMod p × ZMod p)) :
    ∑ θ ∈ A, f (g θ) ≤ ∑ θ ∈ (A.filter fun θ => IsCentral (g θ)).image g, f θ +
      ∑ θ ∈ univ.filter (fun θ => ¬ IsCentral θ), f θ := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun θ => IsCentral (g θ)),
    Finset.sum_image (fun x _ y _ h => hg h)]
  gcongr
  rw [← Finset.sum_image (s := A.filter fun θ => ¬ IsCentral (g θ)) (fun x _ y _ h => hg h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun θ _ _ => hf θ
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact hy.2

theorem partition_aux (a b : ℤ) (x : ℝ) :
    (if a = 0 ∧ b = 0 then 0 else x) = (if |b| < |a| then x else 0) +
      (if |a| < |b| then x else 0) + (if b = a ∧ a ≠ 0 then x else 0) +
      (if b = -a ∧ a ≠ 0 then x else 0) := by
  rcases lt_trichotomy |a| |b| with h | h | h
  · have h0 : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    have h1 : ¬ |b| < |a| := not_lt.mpr h.le
    have h3 : ¬ (b = a ∧ a ≠ 0) := by
      rintro ⟨rfl, -⟩
      exact lt_irrefl _ h
    have h4 : ¬ (b = -a ∧ a ≠ 0) := by
      rintro ⟨rfl, -⟩
      simp at h
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h, ite_eq_right h3, ite_eq_right h4]
    ring
  · have h1 : ¬ |b| < |a| := by rw [h]; exact lt_irrefl _
    have h2 : ¬ |a| < |b| := by rw [h]; exact lt_irrefl _
    by_cases ha : a = 0
    · have hb : b = 0 := by
        rw [ha, abs_zero] at h
        exact abs_eq_zero.mp h.symm
      have h3 : ¬ (b = a ∧ a ≠ 0) := fun h' => h'.2 ha
      have h4 : ¬ (b = -a ∧ a ≠ 0) := fun h' => h'.2 ha
      rw [ite_eq_left ⟨ha, hb⟩, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      ring
    · have h0 : ¬ (a = 0 ∧ b = 0) := fun h' => ha h'.1
      rcases abs_eq_abs.mp h with e | e
      · have h4 : ¬ (b = -a ∧ a ≠ 0) := by
          rintro ⟨hb, -⟩
          apply ha
          linarith
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨e.symm, ha⟩,
          ite_eq_right h4]
        ring
      · have h3 : ¬ (b = a ∧ a ≠ 0) := by
          rintro ⟨hb, -⟩
          apply ha
          linarith
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_left ⟨by linarith, ha⟩]
        ring
  · have h0 : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    have h2 : ¬ |a| < |b| := not_lt.mpr h.le
    have h3 : ¬ (b = a ∧ a ≠ 0) := by
      rintro ⟨rfl, -⟩
      exact lt_irrefl _ h
    have h4 : ¬ (b = -a ∧ a ≠ 0) := by
      rintro ⟨rfl, -⟩
      simp at h
    rw [ite_eq_right h0, ite_eq_left h, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    ring

omit [NeZero p] in
theorem sum_image_le_of_disjoint (f : ZMod p × ZMod p → ℝ) (hf : ∀ θ, 0 ≤ f θ)
    (X Y Z : Finset (ZMod p × ZMod p)) (hX : X ⊆ Z) (hY : Y ⊆ Z) (hXY : Disjoint X Y) :
    ∑ θ ∈ X, f θ + ∑ θ ∈ Y, f θ ≤ ∑ θ ∈ Z, f θ := by
  rw [← Finset.sum_union hXY]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hX hY) fun θ _ _ => hf θ

theorem sum_ne_zero_le_of_shear (f : ZMod p × ZMod p → ℝ) (hf : ∀ θ, 0 ≤ f θ) (η c : ℝ)
    (hc : ∑ θ ∈ univ.filter (fun θ => ¬ IsCentral θ), f θ ≤ c)
    (h1 : ∀ A : Finset (ZMod p × ZMod p),
      ∑ θ ∈ A, f θ - η ≤ ∑ θ ∈ A, f (shearSnd ((2 : ℤ) : ZMod p) θ))
    (h2 : ∀ A : Finset (ZMod p × ZMod p),
      ∑ θ ∈ A, f θ - η ≤ ∑ θ ∈ A, f (shearSnd ((-2 : ℤ) : ZMod p) θ))
    (h3 : ∀ A : Finset (ZMod p × ZMod p),
      ∑ θ ∈ A, f θ - η ≤ ∑ θ ∈ A, f (shearFst ((2 : ℤ) : ZMod p) θ))
    (h4 : ∀ A : Finset (ZMod p × ZMod p),
      ∑ θ ∈ A, f θ - η ≤ ∑ θ ∈ A, f (shearFst ((-2 : ℤ) : ZMod p) θ)) :
    ∑ θ ∈ univ.filter (· ≠ 0), f θ ≤ 4 * η + 5 * c := by
  set gp := shearSnd ((2 : ℤ) : ZMod p) with hgp
  set gm := shearSnd ((-2 : ℤ) : ZMod p) with hgm
  set hp := shearFst ((2 : ℤ) : ZMod p) with hhp
  set hm := shearFst ((-2 : ℤ) : ZMod p) with hhm
  set nc := (univ.filter fun θ : ZMod p × ZMod p => ¬ IsCentral θ) with hnc
  set sI := (univ.filter fun θ : ZMod p × ZMod p =>
    IsCentral θ ∧ |θ.2.valMinAbs| < |θ.1.valMinAbs|) with hsI
  set sJ := (univ.filter fun θ : ZMod p × ZMod p =>
    IsCentral θ ∧ |θ.1.valMinAbs| < |θ.2.valMinAbs|) with hsJ
  set sP := (univ.filter fun θ : ZMod p × ZMod p =>
    IsCentral θ ∧ (θ.2.valMinAbs = θ.1.valMinAbs ∧ θ.1.valMinAbs ≠ 0)) with hsP
  set sM := (univ.filter fun θ : ZMod p × ZMod p =>
    IsCentral θ ∧ (θ.2.valMinAbs = -θ.1.valMinAbs ∧ θ.1.valMinAbs ≠ 0)) with hsM
  have dIP : Disjoint sI sP := by
    rw [hsI, hsP, Finset.disjoint_filter]
    rintro θ - ⟨-, h⟩ ⟨-, e, -⟩
    rw [e] at h
    exact lt_irrefl _ h
  have dIM : Disjoint sI sM := by
    rw [hsI, hsM, Finset.disjoint_filter]
    rintro θ - ⟨-, h⟩ ⟨-, e, -⟩
    rw [e, abs_neg] at h
    exact lt_irrefl _ h
  have stepV : ∑ θ ∈ sI ∪ sP, f θ + ∑ θ ∈ sI ∪ sM, f θ - 2 * η - 2 * c ≤
      ∑ θ ∈ sJ, f θ := by
    have hX := sum_le_sum_image_add f hf gp (shearSnd_injective _) (sI ∪ sP)
    have hY := sum_le_sum_image_add f hf gm (shearSnd_injective _) (sI ∪ sM)
    have hZ := sum_image_le_of_disjoint f hf
      (((sI ∪ sP).filter fun θ => IsCentral (gp θ)).image gp)
      (((sI ∪ sM).filter fun θ => IsCentral (gm θ)).image gm) sJ ?_ ?_ ?_
    · linarith [h1 (sI ∪ sP), h2 (sI ∪ sM)]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hsI, hsP] at hy
      have hC : IsCentral y := by rcases hy.1 with h | h <;> exact h.1
      have hA : |y.2.valMinAbs| < |y.1.valMinAbs| ∨
          (y.2.valMinAbs = y.1.valMinAbs ∧ y.1.valMinAbs ≠ 0) := by
        rcases hy.1 with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      simp only [hsJ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, (shearSnd_two y hC hA hy.2).1⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hsI, hsM] at hy
      have hC : IsCentral y := by rcases hy.1 with h | h <;> exact h.1
      have hA : |y.2.valMinAbs| < |y.1.valMinAbs| ∨
          (y.2.valMinAbs = -y.1.valMinAbs ∧ y.1.valMinAbs ≠ 0) := by
        rcases hy.1 with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      simp only [hsJ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, (shearSnd_neg_two y hC hA hy.2).1⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hx'
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hsI, hsP,
        hsM] at hy hz
      have hCy : IsCentral y := by rcases hy.1 with h | h <;> exact h.1
      have hAy : |y.2.valMinAbs| < |y.1.valMinAbs| ∨
          (y.2.valMinAbs = y.1.valMinAbs ∧ y.1.valMinAbs ≠ 0) := by
        rcases hy.1 with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      have hCz : IsCentral z := by rcases hz.1 with h | h <;> exact h.1
      have hAz : |z.2.valMinAbs| < |z.1.valMinAbs| ∨
          (z.2.valMinAbs = -z.1.valMinAbs ∧ z.1.valMinAbs ≠ 0) := by
        rcases hz.1 with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      have k1 := (shearSnd_two y hCy hAy hy.2).2
      have k2 := (shearSnd_neg_two z hCz hAz hz.2).2
      rw [show shearSnd ((-2 : ℤ) : ZMod p) z = gp y from hzy] at k2
      linarith
  have stepH : 2 * ∑ θ ∈ sJ, f θ - 2 * η - 2 * c ≤ ∑ θ ∈ sI, f θ := by
    have hX := sum_le_sum_image_add f hf hp (shearFst_injective _) sJ
    have hY := sum_le_sum_image_add f hf hm (shearFst_injective _) sJ
    have hZ := sum_image_le_of_disjoint f hf ((sJ.filter fun θ => IsCentral (hp θ)).image hp)
      ((sJ.filter fun θ => IsCentral (hm θ)).image hm) sI ?_ ?_ ?_
    · linarith [h3 sJ, h4 sJ]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsJ] at hy
      simp only [hsI, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, (shearFst_two y hy.1.1 hy.1.2 hy.2).1⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsJ] at hy
      simp only [hsI, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, (shearFst_neg_two y hy.1.1 hy.1.2 hy.2).1⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsJ] at hy hz
      have k1 := (shearFst_two y hy.1.1 hy.1.2 hy.2).2
      have k2 := (shearFst_neg_two z hz.1.1 hz.1.2 hz.2).2
      rw [show shearFst ((-2 : ℤ) : ZMod p) z = hp y from hzy] at k2
      linarith
  have eP : ∑ θ ∈ sI ∪ sP, f θ = ∑ θ ∈ sI, f θ + ∑ θ ∈ sP, f θ := Finset.sum_union dIP
  have eM : ∑ θ ∈ sI ∪ sM, f θ = ∑ θ ∈ sI, f θ + ∑ θ ∈ sM, f θ := Finset.sum_union dIM
  have total : ∑ θ ∈ univ.filter (· ≠ 0), f θ = ∑ θ ∈ sI, f θ + ∑ θ ∈ sJ, f θ +
      ∑ θ ∈ sP, f θ + ∑ θ ∈ sM, f θ + ∑ θ ∈ nc, f θ := by
    simp only [hsI, hsJ, hsP, hsM, hnc, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    have hz : θ = 0 ↔ θ.1.valMinAbs = 0 ∧ θ.2.valMinAbs = 0 := by
      rw [ZMod.valMinAbs_eq_zero, ZMod.valMinAbs_eq_zero, Prod.ext_iff]
      rfl
    by_cases hC : IsCentral θ
    · have e := partition_aux θ.1.valMinAbs θ.2.valMinAbs (f θ)
      have e' : (if θ ≠ 0 then f θ else 0) =
          (if θ.1.valMinAbs = 0 ∧ θ.2.valMinAbs = 0 then 0 else f θ) := by
        by_cases h : θ = 0
        · rw [ite_eq_right (not_not.mpr h), ite_eq_left (hz.mp h)]
        · rw [ite_eq_left h, ite_eq_right (fun h' => h (hz.mpr h'))]
      rw [e', e]
      simp only [hC, true_and, not_true_eq_false, ↓reduceIte, add_zero]
    · have h0 : θ ≠ 0 := by
        rintro rfl
        exact hC central_zero
      simp only [hC, false_and, ↓reduceIte, not_false_eq_true, zero_add]
      exact ite_eq_left h0
  linarith

end B0174
