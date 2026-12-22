module

public import B0056.Box.TensorPower

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

theorem re_expect_mul_conj_le {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (ι : H →+ G) (Φ : G → ℂ) :
    (𝔼 h : G, 𝔼 x, Φ x * conj (Φ (x + h))).re ≤ (𝔼 a : H, 𝔼 x, Φ x * conj (Φ (x + ι a))).re := by
  set c : G → ℂ := fun x => 𝔼 a : H, Φ (x + ι a) with hc
  have hshift : ∀ x (a : H), c (x + ι a) = c x := by
    intro x a
    simp only [hc]
    refine Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun a' => ?_)
    simp only [Equiv.coe_addLeft, map_add, add_assoc]
  have hL : 𝔼 h : G, 𝔼 x, Φ x * conj (Φ (x + h)) = ((‖𝔼 x, Φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.expect_comm]
    have h1 : ∀ x, 𝔼 h, Φ x * conj (Φ (x + h)) = Φ x * conj (𝔼 y, Φ y) := by
      intro x
      rw [← Finset.mul_expect, conj_expect]
      congr 1
      exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    simp only [h1]
    rw [← Finset.expect_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hR : 𝔼 a : H, 𝔼 x, Φ x * conj (Φ (x + ι a)) = ((𝔼 x, ‖c x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : 𝔼 a : H, 𝔼 x, Φ x * conj (Φ (x + ι a)) = 𝔼 x, Φ x * conj (c x) := by
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [← Finset.mul_expect, hc, conj_expect]
    have h2 : 𝔼 x, c x * conj (c x) = 𝔼 x, Φ x * conj (c x) := by
      have h3 : ∀ x, c x * conj (c x) = 𝔼 a : H, Φ (x + ι a) * conj (c (x + ι a)) := by
        intro x
        simp only [hshift]
        rw [← Finset.expect_mul]
      simp only [h3]
      rw [Finset.expect_comm]
      have h4 : ∀ a : H, 𝔼 x, Φ (x + ι a) * conj (c (x + ι a)) = 𝔼 x, Φ x * conj (c x) :=
        fun a => expect_add_right (fun x => Φ x * conj (c x)) (ι a)
      simp only [h4, Fintype.expect_const]
    rw [h1, ← h2, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re]
  have hE : 𝔼 x, c x = 𝔼 x, Φ x := by
    simp only [hc]
    rw [Finset.expect_comm]
    have : ∀ a : H, 𝔼 x, Φ (x + ι a) = 𝔼 x, Φ x := fun a => expect_add_right Φ (ι a)
    simp only [this, Fintype.expect_const]
  rw [← hE]
  exact norm_expect_sq_le c

theorem re_gowersAvg_succ_le {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (ι : H →+ G) (r : ℕ) (f : G → ℂ) :
    (gowersAvg (r + 1) f).re ≤ (𝔼 a : H, gowersAvg r (mulDeriv (ι a) f)).re := by
  rw [gowersAvg_succ]
  simp only [gowersAvg_mulDeriv]
  rw [Finset.expect_comm, Finset.expect_comm (s := (univ : Finset H)), Complex.re_expect,
    Complex.re_expect]
  exact Finset.expect_le_expect fun h _ => re_expect_mul_conj_le ι _

variable {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [Fintype B]
  [DecidableEq B]

def boxDerivGowersAvg (r : ℕ) (g : A × B → ℂ) : ℂ :=
  𝔼 a : A, 𝔼 b : B, gowersAvg r (mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) g))

omit [DecidableEq A] [DecidableEq B] in
theorem boxDerivGowersAvg_zero (g : A × B → ℂ) : boxDerivGowersAvg 0 g = boxAvg g := by
  simp only [boxDerivGowersAvg, gowersAvg_zero, boxAvg, boxCoeff]

omit [DecidableEq A] [DecidableEq B] in
theorem boxDerivGowersAvg_one (g : A × B → ℂ) : boxDerivGowersAvg 1 g = (boxMeanSq g : ℂ) := by
  simp only [boxDerivGowersAvg, gowersAvg_one, boxMeanSq, boxCoeff, Complex.ofReal_expect]

omit [DecidableEq A] [DecidableEq B] in
theorem boxDerivGowersAvg_succ (r : ℕ) (g : A × B → ℂ) :
    boxDerivGowersAvg (r + 1) g = 𝔼 h, boxDerivGowersAvg r (mulDeriv h g) := by
  simp only [boxDerivGowersAvg, gowersAvg_succ]
  have h1 : ∀ (a : A) (b : B) (h : A × B),
      mulDeriv h (mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) g)) =
        mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) (mulDeriv h g)) := by
    intro a b h
    rw [mulDeriv_comm h, mulDeriv_comm h]
  simp only [h1]
  calc 𝔼 a : A, 𝔼 b : B, 𝔼 h : A × B,
        gowersAvg r (mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) (mulDeriv h g)))
      = 𝔼 a : A, 𝔼 h : A × B, 𝔼 b : B,
        gowersAvg r (mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) (mulDeriv h g))) :=
        Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
    _ = _ := Finset.expect_comm _ _ _

omit [DecidableEq A] [DecidableEq B] in
theorem boxDerivGowersAvg_eq_re (r : ℕ) (g : A × B → ℂ) :
    boxDerivGowersAvg r g = ((boxDerivGowersAvg r g).re : ℂ) ∧ 0 ≤ (boxDerivGowersAvg r g).re := by
  induction r generalizing g with
  | zero =>
    rw [boxDerivGowersAvg_zero]
    exact ⟨boxAvg_eq_re g, re_boxAvg_nonneg g⟩
  | succ r ih =>
    rw [boxDerivGowersAvg_succ, Complex.re_expect]
    refine ⟨?_, Finset.expect_nonneg fun h _ => (ih _).2⟩
    rw [Complex.ofReal_expect]
    exact Finset.expect_congr rfl fun h _ => (ih _).1

omit [DecidableEq A] [DecidableEq B] in
theorem re_gowersAvg_le_re_boxDerivGowersAvg (r : ℕ) (g : A × B → ℂ) :
    (gowersAvg (r + 2) g).re ≤ (boxDerivGowersAvg r g).re := by
  refine (re_gowersAvg_succ_le (AddMonoidHom.inl A B) (r + 1) g).trans ?_
  rw [boxDerivGowersAvg, Complex.re_expect, Complex.re_expect]
  refine Finset.expect_le_expect fun a _ => ?_
  refine (re_gowersAvg_succ_le (AddMonoidHom.inr A B) r _).trans (le_of_eq ?_)
  simp only [Complex.re_expect, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]

theorem re_boxDerivGowersAvg_succ_pow_le (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (r : ℕ) :
    ∀ g : A × B → ℂ, (∀ z, ‖g z‖ ≤ 1) →
      (boxDerivGowersAvg (r + 1) g).re ^ (40 * largeFiberExponent m + 5) ≤
        (boxDerivGowersAvg r g).re := by
  induction r with
  | zero =>
    intro g hg
    rw [boxDerivGowersAvg_one, boxDerivGowersAvg_zero, Complex.ofReal_re]
    exact boxMeanSq_pow_le_re_boxAvg m hA hB g hg
  | succ r ih =>
    intro g hg
    rw [boxDerivGowersAvg_succ (r + 1), boxDerivGowersAvg_succ r, Complex.re_expect,
      Complex.re_expect]
    refine (pow_expect_le_expect_pow _ (fun h => (boxDerivGowersAvg_eq_re _ _).2) _).trans ?_
    exact Finset.expect_le_expect fun h _ => ih _ (norm_mulDeriv_le_one h g hg)

theorem re_boxDerivGowersAvg_pow_le (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (r : ℕ) (g : A × B → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ 1) :
    (boxDerivGowersAvg r g).re ^ (40 * largeFiberExponent m + 5) ^ r ≤ (boxAvg g).re := by
  induction r with
  | zero => rw [pow_zero, pow_one, boxDerivGowersAvg_zero]
  | succ r ih =>
    refine le_trans ?_ ih
    rw [pow_succ', pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (boxDerivGowersAvg_eq_re _ _).2 _)
      (re_boxDerivGowersAvg_succ_pow_le m hA hB r g hg) _

theorem exists_cut_of_gowersAvg (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (s : ℕ) (hs : 2 ≤ s) (g : A × B → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      (gowersAvg s g).re ^ (40 * largeFiberExponent m + 5) ^ (s - 2) ≤
        ‖𝔼 z : A × B, g z * u z.1 * v z.2‖ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨u, v, hu, hv, huv⟩ := exists_cut_ge_boxAvg g hg
  refine ⟨u, v, hu, hv, le_trans ?_ huv⟩
  rw [Nat.add_sub_cancel]
  refine le_trans ?_ (re_boxDerivGowersAvg_pow_le m hA hB r g hg)
  exact pow_le_pow_left₀ (re_gowersAvg_nonneg (by omega) g)
    (re_gowersAvg_le_re_boxDerivGowersAvg r g) _

end

end B0056
