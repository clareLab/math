module

public import B0182.Stability.Constant

@[expose] public section

namespace B0182

open Finset B0057 B0057.Statements Real
open scoped BigOperators ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Fintype V]

omit [Fintype V] in
theorem isNonclassicalPoly_neg {D : ℕ} {P : V → UnitAddCircle}
    (hP : IsNonclassicalPoly D P) : IsNonclassicalPoly D (fun x => -P x) := by
  simpa using (isNonclassicalPoly_const D (0 : UnitAddCircle)).sub hP

theorem norm_toCircle_mul (θ : UnitAddCircle) (z : ℂ) :
    ‖(AddCircle.toCircle θ : ℂ) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_toCircle, one_mul]

theorem one_sub_norm_expect_le {w : V → ℂ} (hw : ∀ x, ‖w x‖ = 1) {β : ℝ}
    (hβ : ∀ h, 𝔼 x, ‖w (x + h) - w x‖ ≤ β) : 1 - ‖𝔼 x, w x‖ ≤ β := by
  set c := 𝔼 x, w x
  have hpt : ∀ x, ‖w x - c‖ ≤ 𝔼 h, ‖w (x + h) - w x‖ := fun x => by
    have e : w x - c = 𝔼 h, (w x - w (x + h)) := by
      rw [expect_sub_distrib, Fintype.expect_const,
        show 𝔼 h, w (x + h) = c from by
          rw [show (fun h => w (x + h)) = fun h => w (h + x) from funext fun h => by
            rw [add_comm]]
          exact expect_add_right w x]
    rw [e]
    refine norm_expect_le.trans_eq (expect_congr rfl fun h _ => ?_)
    exact norm_sub_rev _ _
  have h1 : 𝔼 x, ‖w x - c‖ ≤ β := by
    calc 𝔼 x, ‖w x - c‖ ≤ 𝔼 x, 𝔼 h, ‖w (x + h) - w x‖ := expect_le_expect fun x _ => hpt x
      _ = 𝔼 h, 𝔼 x, ‖w (x + h) - w x‖ := Finset.expect_comm _ _ _
      _ ≤ 𝔼 _h : V, β := expect_le_expect fun h _ => hβ h
      _ = β := Fintype.expect_const _
  have h2 : 1 - ‖c‖ ≤ 𝔼 x, ‖w x - c‖ := by
    calc 1 - ‖c‖ = 𝔼 x, (‖w x‖ - ‖c‖) := by
          rw [expect_sub_distrib, Fintype.expect_const, expect_congr rfl fun x _ => hw x,
            Fintype.expect_const]
      _ ≤ 𝔼 x, ‖w x - c‖ := expect_le_expect fun x _ => norm_sub_norm_le _ _
  linarith

theorem exists_add_eq_of_card_lt {A : Finset V} (hA : Fintype.card V < 2 * A.card) (h : V) :
    ∃ a ∈ A, ∃ b ∈ A, a + b = h := by
  classical
  by_contra hne
  push Not at hne
  have hdisj : Disjoint A (A.image fun a => h - a) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
    exact hne a ha (h - a) hb (by abel)
  have hc : (A.image fun a => h - a).card = A.card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hle := Finset.card_le_univ (A.disjUnion (A.image fun a => h - a) hdisj)
  rw [Finset.card_disjUnion, hc] at hle
  omega

theorem toCircle_add_mul (a b : UnitAddCircle) (z : ℂ) :
    (AddCircle.toCircle (a + b) : ℂ) * z =
      (AddCircle.toCircle a : ℂ) * ((AddCircle.toCircle b : ℂ) * z) := by
  rw [AddCircle.toCircle_add, Circle.coe_mul, mul_assoc]

theorem exists_isNonclassicalPoly_succ_of_approx {d : ℕ} {v : V → ℂ} (hv : ∀ x, ‖v x‖ = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 3 * β < (1 / 2 : ℝ) ^ d) (R : V → V → UnitAddCircle)
    (hR : ∀ h, IsNonclassicalPoly d (R h))
    (happ : ∀ h, 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ ≤ β) :
    ∃ P : V → UnitAddCircle, IsNonclassicalPoly (d + 1) P ∧
      𝔼 x, ‖v x - (AddCircle.toCircle (P x) : ℂ)‖ ≤ 2 * Real.sqrt (7 * β) := by
  have hβ1 : 3 * β < 1 := hβ.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  set c : V → V → V → UnitAddCircle := fun h h' x => R (h + h') x - R h' (x + h) - R h x
    with hcdef
  have hcpoly : ∀ h h', IsNonclassicalPoly d (c h h') := fun h h' =>
    ((hR (h + h')).sub ((hR h').comp_add (AddMonoidHom.id V) h)).sub (hR h)
  have hcsmall : ∀ h h', 𝔼 x, ‖(AddCircle.toCircle (c h h' x) : ℂ) - 1‖ ≤ 3 * β := fun h h' => by
    have hpt : ∀ x, ‖(AddCircle.toCircle (c h h' x) : ℂ) - 1‖ ≤
        ‖v (x + (h + h')) - (AddCircle.toCircle (R (h + h') x) : ℂ) * v x‖ +
        ‖v ((x + h) + h') - (AddCircle.toCircle (R h' (x + h)) : ℂ) * v (x + h)‖ +
        ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ := fun x => by
      have e1 : c h h' x = R (h + h') x - (R h' (x + h) + R h x) := by
        simp only [hcdef]
        abel
      have hn : ∀ z : ℂ, ‖z‖ = ‖z * v x‖ := fun z => by rw [norm_mul, hv x, mul_one]
      rw [e1, norm_toCircle_sub_sub_one, hn ((AddCircle.toCircle (R (h + h') x) : ℂ) -
        (AddCircle.toCircle (R h' (x + h) + R h x) : ℂ)), sub_mul, toCircle_add_mul,
        ← add_assoc x h h']
      have e2 : (AddCircle.toCircle (R (h + h') x) : ℂ) * v x -
          (AddCircle.toCircle (R h' (x + h)) : ℂ) * ((AddCircle.toCircle (R h x) : ℂ) * v x) =
          -(v (x + h + h') - (AddCircle.toCircle (R (h + h') x) : ℂ) * v x) +
          (v (x + h + h') - (AddCircle.toCircle (R h' (x + h)) : ℂ) * v (x + h)) +
          (AddCircle.toCircle (R h' (x + h)) : ℂ) *
            (v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x) := by ring
      rw [e2]
      refine (norm_add₃_le).trans ?_
      rw [norm_neg, norm_toCircle_mul, add_assoc x h h']
    calc 𝔼 x, ‖(AddCircle.toCircle (c h h' x) : ℂ) - 1‖
        ≤ 𝔼 x, (‖v (x + (h + h')) - (AddCircle.toCircle (R (h + h') x) : ℂ) * v x‖ +
          ‖v ((x + h) + h') - (AddCircle.toCircle (R h' (x + h)) : ℂ) * v (x + h)‖ +
          ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖) :=
          expect_le_expect fun x _ => hpt x
      _ = 𝔼 x, ‖v (x + (h + h')) - (AddCircle.toCircle (R (h + h') x) : ℂ) * v x‖ +
          𝔼 x, ‖v (x + h') - (AddCircle.toCircle (R h' x) : ℂ) * v x‖ +
          𝔼 x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ := by
          rw [expect_add_distrib, expect_add_distrib,
            expect_add_right (fun y => ‖v (y + h') - (AddCircle.toCircle (R h' y) : ℂ) * v y‖) h]
      _ ≤ β + β + β := add_le_add (add_le_add (happ _) (happ _)) (happ _)
      _ = 3 * β := by ring
  have hconst : ∀ h h' x, c h h' x = c h h' 0 := fun h h' x => by
    rcases d with _ | d
    · exact eq_of_isNonclassicalPoly_zero (hcpoly h h') x 0
    · refine eq_of_isNonclassicalPoly_of_expect_lt d (hcpoly h h') ?_ x
      refine (hcsmall h h').trans_lt (hβ.trans_le ?_)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ d)
  have hγ : ∀ h h', ‖(AddCircle.toCircle (c h h' 0) : ℂ) - 1‖ ≤ 3 * β := fun h h' => by
    have := hcsmall h h'
    rwa [expect_congr rfl fun x _ => by rw [hconst h h' x], Fintype.expect_const] at this
  choose r hr hr2 hr4 using fun h h' => exists_lift (c h h' 0)
  have hrb : ∀ h h', |r h h'| ≤ 3 * β / 4 := fun h h' => by
    have := (hr4 h h').trans (hγ h h')
    linarith
  have hcocT : ∀ h h' h'', c h h' 0 + c (h + h') h'' 0 = c h (h' + h'') 0 + c h' h'' 0 :=
    fun h h' h'' => by
      rw [← hconst h' h'' h]
      simp only [hcdef, zero_add, add_assoc]
      abel
  have hcoc : ∀ h h' h'', r h h' + r (h + h') h'' = r h (h' + h'') + r h' h'' :=
    fun h h' h'' => by
      set z := r h h' + r (h + h') h'' - r h (h' + h'') - r h' h'' with hz
      have hzT : (z : UnitAddCircle) = 0 := by
        rw [hz, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add, hr, hr, hr, hr,
          hcocT]
        abel
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hzT
      have hzb : |z| < 1 := by
        have h1 := hrb h h'
        have h2 := hrb (h + h') h''
        have h3 := hrb h (h' + h'')
        have h4 := hrb h' h''
        rw [hz]
        rw [abs_le] at h1 h2 h3 h4
        rw [abs_lt]
        constructor <;> linarith
      have hn0 : n = 0 := by
        rw [← hn, zsmul_eq_mul, mul_one] at hzb
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hzb)
      rw [hn0, zero_smul] at hn
      linarith
  set b : V → ℝ := fun h => 𝔼 h'', r h h'' with hbdef
  have hcob : ∀ h h', r h h' = b h + b h' - b (h + h') := fun h h' => by
    have havg : 𝔼 h'', (r h h' + r (h + h') h'') = 𝔼 h'', (r h (h' + h'') + r h' h'') :=
      expect_congr rfl fun h'' _ => hcoc h h' h''
    have hshift : 𝔼 h'', r h (h' + h'') = b h := by
      rw [show (fun h'' => r h (h' + h'')) = fun h'' => r h (h'' + h') from
        funext fun h'' => by rw [add_comm]]
      exact expect_add_right (r h) h'
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, hshift] at havg
    have e1 : 𝔼 h'', r (h + h') h'' = b (h + h') := rfl
    have e2 : 𝔼 h'', r h' h'' = b h' := rfl
    rw [e1, e2] at havg
    linarith
  have hbb : ∀ h, |b h| ≤ 3 * β / 4 := fun h => by
    rw [abs_le]
    constructor
    · calc -(3 * β / 4) = 𝔼 _h'' : V, -(3 * β / 4) := (Fintype.expect_const _).symm
        _ ≤ b h := expect_le_expect fun h'' _ => (abs_le.1 (hrb h h'')).1
    · calc b h ≤ 𝔼 _h'' : V, (3 * β / 4) := expect_le_expect fun h'' _ => (abs_le.1 (hrb h h'')).2
        _ = 3 * β / 4 := Fintype.expect_const _
  set S : V → V → UnitAddCircle := fun h x => R h x + (b h : UnitAddCircle) with hSdef
  have hSexact : ∀ h h' x, S (h + h') x = S h' (x + h) + S h x := fun h h' x => by
    have E : c h h' x = ((b h + b h' - b (h + h') : ℝ) : UnitAddCircle) := by
      rw [hconst, ← hr, hcob]
    rw [← sub_eq_zero]
    have e : S (h + h') x - (S h' (x + h) + S h x) =
        c h h' x - ((b h + b h' - b (h + h') : ℝ) : UnitAddCircle) := by
      simp only [hSdef, hcdef, AddCircle.coe_sub, AddCircle.coe_add]
      abel
    rw [e, E, sub_self]
  set φ : V → UnitAddCircle := fun x => S x 0 with hφdef
  have hφ : ∀ h y, S h y = φ (y + h) - φ y := fun h y => by
    have := hSexact y h 0
    rw [zero_add] at this
    simp only [hφdef]
    rw [this]
    abel
  have hφpoly : IsNonclassicalPoly (d + 1) φ := by
    refine (isNonclassicalPoly_succ_iff φ).2 fun h => ?_
    have e : fwdDiff h φ = fun y => R h y + (b h : UnitAddCircle) := by
      funext y
      rw [fwdDiff, ← hφ h y]
    rw [e]
    exact (hR h).add (isNonclassicalPoly_const d _)
  have hSapp : ∀ h, 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (S h x) : ℂ) * v x‖ ≤ 7 * β :=
    fun h => by
      have hb1 : ‖(AddCircle.toCircle (b h : UnitAddCircle) : ℂ) - 1‖ ≤ 6 * β := by
        refine (norm_toCircle_coe_sub_one_le (b h)).trans ?_
        have := hbb h
        nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg (b h)]
      have hpt : ∀ x, ‖v (x + h) - (AddCircle.toCircle (S h x) : ℂ) * v x‖ ≤
          ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ + 6 * β := fun x => by
        have e : v (x + h) - (AddCircle.toCircle (S h x) : ℂ) * v x =
            (v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x) +
            -((AddCircle.toCircle (R h x) : ℂ) * v x *
              ((AddCircle.toCircle (b h : UnitAddCircle) : ℂ) - 1)) := by
          simp only [hSdef, AddCircle.toCircle_add, Circle.coe_mul]
          ring
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_neg, norm_mul, norm_toCircle_mul, hv x, one_mul]
        exact hb1
      calc 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (S h x) : ℂ) * v x‖
          ≤ 𝔼 x, (‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ + 6 * β) :=
            expect_le_expect fun x _ => hpt x
        _ = 𝔼 x, ‖v (x + h) - (AddCircle.toCircle (R h x) : ℂ) * v x‖ + 6 * β := by
            rw [expect_add_distrib, Fintype.expect_const]
        _ ≤ 7 * β := by linarith [happ h]
  set w : V → ℂ := fun x => v x * (AddCircle.toCircle (-φ x) : ℂ) with hwdef
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => by
    rw [hwdef, norm_mul, hv x, norm_toCircle, one_mul]
  have hwshift : ∀ h, 𝔼 x, ‖w (x + h) - w x‖ ≤ 7 * β := fun h => by
    refine le_trans (le_of_eq (expect_congr rfl fun x _ => ?_)) (hSapp h)
    have e : w (x + h) - w x = (AddCircle.toCircle (-φ (x + h)) : ℂ) *
        (v (x + h) - (AddCircle.toCircle (S h x) : ℂ) * v x) := by
      rw [hφ h x]
      simp only [hwdef]
      rw [mul_sub, ← mul_assoc, ← Circle.coe_mul, ← AddCircle.toCircle_add]
      rw [show -φ (x + h) + (φ (x + h) - φ x) = -φ x by abel]
      ring
    rw [e, norm_toCircle_mul]
  obtain ⟨θ, hθ⟩ := exists_expect_norm_sub_toCircle_le fun x => (hw1 x).le
  have hc := one_sub_norm_expect_le hw1 hwshift
  refine ⟨fun x => φ x + θ, hφpoly.add (isNonclassicalPoly_const (d + 1) θ), ?_⟩
  refine le_trans (le_of_eq (expect_congr rfl fun x _ => ?_)) (hθ.trans ?_)
  · have e : v x - (AddCircle.toCircle (φ x + θ) : ℂ) =
        (AddCircle.toCircle (φ x) : ℂ) * (w x - (AddCircle.toCircle θ : ℂ)) := by
      simp only [hwdef]
      rw [mul_sub, ← mul_assoc, mul_comm (AddCircle.toCircle (φ x) : ℂ) (v x), mul_assoc,
        ← Circle.coe_mul, ← AddCircle.toCircle_add, add_neg_cancel, AddCircle.toCircle_zero,
        Circle.coe_one, mul_one, AddCircle.toCircle_add, Circle.coe_mul]
    rw [e, norm_toCircle_mul]
  · gcongr

end B0182
