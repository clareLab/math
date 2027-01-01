module

public import B0199.Moment.Arith.LocalCocycles
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

def padicResidue (x : ℚ_[p]) : ZMod p :=
  if h : ‖x‖ ≤ 1 then PadicInt.toZMod ⟨x, h⟩ else 0

theorem padicResidue_of_norm_le {x : ℚ_[p]} (h : ‖x‖ ≤ 1) :
    padicResidue x = PadicInt.toZMod ⟨x, h⟩ := by
  unfold padicResidue
  split_ifs
  rfl

theorem norm_add_le_one {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

theorem norm_mul_le_one {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

theorem norm_natCast_le_one' (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

theorem padicResidue_add {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    padicResidue (x + y) = padicResidue x + padicResidue y := by
  rw [padicResidue_of_norm_le hx, padicResidue_of_norm_le hy,
    padicResidue_of_norm_le (norm_add_le_one hx hy)]
  exact map_add PadicInt.toZMod (⟨x, hx⟩ : ℤ_[p]) ⟨y, hy⟩

theorem padicResidue_mul {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    padicResidue (x * y) = padicResidue x * padicResidue y := by
  rw [padicResidue_of_norm_le hx, padicResidue_of_norm_le hy,
    padicResidue_of_norm_le (norm_mul_le_one hx hy)]
  exact map_mul PadicInt.toZMod (⟨x, hx⟩ : ℤ_[p]) ⟨y, hy⟩

theorem padicResidue_natCast (n : ℕ) : padicResidue (n : ℚ_[p]) = n := by
  rw [padicResidue_of_norm_le (norm_natCast_le_one' n)]
  exact map_natCast PadicInt.toZMod n

theorem padicResidue_zero : padicResidue (0 : ℚ_[p]) = 0 := by
  simpa using padicResidue_natCast (p := p) 0

theorem padicResidue_one : padicResidue (1 : ℚ_[p]) = 1 := by
  simpa using padicResidue_natCast (p := p) 1

theorem padicResidue_eq_zero_iff {x : ℚ_[p]} (h : ‖x‖ ≤ 1) :
    padicResidue x = 0 ↔ ‖x‖ < 1 := by
  rw [padicResidue_of_norm_le h]
  refine (RingHom.mem_ker (f := (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    (r := (⟨x, h⟩ : ℤ_[p]))).symm.trans ?_
  refine (SetLike.ext_iff.mp PadicInt.ker_toZMod _).trans ?_
  exact (IsLocalRing.mem_maximalIdeal (R := ℤ_[p]) (⟨x, h⟩ : ℤ_[p])).trans PadicInt.mem_nonunits

theorem padicResidue_eq_of_norm_sub_lt {x y : ℚ_[p]} (h : ‖y - x‖ < 1) :
    padicResidue y = padicResidue x := by
  by_cases hx : ‖x‖ ≤ 1
  · have hy : ‖y‖ ≤ 1 := by
      have e : y = x + (y - x) := by ring
      rw [e]
      exact norm_add_le_one hx h.le
    have e : y = x + (y - x) := by ring
    rw [e, padicResidue_add hx h.le, (padicResidue_eq_zero_iff h.le).mpr h, add_zero]
  · have hy : ¬ ‖y‖ ≤ 1 := by
      intro hy
      apply hx
      have e : x = y + -(y - x) := by ring
      rw [e]
      exact norm_add_le_one hy (by rw [norm_neg]; exact h.le)
    simp [padicResidue, hx, hy]

theorem isLocallyConstant_padicResidue : IsLocallyConstant (padicResidue (p := p)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact padicResidue_eq_of_norm_sub_lt hy

theorem exists_norm_max {X : Type} (v : X → ℚ_[p]) (hv : v ≠ 0) (hb : ∃ B, ∀ x, ‖v x‖ ≤ B) :
    ∃ x₁, v x₁ ≠ 0 ∧ ∀ x, ‖v x‖ ≤ ‖v x₁‖ := by
  obtain ⟨B, hB⟩ := hb
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hp1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  obtain ⟨k, ⟨x₁, hx₁, hk⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ x, v x ≠ 0 ∧ -(v x).valuation = z)
    ⟨n, fun z ⟨x, hx, hz⟩ => by
      have h1 := (hB x).trans_lt hn
      rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_natCast, zpow_lt_zpow_iff_right₀ hp1] at h1
      omega⟩
    ⟨_, x₀, hx₀, rfl⟩
  refine ⟨x₁, hx₁, fun x => ?_⟩
  by_cases hx : v x = 0
  · rw [hx, norm_zero]
    exact norm_nonneg _
  · rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hx₁]
    exact zpow_le_zpow_right₀ hp1.le (hk ▸ hmax _ ⟨x, hx, rfl⟩)

theorem exists_residues {X : Type} :
    ∀ (r : ℕ) (u : Fin r → X → ℚ_[p]), LinearIndependent ℚ_[p] u →
      (∀ i, ∃ B, ∀ x, ‖u i x‖ ≤ B) →
      ∃ s : Finset (X → ZMod p), s.card = p ^ r ∧ ∀ w ∈ s,
        ∃ f ∈ Submodule.span ℚ_[p] (Set.range u), (∀ x, ‖f x‖ ≤ 1) ∧
          (fun x => padicResidue (f x)) = w := by
  intro r
  induction r with
  | zero =>
    intro u _ _
    refine ⟨{0}, by simp, fun w hw => ⟨0, Submodule.zero_mem _, fun x => by simp, ?_⟩⟩
    rw [Finset.mem_singleton.mp hw]
    funext x
    exact padicResidue_zero
  | succ r ih =>
    intro u hu hb
    have hbspan : ∀ f ∈ Submodule.span ℚ_[p] (Set.range u), ∃ B, ∀ x, ‖f x‖ ≤ B := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        exact hb i
      | zero => exact ⟨0, fun x => by simp⟩
      | add f g _ _ hf hg =>
        obtain ⟨B₁, h₁⟩ := hf
        obtain ⟨B₂, h₂⟩ := hg
        exact ⟨B₁ + B₂, fun x => (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩
      | smul c f _ hf =>
        obtain ⟨B₁, h₁⟩ := hf
        refine ⟨‖c‖ * B₁, fun x => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg c)
    set v := u 0 with hvdef
    have hv : v ≠ 0 := hu.ne_zero 0
    obtain ⟨x₁, hx₁, hmax⟩ := exists_norm_max v hv (hb 0)
    set w₁ : X → ℚ_[p] := (v x₁)⁻¹ • v with hw₁
    have hw₁x : w₁ x₁ = 1 := by
      rw [hw₁, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx₁]
    have hw₁b : ∀ x, ‖w₁ x‖ ≤ 1 := by
      intro x
      rw [hw₁, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hx₁), mul_one]
      exact hmax x
    have hw₁s : w₁ ∈ Submodule.span ℚ_[p] (Set.range u) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    let u' : Fin r → X → ℚ_[p] := fun i => u i.succ - (u i.succ x₁) • w₁
    have hu'x : ∀ i, u' i x₁ = 0 := by
      intro i
      simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw₁x, mul_one, sub_self]
    have hu's : Submodule.span ℚ_[p] (Set.range u') ≤ Submodule.span ℚ_[p] (Set.range u) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ hw₁s)
    have hu' : LinearIndependent ℚ_[p] u' := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hG := Fintype.linearIndependent_iff.mp hu
        (Fin.cases (-(∑ i, g i * u i.succ x₁) * (v x₁)⁻¹) g) (by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ]
          rw [← hg]
          simp only [u', smul_sub, Finset.sum_sub_distrib, hw₁, smul_smul]
          rw [← Finset.sum_smul, ← hvdef]
          have e : ∑ i, g i * (u i.succ x₁ * (v x₁)⁻¹) =
              (∑ i, g i * u i.succ x₁) * (v x₁)⁻¹ := by
            rw [Finset.sum_mul]
            simp only [mul_assoc]
          rw [e, neg_mul, neg_smul]
          abel)
      intro i
      simpa using hG i.succ
    obtain ⟨s', hs'card, hs'⟩ :=
      ih u' hu' fun i => hbspan _ (hu's (Submodule.subset_span ⟨i, rfl⟩))
    have hvan : ∀ f ∈ Submodule.span ℚ_[p] (Set.range u'), f x₁ = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        exact hu'x i
      | zero => rfl
      | add f g _ _ hf hg => simp [hf, hg]
      | smul c f _ hf => simp [hf]
    have hs'0 : ∀ w ∈ s', w x₁ = 0 := by
      intro w hw
      obtain ⟨f, hf, -, rfl⟩ := hs' w hw
      show padicResidue (f x₁) = 0
      rw [hvan f hf]
      exact padicResidue_zero
    set r₁ : X → ZMod p := fun x => padicResidue (w₁ x) with hr₁
    have hr₁x : r₁ x₁ = 1 := by
      simp only [hr₁, hw₁x]
      exact padicResidue_one
    let φ : ZMod p × (X → ZMod p) → (X → ZMod p) := fun aw => aw.1 • r₁ + aw.2
    refine ⟨(Finset.univ ×ˢ s').image φ, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, ZMod.card,
        hs'card, pow_succ, mul_comm]
      rintro ⟨a, w⟩ haw ⟨a', w'⟩ haw' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.mem_coe] at haw haw'
      have hx := congrFun he x₁
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₁x, mul_one, hs'0 w haw,
        hs'0 w' haw', add_zero] at hx
      subst hx
      have hw : w = w' := by
        simpa [φ] using he
      rw [hw]
    · intro w hw
      obtain ⟨⟨a, w'⟩, haw, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨-, hw'⟩ := Finset.mem_product.mp haw
      obtain ⟨f, hf, hfb, rfl⟩ := hs' w' hw'
      refine ⟨(a.val : ℚ_[p]) • w₁ + f, Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁s)
        (hu's hf), fun x => ?_, ?_⟩
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine norm_add_le_one ?_ (hfb x)
        exact norm_mul_le_one (norm_natCast_le_one' _) (hw₁b x)
      · funext x
        simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₁]
        have ha : ‖(a.val : ℚ_[p]) * w₁ x‖ ≤ 1 := by
          exact norm_mul_le_one (norm_natCast_le_one' _) (hw₁b x)
        rw [padicResidue_add ha (hfb x), padicResidue_mul (norm_natCast_le_one' _) (hw₁b x),
          padicResidue_natCast, ZMod.natCast_zmod_val]

end B0199.Moment.Arith
