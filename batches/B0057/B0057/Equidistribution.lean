module

public import B0057.Configuration

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators Classical

theorem expect_comp_eq_sum_law {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (g : β → ℂ) :
    𝔼 x, g (f x) = ∑ b, ((𝔼 x, if f x = b then (1 : ℝ) else 0 : ℝ) : ℂ) * g b := by
  simp only [Complex.ofReal_expect]
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (mem_univ _) h

namespace AffineInvariantFamily

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]
  (R : AffineInvariantFamily q E)

def pattern {M n s : ℕ} (h : Fin M → Fin n → ZMod q) (V : (Fin n → ZMod q) → E)
    (c : Fin (s + 1) → Fin n → ZMod q) : Finset (Fin s) → (Fin M → ZMod q) → E :=
  fun S => restriction h V (c 0 + ∑ i ∈ S, c i.succ)

def cubePattern {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (κ : CubeParameter (R.filtration M) s) : Finset (Fin s) → (Fin M → ZMod q) → E :=
  fun S => ρ + ((cubeVertex (fun I => (κ I : R.derivSubgroup M 1)) S : R.derivSubgroup M 1) :
    (Fin M → ZMod q) → E)

omit [NeZero q] [Fintype E] in
theorem pattern_eq_cubePattern {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V : R.carrier n) :
    pattern h (V : (Fin n → ZMod q) → E) c =
      R.cubePattern (restriction h (V : (Fin n → ZMod q) → E) 0) (R.mobiusHom h c V) := by
  funext S
  rw [pattern, restriction_vertex, cubePattern, cubeVertex]
  congr 1
  exact (map_sum (R.derivSubgroup M 1).subtype
    (fun I => (R.mobiusHom h c V I : R.derivSubgroup M 1)) S.powerset).symm

noncomputable def patternLaw {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (π : Finset (Fin s) → (Fin M → ZMod q) → E) : ℝ :=
  𝔼 c : Fin (s + 1) → Fin n → ZMod q, if pattern h V c = π then 1 else 0

noncomputable def cubeLaw {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (π : Finset (Fin s) → (Fin M → ZMod q) → E) : ℝ :=
  𝔼 κ : CubeParameter (R.filtration M) s, if R.cubePattern ρ κ = π then 1 else 0

theorem cubeLaw_nonneg {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (π : Finset (Fin s) → (Fin M → ZMod q) → E) : 0 ≤ R.cubeLaw ρ π :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem cubeLaw_le_one {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (π : Finset (Fin s) → (Fin M → ZMod q) → E) : R.cubeLaw ρ π ≤ 1 := by
  calc R.cubeLaw ρ π ≤ 𝔼 _κ : CubeParameter (R.filtration M) s, (1 : ℝ) :=
        Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const _

noncomputable def centeredIndicator {M s : ℕ} (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (ρ : (Fin M → ZMod q) → E) (κ : CubeParameter (R.filtration M) s) : ℝ :=
  (if R.cubePattern ρ κ = π then 1 else 0) - R.cubeLaw ρ π

theorem abs_centeredIndicator_le {M s : ℕ} (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (ρ : (Fin M → ZMod q) → E) (κ : CubeParameter (R.filtration M) s) :
    |R.centeredIndicator π ρ κ| ≤ 1 := by
  have h0 := R.cubeLaw_nonneg ρ π
  have h1 := R.cubeLaw_le_one ρ π
  rw [centeredIndicator, abs_le]
  split_ifs <;> constructor <;> linarith

theorem expect_centeredIndicator {M s : ℕ} (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (ρ : (Fin M → ZMod q) → E) :
    𝔼 κ : CubeParameter (R.filtration M) s, R.centeredIndicator π ρ κ = 0 := by
  simp only [centeredIndicator]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, cubeLaw, sub_self]

theorem expect_mul_centeredIndicator {M s : ℕ} (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    𝔼 T : R.carrier M × CubeParameter (R.filtration M) s × CubeParameter (R.filtration M) s,
      R.centeredIndicator π T.1 T.2.1 * R.centeredIndicator π T.1 T.2.2 = 0 := by
  rw [expect_prod_type]
  refine (Finset.expect_congr rfl fun ρ _ => ?_).trans (Finset.expect_const_zero _)
  rw [expect_prod_type]
  dsimp only
  rw [← Finset.expect_mul_expect, R.expect_centeredIndicator, zero_mul]

omit [NeZero q] [Fintype E] in
theorem cubeMap_apply {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c c' : Fin (s + 1) → Fin n → ZMod q) (V : R.carrier n) :
    R.cubeMap h c c' V = (R.restrictionHom h V, R.mobiusHom h c V, R.mobiusHom h c' V) := rfl

theorem indicator_pattern_sub_eq {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (V : R.carrier n) :
    (if pattern h (V : (Fin n → ZMod q) → E) c = π then (1 : ℝ) else 0) -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π =
      R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) := by
  rw [centeredIndicator, pattern_eq_cubePattern]
  rfl

theorem expect_mul_indicator_eq_zero {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c c' : Fin (s + 1) → Fin n → ZMod q) (π : Finset (Fin s) → (Fin M → ZMod q) → E)
    (hL : HasLeftInverse (Fin.append h (Fin.append c c'))) :
    𝔼 V : R.carrier n, R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) *
      R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c' V) = 0 := by
  have := expect_comp_surjective (A := R.carrier n)
    (B := R.carrier M × CubeParameter (R.filtration M) s × CubeParameter (R.filtration M) s)
    (R.cubeMap h c c') (R.cubeMap_surjective h c c' hL)
    (fun T => R.centeredIndicator π T.1 T.2.1 * R.centeredIndicator π T.1 T.2.2)
  simp only [cubeMap_apply] at this
  exact this.trans (R.expect_mul_centeredIndicator π)

theorem expect_sq_patternLaw_sub_le {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (π : Finset (Fin s) → (Fin M → ZMod q) → E) :
    𝔼 V : R.carrier n, (patternLaw h (V : (Fin n → ZMod q) → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2 ≤
      𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 := by
  have hsq : ∀ V : R.carrier n, (patternLaw h (V : (Fin n → ZMod q) → E) π -
      R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2 =
        𝔼 c, 𝔼 c', R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) *
          R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c' V) := by
    intro V
    have e : patternLaw h (V : (Fin n → ZMod q) → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π =
          𝔼 c, R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) := by
      simp only [← R.indicator_pattern_sub_eq]
      rw [Finset.expect_sub_distrib, Fintype.expect_const, patternLaw]
    rw [e, sq, Finset.expect_mul_expect]
  simp only [hsq]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun c _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun c' _ => ?_
  by_cases hL : HasLeftInverse (Fin.append h (Fin.append c c'))
  · simp only [hL, ↓reduceIte]
    exact (R.expect_mul_indicator_eq_zero h c c' π hL).le
  · simp only [hL, ↓reduceIte]
    refine (Finset.expect_le_expect fun V _ => ?_).trans (Fintype.expect_const (1 : ℝ)).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (R.abs_centeredIndicator_le _ _ _) (R.abs_centeredIndicator_le _ _ _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem expect_append_eq {α : Type*} [Fintype α] [DecidableEq α] {m k : ℕ}
    (F : (Fin (m + k) → α) → ℝ) :
    𝔼 a : Fin m → α, 𝔼 b : Fin k → α, F (Fin.append a b) = 𝔼 u : Fin (m + k) → α, F u := by
  rw [← expect_prod_type (fun z : (Fin m → α) × (Fin k → α) => F (Fin.append z.1 z.2))]
  exact Fintype.expect_equiv (Fin.appendEquiv m k) _ _ fun _ => rfl

theorem exists_sum_abs_patternLaw_sub_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ V : R.carrier n,
      (1 - (Fintype.card (Finset (Fin s) → (Fin M → ZMod q) → E) : ℝ) ^ 2 *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2) *
        Fintype.card (Fin M → Fin n → ZMod q) ≤
      (univ.filter fun h : Fin M → Fin n → ZMod q =>
        ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : _ → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π| ≤ τ).card := by
  set N : ℝ := (Fintype.card (Finset (Fin s) → (Fin M → ZMod q) → E) : ℝ) with hN
  set r := M + (s + 1 + (s + 1)) with hr
  set β : ℝ := (r : ℕ) * (p : ℝ) ^ r / p ^ n with hβ
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Z : R.carrier n → (Fin M → Fin n → ZMod q) → ℝ := fun V h =>
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
    (patternLaw h (V : _ → E) π - R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2
    with hZ
  have hA : ∀ h : Fin M → Fin n → ZMod q, 𝔼 V, Z V h ≤ N *
      𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 := by
    intro h
    rw [hZ, Finset.expect_sum_comm]
    calc ∑ π, 𝔼 V : R.carrier n, (patternLaw h (V : _ → E) π -
          R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2
        ≤ ∑ _π : Finset (Fin s) → (Fin M → ZMod q) → E,
          𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
            if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 :=
          sum_le_sum fun π _ => R.expect_sq_patternLaw_sub_le h π
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hB : 𝔼 h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
      𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) ≤ β := by
    have e1 : ∀ h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
        𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) =
        𝔼 u : Fin (s + 1 + (s + 1)) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1) := fun h =>
      expect_append_eq (fun u => if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1)
    simp only [e1]
    rw [expect_append_eq (fun u => if HasLeftInverse u then (0 : ℝ) else 1)]
    exact expect_not_hasLeftInverse_le hq he
  have hC : 𝔼 V, 𝔼 h, Z V h ≤ N * β := by
    rw [Finset.expect_comm]
    calc 𝔼 h, 𝔼 V, Z V h ≤ 𝔼 h : Fin M → Fin n → ZMod q, N *
          𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
            (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) :=
          Finset.expect_le_expect fun h _ => hA h
      _ ≤ N * β := by
          rw [← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left hB hN0
  obtain ⟨V, -, hV⟩ := Finset.exists_le_of_expect_le_expect (s := univ)
    (f := fun _ => N * β) (g := fun V => 𝔼 h, Z V h) univ_nonempty
    (by rw [Finset.expect_const univ_nonempty]; exact hC)
  refine ⟨V, ?_⟩
  set D : (Fin M → Fin n → ZMod q) → ℝ := fun h =>
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : _ → E) π -
    R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π| with hD
  have hDZ : ∀ h, D h ^ 2 ≤ N * Z V h := by
    intro h
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Finset (Fin s) →
      (Fin M → ZMod q) → E))) (f := fun π => |patternLaw h (V : _ → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π|)
    simp only [sq_abs, card_univ] at this
    exact this
  have hZ0 : ∀ h, 0 ≤ Z V h := fun h => sum_nonneg fun π _ => sq_nonneg _
  set H := Fintype.card (Fin M → Fin n → ZMod q) with hH
  have hH0 : (0 : ℝ) < H := by exact_mod_cast Fintype.card_pos
  have hsumZ : ∑ h, Z V h ≤ H * (N * β) := by
    have := hV
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hH0] at this
    linarith
  have hbad : τ ^ 2 * (univ.filter fun h => ¬ D h ≤ τ).card ≤ N * (H * (N * β)) := by
    calc τ ^ 2 * (univ.filter fun h => ¬ D h ≤ τ).card
        = ∑ h ∈ univ.filter (fun h => ¬ D h ≤ τ), τ ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ univ.filter (fun h => ¬ D h ≤ τ), N * Z V h := by
          refine sum_le_sum fun h hh => ?_
          have h1 : τ < D h := lt_of_not_ge (mem_filter.1 hh).2
          have h2 : τ ^ 2 ≤ D h ^ 2 := by nlinarith
          exact h2.trans (hDZ h)
      _ ≤ ∑ h, N * Z V h :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun h _ _ => mul_nonneg hN0 (hZ0 h))
      _ = N * ∑ h, Z V h := (mul_sum _ _ _).symm
      _ ≤ N * (H * (N * β)) := mul_le_mul_of_nonneg_left hsumZ hN0
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin M → Fin n → ZMod q)))
    (fun h => D h ≤ τ)
  rw [card_univ] at hsplit
  have hsplit' : ((univ.filter fun h => D h ≤ τ).card : ℝ) =
      H - (univ.filter fun h => ¬ D h ≤ τ).card := by
    have h2 : ((univ.filter fun h => D h ≤ τ).card : ℝ) +
        (univ.filter fun h => ¬ D h ≤ τ).card = H := by
      rw [hH]
      exact_mod_cast hsplit
    linarith
  rw [hsplit']
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hb : ((univ.filter fun h => ¬ D h ≤ τ).card : ℝ) ≤ N * (H * (N * β)) / τ ^ 2 := by
    rw [le_div_iff₀ hτ2]
    linarith
  calc (1 - N ^ 2 * β / τ ^ 2) * H = H - N * (H * (N * β)) / τ ^ 2 := by ring
    _ ≤ _ := by linarith

end AffineInvariantFamily

end B0057
