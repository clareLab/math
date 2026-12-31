module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

open Topology Filter

theorem norm_add_le_one {a b : ℚ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  simpa using Padic.norm_p (p := 2)

theorem norm_two_mul_le {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) : ‖2 * a‖ ≤ 1 := by
  rw [norm_mul, norm_two]
  nlinarith [norm_nonneg a]

theorem coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.coe_natCast]
  norm_num

theorem exists_padicInt {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) : ∃ x : ℤ_[2], (x : ℚ_[2]) = a :=
  ⟨⟨a, ha⟩, rfl⟩

theorem reduction_of_padicInt (x : ℤ_[2]) :
    reduction 1 (x : ℚ_[2]) = PadicInt.toZModPow 1 x := by
  unfold reduction
  have h : ‖(x : ℚ_[2])‖ ≤ 1 := x.norm_le_one
  rw [dite_eq_left h]
  rfl

theorem reduction_add {a b : ℚ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    reduction 1 (a + b) = reduction 1 a + reduction 1 b := by
  obtain ⟨x, rfl⟩ := exists_padicInt ha
  obtain ⟨y, rfl⟩ := exists_padicInt hb
  rw [← PadicInt.coe_add, reduction_of_padicInt, reduction_of_padicInt, reduction_of_padicInt,
    map_add]

theorem reduction_two_mul {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) : reduction 1 (2 * a) = 0 := by
  rw [two_mul, reduction_add ha ha]
  generalize reduction 1 a = t
  revert t
  decide

theorem reduction_zero : reduction 1 0 = 0 := by
  have h := reduction_two_mul (a := 0) (by simp)
  rwa [mul_zero] at h

theorem reduction_eq {a b : ℚ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : reduction 1 a = reduction 1 b) : ∃ t : ℚ_[2], ‖t‖ ≤ 1 ∧ a - b = 2 * t := by
  obtain ⟨x, rfl⟩ := exists_padicInt ha
  obtain ⟨y, rfl⟩ := exists_padicInt hb
  rw [reduction_of_padicInt, reduction_of_padicInt, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨t, t.norm_le_one, ?_⟩
  rw [← PadicInt.coe_sub, ht, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, pow_one]
  norm_num

theorem reduction_eq_of_near {a b : ℚ_[2]} (ha : ‖a‖ ≤ 1) (h : ‖b - a‖ < 1) :
    ‖b‖ ≤ 1 ∧ reduction 1 b = reduction 1 a := by
  have half : ‖b - a‖ ≤ 2⁻¹ := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (p := 2) (b - a) (-1)).mpr
      (by simpa using h)
    simpa using this
  have ht : ‖(b - a) / 2‖ ≤ 1 := by
    rw [norm_div, norm_two]
    have : (0 : ℝ) < 2⁻¹ := by norm_num
    rw [div_le_one this]
    exact half
  have eb : b = a + 2 * ((b - a) / 2) := by ring
  have hb : ‖b‖ ≤ 1 := by
    rw [eb]
    exact norm_add_le_one ha (norm_two_mul_le ht)
  refine ⟨hb, ?_⟩
  rw [eb, reduction_add ha (norm_two_mul_le ht), reduction_two_mul ht, add_zero]

theorem norm_natCast_le_one (m : ℕ) : ‖(m : ℚ_[2])‖ ≤ 1 := by
  have h := (m : ℤ_[2]).norm_le_one
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at h

theorem reduction_val (y : ZMod (2 ^ 1)) : reduction 1 (y.val : ℚ_[2]) = y := by
  rw [← PadicInt.coe_natCast, reduction_of_padicInt, map_natCast, ZMod.natCast_zmod_val]

variable {n : ℕ}

@[expose] noncomputable def reduceVector (x : Fin n → ℚ_[2]) : Fin n → ZMod (2 ^ 1) :=
  fun i => reduction 1 (x i)

@[expose] noncomputable def liftVector (y : Fin n → ZMod (2 ^ 1)) : Fin n → ℚ_[2] :=
  fun i => ((y i).val : ℚ_[2])

theorem reduceVector_apply (x : Fin n → ℚ_[2]) (i : Fin n) :
    reduceVector x i = reduction 1 (x i) := rfl

theorem liftVector_apply (y : Fin n → ZMod (2 ^ 1)) (i : Fin n) :
    liftVector y i = ((y i).val : ℚ_[2]) := rfl

theorem liftVector_integral (y : Fin n → ZMod (2 ^ 1)) (i : Fin n) : ‖liftVector y i‖ ≤ 1 :=
  norm_natCast_le_one _

theorem reduceVector_liftVector (y : Fin n → ZMod (2 ^ 1)) : reduceVector (liftVector y) = y :=
  funext fun i => reduction_val (y i)

theorem reduceVector_add {x y : Fin n → ℚ_[2]} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    reduceVector (x + y) = reduceVector x + reduceVector y :=
  funext fun i => reduction_add (hx i) (hy i)

theorem reduceVector_two_smul {x : Fin n → ℚ_[2]} (hx : ∀ i, ‖x i‖ ≤ 1) :
    reduceVector ((2 : ℚ_[2]) • x) = 0 :=
  funext fun i => reduction_two_mul (hx i)

theorem reduceVector_zero : reduceVector (0 : Fin n → ℚ_[2]) = 0 :=
  funext fun _ => reduction_zero

theorem reduceVector_eq {x y : Fin n → ℚ_[2]} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : reduceVector x = reduceVector y) :
    ∃ t : Fin n → ℚ_[2], (∀ i, ‖t i‖ ≤ 1) ∧ x - y = (2 : ℚ_[2]) • t := by
  choose t ht e using fun i => reduction_eq (hx i) (hy i) (congrFun h i)
  exact ⟨t, ht, funext e⟩

theorem reduceVector_eventually {x : Fin n → ℚ_[2]} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, (∀ i, ‖y i‖ ≤ 1) ∧ reduceVector y = reduceVector x := by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  have near (i : Fin n) : ‖y i - x i‖ < 1 :=
    lt_of_le_of_lt (norm_le_pi_norm (y - x) i) (by simpa [dist_eq_norm] using hy)
  exact ⟨fun i => (reduction_eq_of_near (hx i) (near i)).1,
    funext fun i => (reduction_eq_of_near (hx i) (near i)).2⟩

theorem reduceVector_isLocallyConstant {X : Type} [TopologicalSpace X] {f : X → Fin n → ℚ_[2]}
    (hf : Continuous f) (hi : ∀ t i, ‖f t i‖ ≤ 1) : IsLocallyConstant (reduceVector ∘ f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  filter_upwards [Filter.Tendsto.eventually hf.continuousAt (reduceVector_eventually (hi t))]
    with s hs
  exact hs.2

end B0198.RamifiedCharacters
