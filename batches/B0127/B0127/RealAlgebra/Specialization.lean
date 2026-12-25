module

public import B0127.RealAlgebra.SignChange
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

namespace B0127

open Polynomial Filter Topology

theorem isAlgebraic_adjoin_of_isAlgebraic {S : Set ℝ} {a : ℝ}
    (h : IsAlgebraic (Algebra.adjoin ℚ S) a) : IsAlgebraic (IntermediateField.adjoin ℚ S) a := by
  obtain ⟨p, hp0, hp⟩ := h
  let φ : Algebra.adjoin ℚ S →+* IntermediateField.adjoin ℚ S :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ S)).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective _
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hp

theorem exists_algebraicIndependent_isAlgebraic {ι : Type*} (x : ι → ℝ) [Finite ι] :
    ∃ u : Set ℝ, u.Finite ∧ AlgebraicIndependent ℚ ((↑) : u → ℝ) ∧
      ∀ k, IsAlgebraic (IntermediateField.adjoin ℚ u) (x k) := by
  have h0 : AlgebraicIndepOn ℚ id (∅ : Set ℝ) :=
    (algebraicIndependent_empty_iff ℚ ℝ).mpr (algebraMap ℚ ℝ).injective
  obtain ⟨u, -, hmax⟩ := exists_maximal_algebraicIndependent (R := ℚ) ∅ (Set.range x)
    (Set.empty_subset _) h0
  refine ⟨u, (Set.finite_range x).subset hmax.prop.2, hmax.prop.1, fun k => ?_⟩
  by_cases hk : x k ∈ u
  · exact isAlgebraic_algebraMap
      (⟨x k, IntermediateField.subset_adjoin ℚ u hk⟩ : IntermediateField.adjoin ℚ u)
  · have hnot : ¬ AlgebraicIndepOn ℚ id (insert (x k) u) := fun hi =>
      hk (hmax.mem_of_prop_insert ⟨hi, Set.insert_subset (Set.mem_range_self k) hmax.prop.2⟩)
    rw [AlgebraicIndepOn.insert_iff hk] at hnot
    have ha : IsAlgebraic (Algebra.adjoin ℚ (id '' u)) (id (x k)) := by
      by_contra hc
      exact hnot ⟨hmax.prop.1, hc⟩
    rw [Set.image_id] at ha
    exact isAlgebraic_adjoin_of_isAlgebraic ha

theorem exists_primitive_polynomials {ι : Type*} [Finite ι] (L : IntermediateField ℚ ℝ)
    (x : ι → ℝ) (hx : ∀ k, IsAlgebraic L (x k)) :
    ∃ θ : ℝ, IsAlgebraic L θ ∧ ∀ k, ∃ P : L[X], aeval θ P = x k := by
  let K := IntermediateField.adjoin L (Set.range x)
  have hint : ∀ y ∈ Set.range x, IsIntegral L y := by
    rintro _ ⟨k, rfl⟩
    exact (hx k).isIntegral
  have : FiniteDimensional L K := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have hθK : IntermediateField.adjoin L {(α : ℝ)} = K := by
    have h1 := IntermediateField.adjoin_map L {α} K.val
    rw [hα, Set.image_singleton] at h1
    have h2 : IntermediateField.adjoin L {(α : ℝ)} = (⊤ : IntermediateField L K).map K.val :=
      h1.symm
    rw [h2]
    ext y
    rw [IntermediateField.mem_map]
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, trivial, rfl⟩⟩
  have hθ : IsAlgebraic L (α : ℝ) :=
    (IntermediateField.isAlgebraic_iff).mp (Algebra.IsAlgebraic.isAlgebraic α)
  refine ⟨α, hθ, fun k => ?_⟩
  have hk : x k ∈ (IntermediateField.adjoin L {(α : ℝ)}).toSubalgebra := by
    show x k ∈ IntermediateField.adjoin L {(α : ℝ)}
    rw [hθK]
    exact IntermediateField.subset_adjoin L _ (Set.mem_range_self k)
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ,
    Algebra.adjoin_singleton_eq_range_aeval] at hk
  obtain ⟨P, hP⟩ := hk
  exact ⟨P, hP⟩

noncomputable def adjoinEval (u : Set ℝ) : MvPolynomial u ℚ →+* IntermediateField.adjoin ℚ u :=
  (MvPolynomial.aeval fun i : u => (⟨i, IntermediateField.subset_adjoin ℚ u i.2⟩ :
    IntermediateField.adjoin ℚ u)).toRingHom

theorem coe_adjoinEval (u : Set ℝ) (a : MvPolynomial u ℚ) :
    (adjoinEval u a : ℝ) = MvPolynomial.aeval ((↑) : u → ℝ) a := by
  have h : (algebraMap (IntermediateField.adjoin ℚ u) ℝ).comp (adjoinEval u) =
      (MvPolynomial.aeval ((↑) : u → ℝ)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_rat
        (((algebraMap (IntermediateField.adjoin ℚ u) ℝ).comp (adjoinEval u)).comp MvPolynomial.C)
        ((MvPolynomial.aeval ((↑) : u → ℝ)).toRingHom.comp MvPolynomial.C)) r
    · simp [adjoinEval]
  exact DFunLike.congr_fun h a

theorem adjoinEval_injective {u : Set ℝ} (hu : AlgebraicIndependent ℚ ((↑) : u → ℝ)) :
    Function.Injective (adjoinEval u) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp hu (by rw [← coe_adjoinEval, ← coe_adjoinEval, h])

theorem exists_fraction (u : Set ℝ) (c : IntermediateField.adjoin ℚ u) :
    ∃ a b : MvPolynomial u ℚ, adjoinEval u b ≠ 0 ∧ c * adjoinEval u b = adjoinEval u a := by
  have hc : (c : ℝ) ∈ IntermediateField.adjoin ℚ u := c.2
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq_range] at hc
  obtain ⟨r, ⟨a, ha⟩, s, ⟨b, hb⟩, hrs⟩ := hc
  have hab : (c : ℝ) = MvPolynomial.aeval ((↑) : u → ℝ) a / MvPolynomial.aeval ((↑) : u → ℝ) b := by
    rw [hrs, ← ha, ← hb]
    rfl
  by_cases hb : MvPolynomial.aeval ((↑) : u → ℝ) b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hb, div_zero] at hab
    have hc0 : c = 0 := Subtype.ext hab
    rw [hc0, zero_mul, map_zero]
  · refine ⟨a, b, fun h => hb ?_, Subtype.ext ?_⟩
    · rw [← coe_adjoinEval, h]
      rfl
    · simp only [IntermediateField.coe_mul, coe_adjoinEval]
      rw [hab, div_mul_cancel₀ _ hb]

theorem lift_injective_of_injective {R L : Type*} [CommRing R] [Field L] (D : R)
    {g : R →+* L} (hg : Function.Injective g) (hD : g D ≠ 0) :
    Function.Injective
      (IsLocalization.Away.lift D (g := g) (isUnit_iff_ne_zero.mpr hD) :
        Localization.Away D →+* L) := by
  rw [injective_iff_map_eq_zero]
  intro β hβ
  obtain ⟨⟨a, y⟩, hay⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) β
  dsimp only at hay
  subst hay
  have h1 := IsLocalization.mk'_spec (Localization.Away D) a y
  apply_fun (IsLocalization.Away.lift D (g := g) (isUnit_iff_ne_zero.mpr hD) :
    Localization.Away D →+* L) at h1
  rw [map_mul, hβ, zero_mul, IsLocalization.Away.lift_eq] at h1
  have ha : a = 0 := hg (by rw [← h1, map_zero])
  rw [ha, IsLocalization.mk'_zero]

theorem continuous_aeval {u : Type*} (a : MvPolynomial u ℚ) :
    Continuous fun v : u → ℝ => MvPolynomial.aeval v a := by
  have e : (fun v : u → ℝ => MvPolynomial.aeval v a) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) a) := by
    funext v
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [e]
  exact MvPolynomial.continuous_eval _

theorem cast_eval {u : Type*} (a : MvPolynomial u ℚ) (t : u → ℚ) :
    ((MvPolynomial.eval t a : ℚ) : ℝ) = MvPolynomial.aeval (fun i => (t i : ℝ)) a := by
  have h := MvPolynomial.eval₂_comp_left (Rat.castHom ℝ) (RingHom.id ℚ) t a
  rw [RingHom.comp_id] at h
  have e1 : algebraMap ℚ ℝ = Rat.castHom ℝ := RingHom.ext_rat _ _
  rw [MvPolynomial.aeval_def, e1]
  show _ = MvPolynomial.eval₂ (Rat.castHom ℝ) (Rat.castHom ℝ ∘ t) a
  rw [← h]
  rfl

theorem exists_rat_of_eventually {u : Type*} [Fintype u] {v₀ : u → ℝ} {P : (u → ℝ) → Prop}
    (hP : ∀ᶠ v in 𝓝 v₀, P v) : ∃ t : u → ℚ, P fun i => (t i : ℝ) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hP
  have ht : ∀ i, ∃ q : ℚ, v₀ i < q ∧ (q : ℝ) < v₀ i + ε := fun i =>
    exists_rat_btwn (by linarith)
  choose t ht1 ht2 using ht
  refine ⟨t, h ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht1 i, ht2 i]

theorem eventually_mul_pos {u : Type*} {v₀ : u → ℝ} {G : (u → ℝ) → ℝ}
    (hG : ContinuousAt G v₀) (h0 : G v₀ ≠ 0) : ∀ᶠ v in 𝓝 v₀, 0 < G v * G v₀ := by
  have hopen : {z : ℝ | 0 < z * G v₀} ∈ 𝓝 (G v₀) :=
    (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds
      (mul_self_pos.mpr h0)
  exact hG hopen

theorem localization_value {R : Type*} [CommRing R] (D : R) (β : Localization.Away D) :
    ∃ a y : R, (∃ n : ℕ, y = D ^ n) ∧
      β * algebraMap R (Localization.Away D) y = algebraMap R (Localization.Away D) a := by
  obtain ⟨⟨a, y⟩, hay⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) β
  dsimp only at hay
  subst hay
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp y.2
  exact ⟨a, y, ⟨n, hn.symm⟩, IsLocalization.mk'_spec (Localization.Away D) a y⟩

end B0127
