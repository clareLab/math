module

public import B0060.Basic.Corner
public import B0127.Ultraproduct.Algebra
public import B0127.Ultraproduct.Lifting

@[expose] public section

namespace B0127

open Statements B0060.Statements B0060 Filter Topology
open scoped ComplexOrder Matrix

universe u

variable {𝒜 : Type u} [CStarAlgebra 𝒜]

theorem corner_val_add {P : 𝒜} {hP : IsStarProjection P} (x y : Corner P hP) :
    (x + y).val = x.val + y.val := rfl

theorem corner_val_smul {P : 𝒜} {hP : IsStarProjection P} (c : ℂ) (x : Corner P hP) :
    (c • x).val = c • x.val := rfl

theorem corner_left_val {P : 𝒜} {hP : IsStarProjection P} (x : Corner P hP) :
    P * x.val = x.val := corner_left hP x.2

theorem corner_val_mem {P : 𝒜} {hP : IsStarProjection P} (x : Corner P hP) :
    P * x.val * P = x.val := x.2

theorem qaModel.corner (h : qaModel 𝒜) {P : 𝒜} (hP : IsStarProjection P) (hP0 : P ≠ 0) :
    qaModel (Corner P hP) := by
  obtain ⟨-, φ, hφ⟩ := qaModel_iff.mp h
  set x := φ.f P with hxdef
  have hxb : IsBoundedFamily x := φ.bdd P
  let g : (i : φ.ι) → Mat (φ.d i) := (2⁻¹ : ℂ) • (x + star x)
  have hgb : IsBoundedFamily g := (hxb.add hxb.star).smul _
  have hsa : ∀ i, IsSelfAdjoint (g i) := fun i => by
    show star ((2⁻¹ : ℂ) • (x i + star (x i))) = (2⁻¹ : ℂ) • (x i + star (x i))
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  choose r W hW hnear using fun i => exists_isometry_near (g i) (hsa i)
  let Q : (i : φ.ι) → Mat (φ.d i) := fun i => rangeProj (W i)
  have hQb : IsBoundedFamily Q := ⟨1, fun i => (isStarProjection_rangeProj (hW i)).norm_le⟩
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hxs : IsNullAlong φ.U φ.d (x - star x) := by
    have h1 := φ.map_star P
    rwa [hPs] at h1
  have hgx : IsNullAlong φ.U φ.d (g - x) := by
    have h1 := (hxs.neg).smul (2⁻¹ : ℂ)
    refine h1.congr (Eventually.of_forall fun i => ?_)
    simp only [Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.star_apply, g]
    module
  have hgg : IsNullAlong φ.U φ.d (g * g - g) := by
    have h1 : IsNullAlong φ.U φ.d (g * g - x * x) := hgx.mul_sub_mul hgx hxb hgb
    have h2 : IsNullAlong φ.U φ.d (x * x - x) := by
      have h3 := (φ.map_mul P P).neg
      rw [hPP, neg_sub] at h3
      exact h3
    have h4 := (h1.add h2).add hgx.neg
    rw [neg_sub, sub_add_sub_cancel, sub_add_sub_cancel] at h4
    exact h4
  have hQg : IsNullAlong φ.U φ.d (Q - g) :=
    hgg.of_le (c := 4) (Eventually.of_forall fun i => hnear i)
  have hQx : IsNullAlong φ.U φ.d (Q - x) := by
    have h1 := hQg.add hgx
    rwa [sub_add_sub_cancel] at h1
  have hxQ : IsNullAlong φ.U φ.d (x - Q) := by simpa using hQx.neg
  set t := φ.trace P with htdef
  have hτ : Tendsto (fun i => ((r i / φ.d i : ℝ) : ℂ)) (φ.U : Filter φ.ι) (𝓝 t) := by
    refine (tendsto_ntrace_of_null_sub hQx (φ.tendsto_trace P)).congr fun i => ?_
    show ntrace (rangeProj (W i)) = _
    rw [ntrace_rangeProj (hW i)]
    push_cast
    rfl
  have hτr := tendsto_re_of_tendsto_ofReal hτ
  have hPP' : star P * P = P := by rw [hPs, hPP]
  have ht0 : 0 ≤ t := by
    have h1 := φ.isTracialState.2.1 P
    rwa [hPP'] at h1
  have htne : t ≠ 0 := by
    intro h0
    apply hP0
    refine hφ P (φ.null_of_trace_eq_zero ?_)
    rw [hPP', ← htdef, h0]
  have htre : 0 < t.re := by
    rw [Complex.nonneg_iff] at ht0
    refine lt_of_le_of_ne ht0.1 fun h0 => htne (Complex.ext h0.symm ht0.2.symm)
  have hev1 : ∀ᶠ i in (φ.U : Filter φ.ι), t.re / 2 < r i / φ.d i :=
    (tendsto_order.1 hτr).1 _ (half_lt_self htre)
  have hev2 : ∀ᶠ i in (φ.U : Filter φ.ι), (r i : ℝ) / φ.d i < t.re + 1 :=
    (tendsto_order.1 hτr).2 _ (lt_add_one _)
  have hrpos : ∀ i, t.re / 2 < r i / φ.d i → 0 < r i := fun i hi => by
    rcases Nat.eq_zero_or_pos (r i) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div] at hi
      exact absurd hi (not_lt.mpr (half_pos htre).le)
    · exact h0
  have hlarge : Set.range (Subtype.val : {i // 0 < r i} → φ.ι) ∈ φ.U :=
    Filter.mem_of_superset hev1 fun i hi => ⟨⟨i, hrpos i hi⟩, rfl⟩
  let U' : Ultrafilter {i // 0 < r i} := φ.U.comap Subtype.val_injective hlarge
  have hU' : (U' : Filter {i // 0 < r i}) = Filter.comap Subtype.val (φ.U : Filter φ.ι) :=
    Ultrafilter.coe_comap _ _ _
  have hdpos : ∀ i, (0 : ℝ) < φ.d i := fun i => by exact_mod_cast φ.pos i
  have transfer : ∀ z : (i : φ.ι) → Mat (φ.d i), IsNullAlong φ.U φ.d z →
      IsNullAlong U' (fun i' => r i'.1) (fun i' => compress (W i'.1) (z i'.1)) := by
    intro z hz
    rw [isNullAlong_iff]
    have hb : ∀ᶠ i' in (U' : Filter {i // 0 < r i}),
        hsNormSq (compress (W i'.1) (z i'.1)) ≤ 2 / t.re * hsNormSq (z i'.1) := by
      rw [hU']
      refine (hev1.comap Subtype.val).mono fun i' hi => ?_
      have h1 := mul_hsNormSq_compress_le (hW i'.1) (z i'.1)
      have hr : (0 : ℝ) < r i'.1 := by exact_mod_cast i'.2
      have h2 : (φ.d i'.1 : ℝ) ≤ 2 / t.re * r i'.1 := by
        rw [lt_div_iff₀ (hdpos i'.1)] at hi
        rw [div_mul_eq_mul_div, le_div_iff₀ htre]
        linarith
      have h3 := hsNormSq_nonneg (z i'.1)
      have h4 := hsNormSq_nonneg (compress (W i'.1) (z i'.1))
      refine le_of_mul_le_mul_left ?_ hr
      nlinarith
    have hlim : Tendsto (fun i' : {i // 0 < r i} => 2 / t.re * hsNormSq (z i'.1))
        (U' : Filter {i // 0 < r i}) (𝓝 0) := by
      rw [hU']
      simpa using (((isNullAlong_iff _).mp hz).comp tendsto_comap).const_mul (2 / t.re)
    exact squeeze_zero' (Eventually.of_forall fun _ => hsNormSq_nonneg _) hb hlim
  have back : ∀ y : (i : φ.ι) → Mat (φ.d i),
      Tendsto (fun i' : {i // 0 < r i} => hsNormSq (y i'.1)) (U' : Filter {i // 0 < r i}) (𝓝 0) →
      IsNullAlong φ.U φ.d y := by
    intro y hy
    rw [hU'] at hy
    rw [isNullAlong_iff, ← Filter.map_comap_of_mem hlarge]
    exact tendsto_map'_iff.mpr hy
  have hQf : ∀ b : 𝒜, P * b = b → IsNullAlong φ.U φ.d (φ.f b - Q * φ.f b) := by
    intro b hb
    have h1 := φ.map_mul P b
    rw [hb] at h1
    have h2 : IsNullAlong φ.U φ.d (x * φ.f b - Q * φ.f b) := by
      have h3 := hxQ.mul_right (φ.bdd b)
      rwa [sub_mul] at h3
    have h4 := h1.add h2
    rwa [sub_add_sub_cancel] at h4
  refine qaModel_iff.mpr ⟨Corner.nontrivial hP0, ⟨{i // 0 < r i}, U', fun i' => r i'.1,
    fun c i' => compress (W i'.1) (φ.f c.val i'.1), fun i' => i'.2,
    fun c => ?_, ?_, fun c₁ c₂ => ?_, fun s c => ?_, fun c₁ c₂ => ?_, fun c => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨C, hC⟩ := φ.bdd c.val
    exact ⟨C, fun i' => (norm_compress_le (hW i'.1) _).trans (hC i'.1)⟩
  · refine (transfer _ hxQ).congr (Eventually.of_forall fun i' => ?_)
    show compress (W i'.1) (x i'.1 - Q i'.1) =
      compress (W i'.1) (φ.f (1 : Corner P hP).val i'.1) - 1
    rw [Corner.val_one, compress_sub, ← hxdef, compress_rangeProj (hW i'.1)]
  · refine (transfer _ (φ.map_add c₁.val c₂.val)).congr (Eventually.of_forall fun i' => ?_)
    show compress (W i'.1) (φ.f (c₁.val + c₂.val) i'.1 - (φ.f c₁.val i'.1 + φ.f c₂.val i'.1)) =
      compress (W i'.1) (φ.f (c₁ + c₂).val i'.1) -
        (compress (W i'.1) (φ.f c₁.val i'.1) + compress (W i'.1) (φ.f c₂.val i'.1))
    rw [corner_val_add, compress_sub, compress_add]
  · refine (transfer _ (φ.map_smul s c.val)).congr (Eventually.of_forall fun i' => ?_)
    show compress (W i'.1) (φ.f (s • c.val) i'.1 - s • φ.f c.val i'.1) =
      compress (W i'.1) (φ.f (s • c).val i'.1) - s • compress (W i'.1) (φ.f c.val i'.1)
    rw [corner_val_smul, compress_sub, compress_smul]
  · have hm : IsNullAlong φ.U φ.d
        (φ.f (c₁.val * c₂.val) - φ.f c₁.val * Q * φ.f c₂.val) := by
      have h1 := (hQf c₂.val (corner_left_val c₂)).mul_left (φ.bdd c₁.val)
      have h2 := (φ.map_mul c₁.val c₂.val).add h1
      rwa [mul_sub, ← mul_assoc, sub_add_sub_cancel] at h2
    refine (transfer _ hm).congr (Eventually.of_forall fun i' => ?_)
    show compress (W i'.1) (φ.f (c₁.val * c₂.val) i'.1 - φ.f c₁.val i'.1 * Q i'.1 *
        φ.f c₂.val i'.1) = compress (W i'.1) (φ.f (c₁ * c₂).val i'.1) -
      compress (W i'.1) (φ.f c₁.val i'.1) * compress (W i'.1) (φ.f c₂.val i'.1)
    rw [Corner.val_mul, compress_sub, compress_mul]
  · refine (transfer _ (φ.map_star c.val)).congr (Eventually.of_forall fun i' => ?_)
    show compress (W i'.1) (φ.f (star c.val) i'.1 - star (φ.f c.val i'.1)) =
      compress (W i'.1) (φ.f (star c).val i'.1) - star (compress (W i'.1) (φ.f c.val i'.1))
    rw [Corner.val_star, compress_sub, compress_star]
  · have hc' := (isNullAlong_iff _).mp hc
    have hQaQ : IsNullAlong φ.U φ.d (Q * φ.f c.val * Q) := by
      refine back _ ?_
      have hb : ∀ᶠ i' in (U' : Filter {i // 0 < r i}),
          hsNormSq (Q i'.1 * φ.f c.val i'.1 * Q i'.1) ≤
            (t.re + 1) * hsNormSq (compress (W i'.1) (φ.f c.val i'.1)) := by
        rw [hU']
        refine (hev2.comap Subtype.val).mono fun i' hi => ?_
        have h1 := mul_hsNormSq_compress_eq (hW i'.1) (φ.f c.val i'.1)
        have h2 : (r i'.1 : ℝ) < (t.re + 1) * φ.d i'.1 := by
          rwa [div_lt_iff₀ (hdpos i'.1)] at hi
        have h3 := hsNormSq_nonneg (compress (W i'.1) (φ.f c.val i'.1))
        have h4 := hsNormSq_nonneg (Q i'.1 * φ.f c.val i'.1 * Q i'.1)
        refine le_of_mul_le_mul_left ?_ (hdpos i'.1)
        change (φ.d i'.1 : ℝ) * hsNormSq (rangeProj (W i'.1) * φ.f c.val i'.1 *
          rangeProj (W i'.1)) ≤ _
        rw [← h1]
        nlinarith
      have hlim : Tendsto (fun i' : {i // 0 < r i} =>
          (t.re + 1) * hsNormSq (compress (W i'.1) (φ.f c.val i'.1)))
          (U' : Filter {i // 0 < r i}) (𝓝 0) := by
        simpa using hc'.const_mul (t.re + 1)
      exact squeeze_zero' (Eventually.of_forall fun _ => hsNormSq_nonneg _) hb hlim
    have hmem : P * c.val * P = c.val := corner_val_mem c
    have h1 : IsNullAlong φ.U φ.d (φ.f c.val - φ.f (P * c.val) * x) := by
      have h2 := φ.map_mul (P * c.val) P
      rwa [hmem] at h2
    have h2 : IsNullAlong φ.U φ.d (φ.f (P * c.val) * x - x * φ.f c.val * x) := by
      have h6 := (φ.map_mul P c.val).mul_right hxb
      rwa [sub_mul] at h6
    have h3 : IsNullAlong φ.U φ.d (x * φ.f c.val * x - Q * φ.f c.val * Q) := by
      have h5 := hxQ.mul_right (φ.bdd c.val)
      rw [sub_mul] at h5
      exact h5.mul_sub_mul hxQ (hQb.mul (φ.bdd c.val)) hxb
    have h4 := ((h1.add h2).add h3).add hQaQ
    rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_add_cancel] at h4
    exact Corner.ext (by rw [hφ _ h4, Corner.val_zero])

end B0127
