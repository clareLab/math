module

public import B0198.Arithmetic.GeneratorResidues

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone MeasureTheory
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

noncomputable abbrev integerLattice (K : Type*) [Field K] [NumberField K] :=
  idealLattice K (FractionalIdeal.mk0 K (1 : IntegralIdeal K))

theorem integerSector_card (I : IntegralIdeal K) (b : 𝓞 K) (t : RealSigns K)
    {r : ℝ} (hr : 0 < r) :
    Nat.card (sectorPoints (integerModulus I) b t (r ^ Module.finrank ℚ K)) =
      Nat.card (latticePoints (integerLattice K)
        ((idealNorm I)⁻¹ • mixedEmbedding K b.val) ((r / idealNorm I) • signedSector t)) := by
  let M := idealNorm I
  have hp : 0 < M := idealNorm_pos I
  let A := sectorPoints (integerModulus I) b t (r ^ Module.finrank ℚ K)
  let a := M⁻¹ • mixedEmbedding K b.val
  let B := latticePoints (integerLattice K) a ((r / M) • signedSector t)
  let g (z : 𝓞 K) := b + (Ideal.absNorm I.val : 𝓞 K) * z
  have he (z : 𝓞 K) : mixedEmbedding K (g z).val = M • (a + mixedEmbedding K z.val) := by
    change mixedEmbedding K (b.val + ↑(Ideal.absNorm I.val : 𝓞 K) * z.val) = _
    rw [map_add, map_mul, smul_add, smul_inv_smul₀ hp.ne']
    simp [M, idealNorm, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hs (z : 𝓞 K) :
      mixedEmbedding K (g z).val ∈ r • signedSector t ↔
        a + mixedEmbedding K z.val ∈ (r / M) • signedSector t := by
    rw [he, div_eq_inv_mul, mul_smul, Set.mem_inv_smul_set_iff₀ hp.ne']
  have hz (x : A) : ∃ z : 𝓞 K, x.val = g z := by
    obtain ⟨z, h⟩ := Ideal.mem_span_singleton.mp
      (show x.val - b ∈ Ideal.span {(Ideal.absNorm I.val : 𝓞 K)} from x.property.1)
    exact ⟨z, (sub_eq_iff_eq_add'.mp h)⟩
  choose z hz using hz
  let f (x : A) : integerLattice K :=
    ⟨mixedEmbedding K (z x).val, (mem_integral_lattice 1).mpr
      ⟨z x, by change z x ∈ (1 : Ideal (𝓞 K)); simp, rfl⟩⟩
  have hf (x : A) : f x ∈ B := by
    apply (hs (z x)).mp
    rw [← hz, mem_smul_signedSector hr]
    exact x.property.2
  have hg : Function.Injective g := fun u v h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
      : (Ideal.absNorm I.val : 𝓞 K) ≠ 0) (add_left_cancel h)
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x : A => (⟨f x, hf x⟩ : B)) ⟨?_, ?_⟩
  · intro x y h
    have e : mixedEmbedding K (z x).val = mixedEmbedding K (z y).val :=
      congrArg (fun w : B => w.val.val) h
    exact Subtype.ext ((hz x).trans ((congrArg g (RingOfIntegers.coe_injective
      ((mixedEmbedding K).injective e))).trans (hz y).symm))
  · rintro ⟨w, hw⟩
    obtain ⟨u, _, hu⟩ := (mem_integral_lattice 1).mp w.property
    have hs' := (hs u).mpr (by rw [hu]; exact hw)
    rw [mem_smul_signedSector hr] at hs'
    have h : g u ∈ A := by
      refine ⟨Ideal.mem_span_singleton.mpr ⟨u, ?_⟩, hs'⟩
      simp [g]
    let x : A := ⟨g u, h⟩
    have hzu : u = z x := hg (hz x)
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    change mixedEmbedding K (z x).val = _
    rwa [← hzu]

end B0198.Arithmetic
