module

public import B0198.Arithmetic.AffineLattice
public import B0198.Arithmetic.RealOrthants
public import B0198.Arithmetic.IdealLattice

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding fundamentalCone MeasureTheory Set Filter
open scoped Classical Pointwise Topology nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem mem_smul_signedSector {r : ℝ} (hr : 0 < r) (t : RealSigns K) (x : mixedSpace K) :
    x ∈ r • signedSector t ↔ x ∈ fundamentalCone K ∧
      mixedEmbedding.norm x ≤ r ^ Module.finrank ℚ K ∧ signSet x = t := by
  have he : signSet (r⁻¹ • x) = signSet x := by
    ext w
    change r⁻¹ * x.1 w ≤ 0 ↔ x.1 w ≤ 0
    exact ⟨fun h => le_of_not_gt fun h' => (mul_pos (inv_pos.mpr hr) h').not_ge h,
      fun h => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le h⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_signedSector, mem_normLeOne,
    smul_mem_iff_mem (inv_ne_zero hr.ne'), he, mixedEmbedding.norm_smul,
    abs_of_pos (inv_pos.mpr hr), inv_pow, inv_mul_le_iff₀ (pow_pos hr _), mul_one, and_assoc]

noncomputable def sectorPoints (I : IntegralIdeal K) (b : 𝓞 K) (t : RealSigns K)
    (Y : ℝ) : Set (𝓞 K) :=
  {x | x - b ∈ I.val ∧ mixedEmbedding K x.val ∈ fundamentalCone K ∧
    mixedEmbedding.norm (mixedEmbedding K x.val) ≤ Y ∧ signSet (mixedEmbedding K x.val) = t}

theorem mem_integral_lattice (I : IntegralIdeal K) {z : mixedSpace K} :
    z ∈ idealLattice K (FractionalIdeal.mk0 K I) ↔
      ∃ x : 𝓞 K, x ∈ I.val ∧ mixedEmbedding K x.val = z := by
  rw [mem_idealLattice]
  simp_rw [FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    exact ⟨x, hx, he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩

theorem sectorPoints_card (I : IntegralIdeal K) (b : 𝓞 K) (t : RealSigns K)
    {r : ℝ} (hr : 0 < r) :
    Nat.card (sectorPoints I b t (r ^ Module.finrank ℚ K)) =
      Nat.card (latticePoints (idealLattice K (FractionalIdeal.mk0 K I))
        (mixedEmbedding K b.val) (r • signedSector t)) := by
  let L := idealLattice K (FractionalIdeal.mk0 K I)
  let f : sectorPoints I b t (r ^ Module.finrank ℚ K) → L :=
    fun x => ⟨mixedEmbedding K (x.val - b).val,
      (mem_integral_lattice I).mpr ⟨_, x.property.1, rfl⟩⟩
  have hf (x) : mixedEmbedding K b.val + (f x).val = mixedEmbedding K x.val.val := by
    change _ + mixedEmbedding K (x.val.val - b.val) = _
    rw [map_sub, add_sub_cancel]
  have hg (x) : f x ∈ latticePoints L (mixedEmbedding K b.val) (r • signedSector t) := by
    change mixedEmbedding K b.val + (f x).val ∈ r • signedSector t
    rw [hf, mem_smul_signedSector hr]
    exact x.property.2
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨f x, hg x⟩) ⟨?_, ?_⟩
  · intro x y he
    have h : f x = f y := congrArg Subtype.val he
    apply Subtype.ext
    apply RingOfIntegers.coe_injective
    apply (mixedEmbedding K).injective
    exact (hf x).symm.trans ((congrArg (fun z : L => mixedEmbedding K b.val + z.val)
      h).trans (hf y))
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu, he⟩ := (mem_integral_lattice I).mp z.property
    change mixedEmbedding K b.val + z.val ∈ r • signedSector t at hz
    rw [← he, ← map_add, mem_smul_signedSector hr] at hz
    have h : b + u - b = u := add_sub_cancel_left b u
    refine ⟨⟨b + u, h.symm ▸ hu, hz⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change mixedEmbedding K (b + u - b).val = z.val
    rwa [h]

theorem sectorPoints_limit (I : IntegralIdeal K) (b : 𝓞 K) (t : RealSigns K) :
    Tendsto (fun Y : ℝ => (Nat.card (sectorPoints I b t Y) : ℝ) / Y) atTop
      (𝓝 (volume.real (plusPart (normLeOne K)) /
        ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K I)))) := by
  have hn : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hl := latticePoints_limit volume (idealLattice K (FractionalIdeal.mk0 K I))
    (signedSector_bounded t) (signedSector_measurable t) (signedSector_frontier t)
    (fun _ => mixedEmbedding K b.val)
  rw [measureReal_def, signedSector_volume, ← measureReal_def] at hl
  refine (hl.comp (tendsto_rpow_atTop (inv_pos.mpr hn))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  let r := Y ^ (Module.finrank ℚ K : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hY _
  have he : r ^ Module.finrank ℚ K = Y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_inv_rpow hY.le hn.ne'
  have hc := sectorPoints_card I b t hr
  rw [he] at hc
  rw [Function.comp_apply, mixedEmbedding.finrank, he, hc]

end B0198.Arithmetic
