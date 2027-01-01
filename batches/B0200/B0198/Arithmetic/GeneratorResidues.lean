module

public import B0198.Arithmetic.RayCongruence

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m J L : IntegralIdeal K}

noncomputable def generatorResidues (m J L : IntegralIdeal K) :=
  rayData (integerModulus (m * L)) ''
    {x : 𝓞 K | ∃ I : IntegralIdeal K, rayEquivalent m I J ∧ (I * L).val = Ideal.span {x}}

theorem finite_generatorResidues (m J L : IntegralIdeal K) :
    Finite (generatorResidues m J L) := by
  let A := integerModulus (m * L)
  have : Finite (𝓞 K ⧸ A.val) :=
    Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero A)
  unfold generatorResidues
  infer_instance

noncomputable def generatorLift (u : generatorResidues m J L) : 𝓞 K := u.property.choose

noncomputable def generatorSector (u : generatorResidues m J L) (Y : ℝ) :=
  sectorPoints (integerModulus (m * L)) (generatorLift u) u.val.2 (Y * idealNorm L)

theorem mem_generatorSector {u : generatorResidues m J L} {Y : ℝ} {x : 𝓞 K} :
    x ∈ generatorSector u Y ↔ rayData (integerModulus (m * L)) x = u.val ∧
      mixedEmbedding K x.val ∈ fundamentalCone K ∧
      mixedEmbedding.norm (mixedEmbedding K x.val) ≤ Y * idealNorm L := by
  have he : rayData (integerModulus (m * L)) (generatorLift u) = u.val :=
    u.property.choose_spec.2
  simp only [generatorSector, sectorPoints, Set.mem_ofPred_eq, ← he, rayData,
    Prod.mk.injEq, Ideal.Quotient.eq]
  tauto

theorem mem_generatorSector_iff (hj : IsCoprime J.val m.val) {Y : ℝ} (hy : 0 ≤ Y)
    (x : 𝓞 K) : x ∈ coneGenerators m J L Y ↔
      ∃ u : generatorResidues m J L, x ∈ generatorSector u Y := by
  simp only [mem_generatorSector]
  constructor
  · rintro ⟨hx, I, hi, he⟩
    obtain ⟨hi', _, hr⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨_, x, ⟨I, hr, he⟩, rfl⟩, rfl, hx, ?_⟩
    rw [generator_norm he]
    exact mul_le_mul_of_nonneg_right ((mem_idealsUpTo hy I).mp hi') (idealNorm_pos L).le
  · rintro ⟨u, hu, hx, hn⟩
    obtain ⟨y, ⟨I, hr, hi⟩, he⟩ := u.property
    obtain ⟨hd, hs⟩ := (rayData_eq_iff _ _ _).mp (hu.trans he.symm)
    have hd' := integerModulus_le (m * L) (Ideal.Quotient.eq.mp hd)
    have hl : x ∈ L.val := by
      have hy' : y ∈ L.val := Ideal.dvd_span_singleton.mp (by
        rw [← hi, Submonoid.coe_mul]
        exact dvd_mul_left _ _)
      have hd'' : x - y ∈ L.val := Ideal.mul_le_right (show x - y ∈ m.val * L.val from hd')
      simpa using L.val.add_mem hd'' hy'
    obtain ⟨A, ha⟩ := generator_exists hl hx
    refine ⟨hx, A, Finset.mem_filter.mpr ⟨(mem_idealsUpTo hy A).mpr ?_, trivial, ?_⟩, ha⟩
    · rw [generator_norm ha] at hn
      exact (mul_le_mul_iff_of_pos_right (idealNorm_pos L)).mp hn
    · exact (rayEquivalent_of_product_congruence hi ha (hr.coprime hj) hd'
        (fun σ => (hs σ).symm)).symm.trans hr

theorem rayCount_eq_generator_sum [Fintype (generatorResidues m J L)]
    (hj : IsCoprime J.val m.val) (hL : ClassGroup.mk0 J * ClassGroup.mk0 L = 1)
    {Y : ℝ} (hy : 0 ≤ Y) :
    rayCount m J (fun _ => True) Y * Units.torsionOrder K =
      ∑ u : generatorResidues m J L, (Nat.card (generatorSector u Y) : ℝ) := by
  let f (z : Σ u : generatorResidues m J L, ↥(generatorSector u Y)) :
      coneGenerators m J L Y :=
    ⟨z.2.val, (mem_generatorSector_iff hj hy _).mpr ⟨z.1, z.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, x, hx⟩ ⟨v, y, hy'⟩ h
      have he : x = y := congrArg (fun z : coneGenerators m J L Y => z.val) h
      subst y
      have h' : u = v := Subtype.ext ((mem_generatorSector.mp hx).1.symm.trans
        (mem_generatorSector.mp hy').1)
      subst v
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu⟩ := (mem_generatorSector_iff hj hy x).mp hx
      exact ⟨⟨u, x, hu⟩, rfl⟩
  let e := (generatorEquiv hL m Y).trans (Equiv.ofBijective f hf).symm
  have h : ∀ u : generatorResidues m J L, Finite (generatorSector u Y) := fun u =>
    Finite.of_injective (fun x => e.symm ⟨u, x⟩)
      (fun x y he => by simpa using e.symm.injective he)
  have he := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥(rayIdealSublevel m J Y)),
    Fintype.card_coe, Nat.card_sigma] at he
  rw [← Nat.cast_sum, ← he, Nat.cast_mul]
  have hr : rayCount m J (fun _ => True) Y = ((rayIdealSublevel m J Y).card : ℝ) := by
    unfold rayCount rayIdealSublevel
    congr 2
    ext
    simp
  rw [hr, Units.torsionOrder]

end B0198.Arithmetic
