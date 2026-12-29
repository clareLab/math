module

public import B0188.ProP.MagnusCoefficients

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Series Topology

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

def frattiniGenerators (p : ℕ) (G : Type v) [Group G] : Set G :=
  Set.range (fun g : G => g ^ p) ∪ Set.range (fun gh : G × G => gh.1 * gh.2 * gh.1⁻¹ * gh.2⁻¹)

def linearResidue (x : X) : G →* Multiplicative (R ⧸ I) where
  toFun g := Multiplicative.ofAdd (Ideal.Quotient.mk I ((magnus I hp hG b g).coeff [x]))
  map_one' := by simp [coeff_one]
  map_mul' g h := by rw [magnus_linear_mul, map_add]; rfl

theorem linearResidue_frattini (x : X) :
    Subgroup.closure (frattiniGenerators p G) ≤ (linearResidue I hp hG b x).ker := by
  let f := linearResidue I hp hG b x
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ (⟨g, rfl⟩ | ⟨⟨g, h⟩, rfl⟩)
  · change f (g ^ p) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul]
    rfl
  · change f (g * h * g⁻¹ * h⁻¹) = 1
    simp [mul_assoc]

theorem magnus_linear_mem (x : X) (g : G)
    (hg : g ∈ closure (Subgroup.closure (frattiniGenerators p G) : Set G)) :
    (magnus I hp hG b g).coeff [x] ∈ I := by
  obtain ⟨U, hU⟩ := magnus_congr I hp hG b [x] 1
  have hn : {h : G | g⁻¹ * h ∈ U} ∈ 𝓝 g :=
    (continuous_const.mul continuous_id).continuousAt
      (U.toOpenSubgroup.isOpen.mem_nhds (show g⁻¹ * g ∈ U by simp))
  obtain ⟨h, hh, hf⟩ := mem_closure_iff_nhds.mp hg _ hn
  have he := hU g h (QuotientGroup.eq.mpr hh)
  rw [pow_one] at he
  have hz : linearResidue I hp hG b x h = 1 := linearResidue_frattini I hp hG b x hf
  have hm : (magnus I hp hG b h).coeff [x] ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (Multiplicative.ofAdd.injective hz)
  simpa using I.add_mem he hm

end B0188
