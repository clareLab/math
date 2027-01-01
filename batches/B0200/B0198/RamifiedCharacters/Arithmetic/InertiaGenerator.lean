module

public import B0198.RamifiedCharacters.Arithmetic.SimultaneousInertia
public import B0198.RamifiedCharacters.Arithmetic.SubgroupQuadraticCharacter
import B0198.RamifiedCharacters.Arithmetic.InvariantCharacter
import B0198.Arithmetic.Valuations

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField WithZero

set_option linter.concreteInstances false in
theorem cyclic_image {G Q : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (π : G →* Q) (cont : Continuous π) (hp : IsPGroup 2 Q) (τ : G)
    (test : ∀ χ : binaryCharacters (∅ : Set G), χ.val τ = 0 → ∀ g, χ.val g = 0)
    (g : G) : π g ∈ Subgroup.zpowers (π τ) := by
  classical
  by_contra ng
  let D := Subgroup.zpowers (π τ)
  let v (q : π.range) : Binary := if q.val ∈ D then 1 else 0
  let f (q : π.range) (i : π.range) := v (q * i) - v i
  let r := π.rangeRestrict
  let c (g : G) := f (r g)
  have hc : Continuous c := (continuous_of_discreteTopology (f := f)).comp
    (cont.subtype_mk fun x => (show π x ∈ π.range from ⟨x, rfl⟩))
  have cross (x y : G) (i : π.range) : c (x * y) i = c x (r y * i) + c y i := by
    simp [c, f, mul_assoc]
  have ne : c ≠ 0 := by
    intro he
    have hh : v (r g * 1) - v 1 = 0 := congrFun (congrFun he g) 1
    rw [mul_one] at hh
    have hd : (r g).val ∉ D := ng
    simp [v, hd] at hh
  have ct : c τ = 0 := by
    funext i
    have mem : (r τ).val ∈ D := Subgroup.mem_zpowers _
    have iff : (r τ * i).val ∈ D ↔ i.val ∈ D := by
      exact D.mul_mem_cancel_left mem
    change v (r τ * i) - v i = 0
    simp only [v, iff, sub_self]
  obtain ⟨l, ⟨x, nx⟩, add⟩ := invariant_character r (hp.to_subgroup π.range)
    π.rangeRestrict_surjective c cross ne
  let χ : binaryCharacters (∅ : Set G) :=
    ⟨fun h => l (c h), (continuous_of_discreteTopology (f := l)).comp hc, add, by simp⟩
  exact nx (test χ (show l (c τ) = 0 by rw [ct, map_zero]) x)

theorem inertia_generator : Statements.InertiaGenerator := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies I moves
  constructor
  · obtain ⟨u, hu⟩ := p.valuation_exists_uniformizer F
    have nu : u ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact exp_ne_zero hu.symm
    let b := Units.mk0 u nu
    have hb : ord p b = 1 := by
      have e := ord_valuation p b
      change p.valuation F u = _ at e
      rwa [hu, exp_inj, neg_inj, eq_comm] at e
    have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L b.val) zero_lt_two
    by_contra hn
    have hd := inertia_divisibility F L p P prime lies 2 (by decide) b y hy (by
      intro g hg
      by_contra h
      exact hn ⟨⟨g, hg⟩, _, y, hy, h⟩)
    rw [hb] at hd
    norm_num at hd
  intro τ mov Q _ _ _ _ π cont hp g
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  apply cyclic_image π cont hp τ _ g
  intro χ zero h
  obtain ⟨a, y, hy, moved⟩ := mov
  obtain ⟨z, nz, spec⟩ := subgroup_quadratic_character F L I χ
  let K := F⟮z ^ 2⟯
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField K := NumberField.of_module_finite F K
  have fix (s : I) : s.val ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have inc : K ≤ fixedField I := by
      apply adjoin_simple_le_iff.mpr
      exact (mem_fixedField_iff I _).mpr fun t ht => (spec ⟨t, ht⟩).1
    exact (mem_fixedField_iff I _).mp (inc hx) _ s.property
  let q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P q.asIdeal _
  have oq : (2 : 𝓞 K) ∉ q.asIdeal := by
    rwa [Ideal.mem_of_liesOver q.asIdeal p.asIdeal, map_ofNat] at odd
  have even (d : Kˣ) (w : L) (hw : w ^ 2 = algebraMap K L d.val)
      (hd : (2 : ℤ) ∣ ord q d) (s : I) : s.val w = w :=
    unramified_square_root K L q P oq prime ⟨rfl⟩ d hd w hw
      (K.fixingSubgroupEquiv ⟨s.val, fix s⟩) s.property
  let b := Units.mk0 (⟨z ^ 2, mem_adjoin_simple_self F _⟩ : K)
    (fun e => pow_ne_zero 2 nz (congrArg Subtype.val e))
  apply (spec h).2.mp
  by_cases hb : (2 : ℤ) ∣ ord q b
  · exact even b z rfl hb h
  have na : a ≠ 0 := by
    intro e
    rw [e, map_zero] at hy
    have yz : y = 0 := Classical.byContradiction fun hn => pow_ne_zero 2 hn hy
    exact moved (by rw [yz, map_zero])
  let d := Units.mk0 (algebraMap F K a) ((map_ne_zero _).mpr na)
  have nd : ¬ (2 : ℤ) ∣ ord q d := fun hd => moved (even d y hy hd τ)
  have hd : (2 : ℤ) ∣ ord q (b * d) := by
    have sum : ord q (b * d) = ord q b + ord q d := by
      simp only [ord, map_mul, toAdd_mul, neg_add]
    rw [sum]
    omega
  have eq := even (b * d) (z * y) (by
    rw [mul_pow, hy, Units.val_mul, map_mul]
    rfl) hd τ
  rw [map_mul, (spec τ).2.mpr zero] at eq
  exact (moved (mul_left_cancel₀ nz eq)).elim

end B0198.RamifiedCharacters

