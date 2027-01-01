module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness

@[expose] public section

noncomputable section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

theorem lowLattices_spec (D : Datum) :
    (∀ T ∈ lowLattices D, IsStableLattice D.ρ T) ∧ ∀ T, IsStableLattice D.ρ T →
      ∃ T₀ ∈ lowLattices D, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀ := by
  obtain ⟨s, fin, hs, hall⟩ :=
    B0198.RamifiedCharacters.stable_lattice_finiteness 2 D.n D.ρ D.semisimple
  refine Classical.epsilon_spec (p := fun s : Finset (Set (Space D.n)) =>
    (∀ T ∈ s, IsStableLattice D.ρ T) ∧ ∀ T, IsStableLattice D.ρ T →
      ∃ T₀ ∈ s, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀)
    ⟨fin.toFinset, fun T hT => hs T (fin.mem_toFinset.mp hT), fun T hT => ?_⟩
  obtain ⟨⟨M, rfl⟩, hst⟩ := hT
  obtain ⟨T₀, h0, e, he, eq⟩ := hall M hst
  exact ⟨T₀, fin.mem_toFinset.mpr h0, e, he, eq⟩

variable {D : Datum} {T : Set (Space D.n)}

theorem lat_stable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) {y : Space D.n}
    (hy : y ∈ Lat D T) : D.ρ g y ∈ Lat D T := by
  unfold Lat at hy ⊢
  induction hy using AddSubgroup.closure_induction with
  | mem x hx => exact AddSubgroup.subset_closure (hT g x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

theorem scaled_stable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) {k : ℕ}
    {y : Space D.n} (hy : y ∈ scaled D T k) : D.ρ g y ∈ scaled D T k := by
  obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hy
  exact AddSubgroup.mem_map.mpr ⟨D.ρ g z, lat_stable hT g hz, (map_nsmul (D.ρ g) _ z).symm⟩

theorem toResidue_eq_iff {k : ℕ} (a b : Lat D T) :
    toResidue D T k a = toResidue D T k b ↔ (b : Space D.n) - a ∈ scaled D T k := by
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

def latticeMap (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) : Lat D T →+ Lat D T where
  toFun y := ⟨D.ρ g y, lat_stable hT g y.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def residueHom (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F)) :
    Residue D T k →+ Residue D T k :=
  QuotientAddGroup.map _ _ (latticeMap hT g) fun y hy => by
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    exact scaled_stable hT g hy

theorem residueHom_mk (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F))
    (y : Lat D T) :
    residueHom hT k g (toResidue D T k y) = toResidue D T k ⟨D.ρ g y, lat_stable hT g y.2⟩ :=
  rfl

theorem residueAction_mk (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F))
    (y : Lat D T) :
    residueAction D T k g (toResidue D T k y) =
      toResidue D T k ⟨D.ρ g y, lat_stable hT g y.2⟩ := by
  let p := fun x' => ∃ y₀ z : Lat D T, toResidue D T k y = toResidue D T k y₀ ∧
    x' = toResidue D T k z ∧ (z : Space D.n) = D.ρ g y₀
  obtain ⟨y₀, z, h1, h2, h3⟩ := Classical.epsilon_spec (p := p)
    ⟨_, y, ⟨D.ρ g y, lat_stable hT g y.2⟩, rfl, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [h2, toResidue_eq_iff]
  rw [toResidue_eq_iff] at h1
  change D.ρ g y - (z : Space D.n) ∈ scaled D T k
  rw [h3, ← map_sub]
  have e := scaled_stable hT g (neg_mem h1)
  rwa [neg_sub] at e

theorem residueAction_eq (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F)) :
    residueAction D T k g = residueHom hT k g := by
  funext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact residueAction_mk hT k g y

theorem residueHom_one (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (x : Residue D T k) :
    residueHom hT k 1 x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change toResidue D T k ⟨D.ρ 1 y, _⟩ = toResidue D T k y
  congr 1
  apply Subtype.ext
  change D.ρ 1 y = y
  rw [map_one]
  rfl

theorem residueHom_mul (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) : residueHom hT k (g * h) x = residueHom hT k g (residueHom hT k h x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change toResidue D T k ⟨D.ρ (g * h) y, _⟩ = toResidue D T k ⟨D.ρ g (D.ρ h y), _⟩
  congr 1
  apply Subtype.ext
  change D.ρ (g * h) y = D.ρ g (D.ρ h y)
  rw [map_mul]
  rfl

theorem actionLaws (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (a : SquareClass D.F) :
    ActionLaws T k a := by
  have e := residueAction_eq hT k
  refine ⟨fun x => ?_, fun g h x => ?_, fun g => ?_, fun g x y => ?_⟩
  · simp only [twistedAction, e, map_one, Units.val_one, one_smul, residueHom_one]
  · simp only [twistedAction, e, map_mul, Units.val_mul, mul_smul, residueHom_mul, map_zsmul]
  · simp only [twistedAction, e, map_zero, smul_zero]
  · simp only [twistedAction, e, map_add]
    exact zsmul_add _ _ _

end B0198.Moment.Local

end
