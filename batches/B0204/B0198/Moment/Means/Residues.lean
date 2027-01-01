module

public import B0198.Moment.Supports
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem lowLattices_spec (D : Datum) :
    (∀ T ∈ lowLattices D, IsStableLattice D.ρ T) ∧
      ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ lowLattices D, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀ := by
  obtain ⟨s, hs, hst, hrep⟩ :=
    B0198.RamifiedCharacters.stable_lattice_finiteness 2 D.n D.ρ D.semisimple
  refine Classical.epsilon_spec (p := fun s : Finset (Set (Space D.n)) =>
    (∀ T ∈ s, IsStableLattice D.ρ T) ∧ ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ s,
      ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n, (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀)
    ⟨hs.toFinset, fun T hT => hst T (hs.mem_toFinset.mp hT), ?_⟩
  rintro T ⟨⟨M, hM⟩, hTst⟩
  have hM' : ∀ g, ∀ x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1},
      D.ρ g x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
    intro g x hx
    have hx' : x ∈ T := by
      rw [hM]
      exact hx
    have := hTst g x hx'
    rw [hM] at this
    exact this
  obtain ⟨T₀, hT₀, e, he, hMe⟩ := hrep M hM'
  exact ⟨T₀, hs.mem_toFinset.mpr hT₀, e, he, hM.trans hMe⟩

variable {D : Datum} {T : Set (Space D.n)}

theorem lowLattice_isStable (d : LowDatum D) : IsStableLattice D.ρ d.lattice :=
  (lowLattices_spec D).1 d.1.1 d.1.2

theorem lowLattice_stable (d : LowDatum D) : ∀ g, ∀ x ∈ d.lattice, D.ρ g x ∈ d.lattice :=
  (lowLattice_isStable d).2

theorem lat_stable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) :
    ∀ y ∈ Lat D T, D.ρ g y ∈ Lat D T := by
  intro y hy
  have : Lat D T ≤ (Lat D T).comap (D.ρ g).toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr fun x hx => AddSubgroup.subset_closure (hT g x hx)
  exact this hy

def latMap (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) : Lat D T →+ Lat D T where
  toFun y := ⟨D.ρ g y, lat_stable hT g y y.2⟩
  map_zero' := by
    ext
    simp
  map_add' a b := by
    ext
    simp

theorem scaled_stable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) (k : ℕ)
    {y : Space D.n} (hy : y ∈ scaled D T k) : D.ρ g y ∈ scaled D T k := by
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨D.ρ g w, lat_stable hT g w hw, ?_⟩
  simp only [nsmulAddMonoidHom_apply, map_nsmul]

theorem residueAction_mk (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F))
    (y : Lat D T) :
    residueAction D T k g (toResidue D T k y) = toResidue D T k (latMap hT g y) := by
  unfold residueAction
  have ex : ∃ x', ∃ y' z : Lat D T, toResidue D T k y = toResidue D T k y' ∧
      x' = toResidue D T k z ∧ (z : Space D.n) = D.ρ g y' :=
    ⟨_, y, latMap hT g y, rfl, rfl, rfl⟩
  obtain ⟨y', z, hy, hx, hz⟩ := Classical.epsilon_spec ex
  rw [hx]
  unfold toResidue at hy ⊢
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy ⊢
  have e1 : ((-z + latMap hT g y : Lat D T) : Space D.n) = -(z : Space D.n) + D.ρ g y := rfl
  have e2 : ((-y + y' : Lat D T) : Space D.n) = -(y : Space D.n) + y' := rfl
  rw [e1, hz]
  rw [e2] at hy
  have := neg_mem (scaled_stable hT g k hy)
  convert this using 1
  rw [map_add, map_neg, neg_add_rev, neg_neg]

theorem residueAction_add (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F))
    (x y : Residue D T k) :
    residueAction D T k g (x + y) = residueAction D T k g x + residueAction D T k g y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add]
  change residueAction D T k g (toResidue D T k (a + b)) =
    residueAction D T k g (toResidue D T k a) + residueAction D T k g (toResidue D T k b)
  rw [residueAction_mk hT, residueAction_mk hT, residueAction_mk hT, map_add]
  rfl

theorem residueAction_one (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (x : Residue D T k) :
    residueAction D T k 1 x = x := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T k 1 (toResidue D T k a) = toResidue D T k a
  rw [residueAction_mk hT]
  congr 1
  apply Subtype.ext
  change D.ρ 1 a = a
  simp

theorem residueAction_mul (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    residueAction D T k (g * h) x = residueAction D T k g (residueAction D T k h x) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T k (g * h) (toResidue D T k a) =
    residueAction D T k g (residueAction D T k h (toResidue D T k a))
  rw [residueAction_mk hT, residueAction_mk hT, residueAction_mk hT]
  congr 1
  apply Subtype.ext
  change D.ρ (g * h) a = D.ρ g (D.ρ h a)
  simp

theorem residueAction_zero (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g : Gal(D.L/D.F)) :
    residueAction D T k g 0 = 0 := by
  have h := residueAction_add hT k g 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem residue_add_self (x : Residue D T 1) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul]
  have : (1 + 1 : ZMod 2) = 0 := by decide
  rw [this, zero_smul]

theorem residueAction_smul_two (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F))
    (t : ZMod 2) (x : Residue D T 1) :
    residueAction D T 1 g (t • x) = t • residueAction D T 1 g x := by
  rw [← ZMod.natCast_zmod_val t, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (AddMonoidHom.mk' (residueAction D T 1 g) (residueAction_add hT 1 g)) t.val x

end B0198.Moment.Means
