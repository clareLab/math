module

public import B0198.Moment.Defs
public import B0198.RamifiedCharacters.Algebra.OpenLattice
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
import Mathlib.Algebra.Ring.Int.Units

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem lattice_add (hT : IsStableLattice D.ρ T) {x y : Space D.n} (hx : x ∈ T)
    (hy : y ∈ T) : x + y ∈ T := by
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  exact B0198.RamifiedCharacters.lattice_add_mem M hx hy

theorem lattice_smul (hT : IsStableLattice D.ρ T) {r : ℚ_[2]} (hr : ‖r‖ ≤ 1) {x : Space D.n}
    (hx : x ∈ T) : r • x ∈ T := by
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  exact B0198.RamifiedCharacters.lattice_smul_mem M hr hx

theorem lattice_zero (hT : IsStableLattice D.ρ T) : (0 : Space D.n) ∈ T := by
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  exact ⟨0, fun i => by simp, map_zero M⟩

theorem lattice_neg (hT : IsStableLattice D.ρ T) {x : Space D.n} (hx : x ∈ T) : -x ∈ T := by
  have h := lattice_smul hT (r := -1) (by simp) hx
  simpa using h

theorem mem_lat_iff (hT : IsStableLattice D.ρ T) (x : Space D.n) : x ∈ Lat D T ↔ x ∈ T := by
  refine ⟨fun hx => ?_, fun hx => AddSubgroup.subset_closure hx⟩
  change x ∈ AddSubgroup.closure T at hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact hy
  | zero => exact lattice_zero hT
  | add y z _ _ hy hz => exact lattice_add hT hy hz
  | neg y _ hy => exact lattice_neg hT hy

theorem lat_smul (hT : IsStableLattice D.ρ T) {r : ℚ_[2]} (hr : ‖r‖ ≤ 1) {x : Space D.n}
    (hx : x ∈ Lat D T) : r • x ∈ Lat D T :=
  (mem_lat_iff hT _).2 (lattice_smul hT hr ((mem_lat_iff hT _).1 hx))

theorem lat_stable (hT : IsStableLattice D.ρ T) (g : Gal(D.L/D.F)) {x : Space D.n}
    (hx : x ∈ Lat D T) : D.ρ g x ∈ Lat D T :=
  (mem_lat_iff hT _).2 (hT.2 g x ((mem_lat_iff hT _).1 hx))

theorem norm_unit_le_one (u : ℤˣ) : ‖((u : ℤ) : ℚ_[2])‖ ≤ 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem twist_mem_lat (hT : IsStableLattice D.ρ T) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    {x : Space D.n} (hx : x ∈ Lat D T) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g x ∈ Lat D T :=
  lat_smul hT (norm_unit_le_one _) (lat_stable hT g hx)

theorem two_pow_smul (k : ℕ) (y : Space D.n) : (2 ^ k : ℕ) • y = (2 : ℚ_[2]) ^ k • y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[2]]
  norm_num

theorem mem_scaled_iff (k : ℕ) (x : Space D.n) :
    x ∈ scaled D T k ↔ ∃ y ∈ Lat D T, x = (2 : ℚ_[2]) ^ k • y := by
  unfold scaled
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, two_pow_smul k y⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, two_pow_smul k y⟩

theorem lat_two_pow_smul (k : ℕ) {y : Space D.n} (hy : y ∈ Lat D T) :
    (2 : ℚ_[2]) ^ k • y ∈ Lat D T := by
  rw [← two_pow_smul]
  exact AddSubgroup.nsmul_mem _ hy _

theorem scaled_le_lat (k : ℕ) : scaled D T k ≤ Lat D T := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_scaled_iff k x).1 hx
  exact lat_two_pow_smul k hy

theorem scaled_mono {k l : ℕ} (h : l ≤ k) : scaled D T k ≤ scaled D T l := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_scaled_iff k x).1 hx
  refine (mem_scaled_iff l _).2 ⟨(2 : ℚ_[2]) ^ (k - l) • y, lat_two_pow_smul _ hy, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem scaled_smul_mem (k m : ℕ) {x : Space D.n} (hx : x ∈ scaled D T k) :
    (2 : ℚ_[2]) ^ m • x ∈ scaled D T (k + m) := by
  obtain ⟨y, hy, rfl⟩ := (mem_scaled_iff k x).1 hx
  exact (mem_scaled_iff _ _).2 ⟨y, hy, by rw [smul_smul, ← pow_add, Nat.add_comm m k]⟩

theorem scaled_stable (hT : IsStableLattice D.ρ T) (k : ℕ) (g : Gal(D.L/D.F)) {x : Space D.n}
    (hx : x ∈ scaled D T k) : D.ρ g x ∈ scaled D T k := by
  obtain ⟨y, hy, rfl⟩ := (mem_scaled_iff k x).1 hx
  exact (mem_scaled_iff _ _).2 ⟨D.ρ g y, lat_stable hT g hy, map_smul _ _ _⟩

theorem twist_scaled (hT : IsStableLattice D.ρ T) (k : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) {x : Space D.n} (hx : x ∈ scaled D T k) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g x ∈ scaled D T k := by
  change ((quadraticCharacter D.L a g : ℤ) : ℚ_[2]) • D.ρ g x ∈ scaled D T k
  rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h | h <;> rw [h]
  · simpa using scaled_stable hT k g hx
  · simpa using neg_mem (scaled_stable hT k g hx)

theorem isOpen_scaled (hT : IsStableLattice D.ρ T) (k : ℕ) :
    IsOpen (scaled D T k : Set (Space D.n)) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  obtain ⟨-, -, ho⟩ := B0198.RamifiedCharacters.open_lattice 2 D.n M
  convert ho k using 1
  ext x
  rw [SetLike.mem_coe, mem_scaled_iff, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, ?_, by norm_num⟩
    have h := (mem_lat_iff hT y).1 hy
    rw [hM] at h
    exact h
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, ?_, by norm_num⟩
    exact AddSubgroup.subset_closure (by rw [hM]; exact hy)

theorem toResidue_eq_iff (k : ℕ) (y z : Lat D T) :
    toResidue D T k y = toResidue D T k z ↔ (z : Space D.n) - y ∈ scaled D T k := by
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem toResidue_eq_zero_iff (k : ℕ) (y : Lat D T) :
    toResidue D T k y = 0 ↔ (y : Space D.n) ∈ scaled D T k := by
  unfold toResidue
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem toResidue_add (k : ℕ) (y z : Lat D T) :
    toResidue D T k (y + z) = toResidue D T k y + toResidue D T k z := rfl

theorem exists_toResidue (k : ℕ) (x : Residue D T k) : ∃ y, x = toResidue D T k y := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨y, hy.symm⟩

theorem residueAction_toResidue (hT : IsStableLattice D.ρ T) (k : ℕ) (g : Gal(D.L/D.F))
    (y : Lat D T) :
    residueAction D T k g (toResidue D T k y) =
      toResidue D T k ⟨D.ρ g y, lat_stable hT g y.2⟩ := by
  obtain ⟨y', z', e1, e2, e3⟩ := Classical.epsilon_spec (p := fun x' => ∃ y' z' : Lat D T,
    toResidue D T k y = toResidue D T k y' ∧ x' = toResidue D T k z' ∧
      (z' : Space D.n) = D.ρ g y') ⟨_, y, ⟨D.ρ g y, lat_stable hT g y.2⟩, rfl, rfl, rfl⟩
  have e4 : residueAction D T k g (toResidue D T k y) = toResidue D T k z' := e2
  rw [e4, toResidue_eq_iff]
  rw [toResidue_eq_iff] at e1
  have h5 : D.ρ g ((y : Space D.n) - y') ∈ scaled D T k :=
    scaled_stable hT k g (by rw [← neg_sub]; exact neg_mem e1)
  rw [map_sub] at h5
  change D.ρ g y - (z' : Space D.n) ∈ scaled D T k
  rw [e3]
  exact h5

theorem twistedAction_toResidue (hT : IsStableLattice D.ρ T) (k : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (y : Lat D T) :
    twistedAction D T k a g (toResidue D T k y) =
      toResidue D T k ⟨B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y,
        twist_mem_lat hT a g y.2⟩ := by
  unfold twistedAction
  rw [residueAction_toResidue hT]
  unfold toResidue
  rw [← QuotientAddGroup.mk_zsmul]
  congr 1

theorem residueMap_toResidue {k l : ℕ} (h : l ≤ k) (y : Lat D T) :
    residueMap D T k l (toResidue D T k y) = toResidue D T l y := by
  obtain ⟨y', e1, e2⟩ := Classical.epsilon_spec (p := fun x' => ∃ y' : Lat D T,
    toResidue D T k y = toResidue D T k y' ∧ x' = toResidue D T l y') ⟨_, y, rfl, rfl⟩
  have e3 : residueMap D T k l (toResidue D T k y) = toResidue D T l y' := e2
  rw [e3, toResidue_eq_iff]
  rw [toResidue_eq_iff] at e1
  rw [← neg_sub]
  exact neg_mem (scaled_mono h e1)

theorem coe_two_pow_nsmul (m : ℕ) (y : Lat D T) :
    ((2 ^ m • y : Lat D T) : Space D.n) = (2 : ℚ_[2]) ^ m • (y : Space D.n) := by
  rw [AddSubgroup.coe_nsmul, two_pow_smul]

theorem scaleResidue_toResidue (k m : ℕ) (y : Lat D T) :
    scaleResidue D T k m (toResidue D T k y) = toResidue D T (k + m) (2 ^ m • y) := by
  obtain ⟨y', e1, e2⟩ := Classical.epsilon_spec (p := fun x' => ∃ y' : Lat D T,
    toResidue D T k y = toResidue D T k y' ∧ x' = toResidue D T (k + m) (2 ^ m • y'))
    ⟨_, y, rfl, rfl⟩
  have e3 : scaleResidue D T k m (toResidue D T k y) = toResidue D T (k + m) (2 ^ m • y') := e2
  rw [e3, toResidue_eq_iff, coe_two_pow_nsmul, coe_two_pow_nsmul, ← smul_sub]
  rw [toResidue_eq_iff] at e1
  have h := scaled_smul_mem k m (neg_mem e1)
  rwa [neg_sub] at h

theorem embed_toResidue (j : ℕ) (y : Lat D T) :
    embed D T j (toResidue D T 3 y) = toResidue D T (j + 3) (2 ^ j • y) := by
  obtain ⟨y', e1, e2⟩ := Classical.epsilon_spec (p := fun x' => ∃ y' : Lat D T,
    toResidue D T 3 y = toResidue D T 3 y' ∧ x' = toResidue D T (j + 3) (2 ^ j • y'))
    ⟨_, y, rfl, rfl⟩
  have e3 : embed D T j (toResidue D T 3 y) = toResidue D T (j + 3) (2 ^ j • y') := e2
  rw [e3, toResidue_eq_iff, coe_two_pow_nsmul, coe_two_pow_nsmul, ← smul_sub]
  rw [toResidue_eq_iff] at e1
  have h := scaled_smul_mem 3 j (neg_mem e1)
  rwa [neg_sub, Nat.add_comm 3 j] at h

end B0198.Moment
