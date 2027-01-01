module

public import B0198.RamifiedCharacters.Core.FirstMomentAssembly
public import Mathlib.Algebra.Module.Hom
import Mathlib.FieldTheory.Galois.Infinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

def FewSmallPrimes (D : Datum) (X : ℕ) (a : SquareClass D.F) : Prop :=
  ((({p | p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a)) ∧
    primeNorm p ≤ Real.exp (bOf X ^ 8)} : Set (PrimeIdeal D.F)).ncard : ℕ) : ℝ) ≤
      bOf X ^ (1 / 10 : ℝ)

theorem isOpen_of_mul_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : IsOpen (N : Set G)) (S : Set G)
    (h : ∀ g ∈ S, ∀ n ∈ N, g * n ∈ S) : IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hopen : IsOpen ((fun x => g * x) '' (N : Set G)) := isOpenMap_mul_left g _ hN
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨1, N.one_mem, mul_one g⟩) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact h g hg n hn

variable {D : Datum}

theorem detection_count
    (hdet : Arith.FrobeniusDetection) (hS : D.S ⊆ enlargedSet D) (K : IntermediateField D.F D.L)
    (hKf : FiniteDimensional D.F K) (hKg : IsGalois D.F K) {U : Type} [AddCommGroup U]
    [Module (ZMod 2) U] [Finite U] (act : Gal(D.L/D.F) → U → U)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (h0 : ∀ g, act g 0 = 0) (hadd : ∀ g x y, act g (x + y) = act g x + act g y)
    (N : Subgroup Gal(D.L/D.F)) (hN : IsOpen (N : Set Gal(D.L/D.F)))
    (hNtriv : ∀ g ∈ N, ∀ x, act g x = x) (hKN : K.fixingSubgroup ≤ N)
    (hin : ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D →
      (primeAbove D.L p).inertia Gal(D.L/D.F) ≤ N) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧ ∀ᶠ X : ℕ in atTop,
      ({a | a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ FewSmallPrimes D X a ∧
        DetectionEvent D K act X a}.ncard : ℝ) ≤ C₁ * X * Real.exp (-c * bOf X) := by
  let inst : DistribMulAction Gal(D.L/D.F) U :=
    { smul := act, one_smul := h1, mul_smul := hmul, smul_zero := h0, smul_add := hadd }
  have hopen : ∀ x : U, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) :=
    fun x => isOpen_of_mul_mem N hN _ fun g hg n hn => by
      show act (g * n) x = x
      rw [hmul, hNtriv n hn x]
      exact hg
  obtain ⟨c, C₁, hc, hC, hev⟩ := hdet D.F D.L (enlargedSet D) (fun p hp => hS (D.dyadic p hp))
    K hKf hKg U hopen (fun g hg x => hNtriv g (hKN hg) x)
    (fun p hp g hg x => hNtriv g (hin p hp hg) x) (selPhi D.L) (fun p => (selPhi_spec p).1)
  refine ⟨c, C₁, hc, hC, ?_⟩
  filter_upwards [hev] with X hX
  exact hX

theorem residueAction_eq_of_mem {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D T).fixingSubgroup) (x : Residue D T 1) :
    residueAction D T 1 g x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  rw [residueAction_toResidue hT, toResidue_eq_iff]
  have h := (mem_fixingSubgroup_residualField_iff hT g).1 hg y y.2
  rw [← neg_sub]
  exact neg_mem h

theorem residueAction_one_of_stable {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (x : Residue D T 1) : residueAction D T 1 1 x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  rw [residueAction_toResidue hT]
  congr 1
  exact Subtype.ext (by simp)

theorem residueAction_mul {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (g h : Gal(D.L/D.F)) (x : Residue D T 1) :
    residueAction D T 1 (g * h) x = residueAction D T 1 g (residueAction D T 1 h x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  rw [residueAction_toResidue hT, residueAction_toResidue hT, residueAction_toResidue hT]
  congr 1
  exact Subtype.ext (by simp [map_mul])

theorem residueAction_add {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (g : Gal(D.L/D.F)) (x x' : Residue D T 1) :
    residueAction D T 1 g (x + x') = residueAction D T 1 g x + residueAction D T 1 g x' := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  obtain ⟨y', rfl⟩ := exists_toResidue 1 x'
  rw [← toResidue_add, residueAction_toResidue hT, residueAction_toResidue hT,
    residueAction_toResidue hT, ← toResidue_add]
  congr 1
  exact Subtype.ext (by simp)

theorem isGalois_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    IsGalois D.F (residualField D T) :=
  isGalois_of_mem_nhds (S := {g | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1})
    (Filter.mem_of_superset ((isOpen_reductionKernel hT 1).mem_nhds (one_mem _))
      fun g hg => (mem_reductionKernel hT 1 g).1 hg)
    fun g hg h => (mem_reductionKernel hT 1 _).1
      (reductionKernel_conj hT 1 ((mem_reductionKernel hT 1 g).2 hg) h)

theorem inertia_le_fixingSubgroup {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (hS : D.S ⊆ enlargedSet D) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) :
    (primeAbove D.L p).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hρ : D.ρ g = 1 := D.unram p (fun h => hp (hS h)) _ over.1 over.2 g hg
  refine (mem_fixingSubgroup_residualField_iff hT g).2 fun y _ => ?_
  have e : D.ρ g y - y = 0 := by
    rw [hρ]
    simp
  rw [e]
  exact zero_mem _

theorem fixingSubgroup_referenceField_le {d : LowDatum D} (hd : HasReferencePair d) :
    (referenceField d).fixingSubgroup ≤ (residualField D d.lattice).fixingSubgroup := by
  have : IsGalois D.F D.L := {}
  let H := Subgroup.closure (referenceKernel d)
  have hopen : IsOpen (H : Set Gal(D.L/D.F)) := Subgroup.isOpen_of_mem_nhds H
    (Filter.mem_of_superset (referenceKernel_mem_nhds d hd) Subgroup.subset_closure)
  have h2 : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hopen⟩
  show (IntermediateField.fixedField H).fixingSubgroup ≤ _
  rw [h2]
  exact (Subgroup.closure_le _).2 fun g hg => hg.2.2.2.1

theorem dual_apply {G U : Type} [Group G] [AddCommGroup U] (act : G → U → U)
    (hadd : ∀ g x y, act g (x + y) = act g x + act g y) (h0 : ∀ g, act g 0 = 0) (g : G)
    (l : U →+ ZMod 2) :
    ∀ x, (Classical.epsilon fun l' : U →+ ZMod 2 => ∀ x, l' x = l (act g⁻¹ x)) x =
      l (act g⁻¹ x) :=
  Classical.epsilon_spec (p := fun l' : U →+ ZMod 2 => ∀ x, l' x = l (act g⁻¹ x))
    ⟨l.comp { toFun := act g⁻¹, map_zero' := h0 g⁻¹, map_add' := hadd g⁻¹ }, fun _ => rfl⟩

theorem dual_laws {G U : Type} [Group G] [AddCommGroup U] (act : G → U → U)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (dact : G → (U →+ ZMod 2) → (U →+ ZMod 2)) (hd : ∀ g l x, dact g l x = l (act g⁻¹ x)) :
    (∀ l, dact 1 l = l) ∧ (∀ g h l, dact (g * h) l = dact g (dact h l)) ∧
      (∀ g, dact g 0 = 0) ∧ (∀ g l l', dact g (l + l') = dact g l + dact g l') := by
  refine ⟨fun l => AddMonoidHom.ext fun x => ?_, fun g h l => AddMonoidHom.ext fun x => ?_,
    fun g => AddMonoidHom.ext fun x => ?_, fun g l l' => AddMonoidHom.ext fun x => ?_⟩
  · rw [hd, inv_one, h1]
  · rw [hd, hd, hd, mul_inv_rev, hmul]
  · rw [hd]
    rfl
  · rw [hd, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hd, hd]

theorem dual_trivial {G U : Type} [Group G] [AddCommGroup U] (act : G → U → U)
    (dact : G → (U →+ ZMod 2) → (U →+ ZMod 2)) (hd : ∀ g l x, dact g l x = l (act g⁻¹ x))
    (N : Subgroup G) (hN : ∀ g ∈ N, ∀ x, act g x = x) : ∀ g ∈ N, ∀ l, dact g l = l :=
  fun g hg l => AddMonoidHom.ext fun x => by rw [hd, hN g⁻¹ (N.inv_mem hg) x]

theorem finite_addMonoidHom {U : Type} [AddCommGroup U] [Finite U] : Finite (U →+ ZMod 2) :=
  Finite.of_injective (fun l : U →+ ZMod 2 => (l : U → ZMod 2)) DFunLike.coe_injective

theorem column_eq_zero_of_mem (d : LowDatum D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) : d.column g = 0 := by
  have hT := lattice_stable d
  have h := (lowColumns_spec hT d.column).1 d.2.2
  have e := h.2.2 1 g hg
  rw [one_mul, column_one] at e
  exact e

theorem extendedAction_apply (d : LowDatum D) (g : Gal(D.L/D.F)) (s : Residue D d.lattice 1)
    (t : ZMod 2) : extendedAction d g (s, t) =
      (residueAction D d.lattice 1 g s + (if t = 0 then 0 else d.column g), t) := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  unfold extendedAction
  refine Prod.ext ?_ rfl
  show residueAction D d.lattice 1 g s + t • d.column g =
    residueAction D d.lattice 1 g s + (if t = 0 then 0 else d.column g)
  congr 1
  rcases h01 t with rfl | rfl
  · rw [show (if (0 : ZMod 2) = 0 then (0 : Residue D d.lattice 1) else d.column g) = 0 by
      simp]
    exact zero_smul (ZMod 2) (d.column g)
  · rw [show (if (1 : ZMod 2) = 0 then (0 : Residue D d.lattice 1) else d.column g) =
      d.column g by simp]
    exact one_smul (ZMod 2) (d.column g)

theorem extendedAction_laws (d : LowDatum D) :
    (∀ m, extendedAction d 1 m = m) ∧
    (∀ g h m, extendedAction d (g * h) m = extendedAction d g (extendedAction d h m)) ∧
    (∀ g, extendedAction d g 0 = 0) ∧
    (∀ g m m', extendedAction d g (m + m') = extendedAction d g m + extendedAction d g m') := by
  have hT := lattice_stable d
  have hcol := (lowColumns_spec hT d.column).1 d.2.2
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hvv : ∀ x : Residue D d.lattice 1, x + x = 0 := fun x => by
    calc x + x = x + -x := by rw [residue_neg]
      _ = 0 := add_neg_cancel x
  refine ⟨fun m => ?_, fun g h m => ?_, fun g => ?_, fun g m m' => ?_⟩
  · obtain ⟨s, t⟩ := m
    rw [extendedAction_apply, residueAction_one_of_stable hT, column_one]
    simp
  · obtain ⟨s, t⟩ := m
    rw [extendedAction_apply, extendedAction_apply, extendedAction_apply, residueAction_mul hT]
    rcases h01 t with rfl | rfl
    · simp
    · simp only [one_ne_zero, ite_false, hcol.2.1 g h, residueAction_add hT, Prod.mk.injEq,
        and_true]
      abel
  · show extendedAction d g (0, 0) = (0, 0)
    rw [extendedAction_apply, residueAction_zero_of_stable hT]
    simp
  · obtain ⟨s, t⟩ := m
    obtain ⟨s', t'⟩ := m'
    rw [Prod.mk_add_mk, extendedAction_apply, extendedAction_apply, extendedAction_apply,
      residueAction_add hT, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    rcases h01 t with rfl | rfl <;> rcases h01 t' with rfl | rfl
    · simp
    · simp only [zero_add, one_ne_zero, ite_false, ite_true, add_zero]
      abel
    · simp only [add_zero, one_ne_zero, ite_false, ite_true]
      abel
    · simp only [h11, one_ne_zero, ite_false, ite_true, add_zero]
      rw [add_add_add_comm, hvv (d.column g), add_zero]

theorem extendedAction_trivial (d : LowDatum D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d g m = m := by
  obtain ⟨s, t⟩ := m
  rw [extendedAction_apply, residueAction_eq_of_mem (lattice_stable d) hg,
    column_eq_zero_of_mem d hg]
  simp

theorem fewSmallPrimes_of_regular {Ks : List (IntermediateField D.F D.L)}
    {Is : List (ℝ → ℝ × ℝ)} {c₁ c₂ : ℝ} {X : ℕ} {a : SquareClass D.F}
    (ha : Arith.Regular (enlargedSet D) Ks Is c₁ c₂ X a) : FewSmallPrimes D X a := by
  have h := ha.2.1
  have e : ({p | p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a)) ∧
      primeNorm p ≤ Real.exp (bOf X ^ 8)} : Set (PrimeIdeal D.F)) =
      {p | (p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a))) ∧
        primeNorm p ≤ Real.exp (bOf X ^ 8)} := Set.ext fun p => and_assoc.symm
  unfold FewSmallPrimes
  rw [e]
  exact h

end B0198.Moment
