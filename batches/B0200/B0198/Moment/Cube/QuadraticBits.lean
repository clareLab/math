module

public import B0198.Moment.Cube.PrefixUniqueness
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot
public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

section Characters

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

open scoped Classical in
theorem quadraticCharacter_eq_one_iff (a : SquareClass F) (g : Gal(L/F)) :
    quadraticCharacter L a g = 1 ↔ g (squareRoot L a) = squareRoot L a := by
  change (if g (squareRoot L a) = squareRoot L a then (1 : ℤˣ) else -1) = 1 ↔ _
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

theorem quadraticBit_eq_zero_iff (a : SquareClass F) (g : Gal(L/F)) :
    quadraticBit L a g = 0 ↔ quadraticCharacter L a g = 1 := by
  unfold quadraticBit
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

theorem quadraticBit_mul (a : SquareClass F) (g h : Gal(L/F)) :
    quadraticBit L a (g * h) = quadraticBit L a g + quadraticBit L a h := by
  unfold quadraticBit
  rw [map_mul]
  rcases Int.units_eq_one_or (quadraticCharacter L a g) with e | e <;>
    rcases Int.units_eq_one_or (quadraticCharacter L a h) with f | f <;>
    rw [e, f] <;> decide

theorem isLocallyConstant_quadraticCharacter (a : SquareClass F) :
    IsLocallyConstant (quadraticCharacter L a : Gal(L/F) → ℤˣ) := by
  set z := squareRoot L a
  have hopen := stabilizer_isOpen_of_isIntegral (K := F) (L := L) z
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ev : ∀ᶠ g' in nhds g, g⁻¹ * g' ∈ MulAction.stabilizer Gal(L/F) z :=
    Filter.Tendsto.eventually ((continuous_const.mul continuous_id).tendsto g)
      (hopen.mem_nhds (by simp))
  filter_upwards [ev] with g' hg'
  have e : g' z = g z := by
    have h := MulAction.mem_stabilizer_iff.mp hg'
    rw [mul_smul, inv_smul_eq_iff] at h
    simpa [AlgEquiv.smul_def] using h
  have key : ∀ x : Gal(L/F), quadraticCharacter L a x = 1 ↔ x z = z := fun x =>
    quadraticCharacter_eq_one_iff a x
  rcases Int.units_eq_one_or (quadraticCharacter L a g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (quadraticCharacter L a g') with h2 | h2
  · rw [h1, h2]
  · exact absurd ((key g').mpr (e.trans ((key g).mp h1))) (by rw [h2]; decide)
  · exact absurd ((key g).mpr (e.symm.trans ((key g').mp h2))) (by rw [h1]; decide)
  · rw [h1, h2]

theorem isLocallyConstant_quadraticBit (a : SquareClass F) :
    IsLocallyConstant (quadraticBit L a) :=
  (isLocallyConstant_quadraticCharacter a).comp fun u => if u = 1 then (0 : ZMod 2) else 1

theorem quadraticCharacter_inertia_of_even (a : SquareClass F) (q : PrimeIdeal F)
    (hq : (2 : 𝓞 F) ∉ q.asIdeal) (he : Even (ord q (Quotient.out a))) {g : Gal(L/F)}
    (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) : quadraticCharacter L a g = 1 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  exact (quadraticCharacter_eq_one_iff a g).mpr
    (B0198.RamifiedCharacters.unramified_square_root F L q (primeAbove L q) hq hP hl
      (Quotient.out a) (even_iff_two_dvd.mp he) (squareRoot L a) (squareRoot_sq L a) g hg)

theorem exists_squareClass_of_character (χ : Gal(L/F) → ZMod 2) (hc : IsLocallyConstant χ)
    (hm : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ c : SquareClass F, ∀ g, quadraticBit L c g = χ g := by
  let : TopologicalSpace B0198.RamifiedCharacters.Binary := ⊥
  have : DiscreteTopology B0198.RamifiedCharacters.Binary := ⟨rfl⟩
  obtain ⟨e, he⟩ := B0198.RamifiedCharacters.quadratic_kummer F L two_ne_zero
  let χ' : B0198.RamifiedCharacters.QuadraticCharacter F L :=
    ⟨χ, hc.continuous, hm, fun g hg => absurd hg (Set.notMem_empty g)⟩
  refine ⟨e χ', fun g => ?_⟩
  obtain ⟨z, hz, hzg⟩ := (he χ' (Quotient.out (e χ'))).mp (QuotientGroup.out_eq' (e χ')).symm
  have hsq : squareRoot L (e χ') ^ 2 = z ^ 2 := by rw [squareRoot_sq, hz]
  have hfix : g (squareRoot L (e χ')) = squareRoot L (e χ') ↔ g z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> rw [h]
    rw [map_neg, neg_inj]
  rcases zmod_two_cases (χ g) with h0 | h1
  · rw [h0, quadraticBit_eq_zero_iff, quadraticCharacter_eq_one_iff, hfix]
    exact (hzg g).mpr h0
  · have hne : ¬ quadraticCharacter L (e χ') g = 1 := by
      rw [quadraticCharacter_eq_one_iff, hfix]
      intro hz'
      have h2 := (hzg g).mp hz'
      change χ g = 0 at h2
      rw [h1] at h2
      exact one_ne_zero h2
    rw [h1]
    simp [quadraticBit, hne]

end Characters

theorem isLocallyConstant_finset_sum {X ι M : Type} [TopologicalSpace X] [AddCommMonoid M]
    (s : Finset ι) (f : ι → X → M) (h : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {D : Datum}

theorem not_mem_enlargedSet_of_mem_candidates {k X : ℕ} {e : GridRecord D k}
    {p : PrimeIdeal D.F} (h : p ∈ candidates D k X e) : p ∉ enlargedSet D := h.1

theorem odd_of_not_mem_enlargedSet (hS : IsEnlargedSet D (enlargedSet D)) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hp (hS.1 (D.dyadic p h))

theorem sectionScalar_spec (d : LowDatum D) (hsec : IsSectionData d (sectionData d))
    (p : PrimeIdeal D.F) (hp : (2 : 𝓞 D.F) ∉ p.asIdeal) (hpS : p ∉ enlargedSet D) :
    IsLocallyConstant (sectionScalar d p 1) ∧
      (∀ g h, sectionScalar d p 1 (g * h) = sectionScalar d p 1 g + sectionScalar d p 1 h) ∧
      sectionScalar d p 1 (selTau D.L p) = 1 ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionScalar d p 1 g = 0 :=
  hsec.2.2.2.2.1 p hp hpS 1 rfl

theorem representative_inertia_eq_zero (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    {θ : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    (q : PrimeIdeal D.F) (hqS : q ∉ D.S) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F))
    (hχ : quadraticCharacter D.L a g = 1) : θ g = 0 := by
  obtain ⟨u, -, hnew, hu, hθu⟩ := hθ.2.2 (.inl q)
  have h0 := hnew hqS
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨x, hx⟩ := h0
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hgd : g ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hg
  have hx' : u.1 ⟨g, hgd⟩ = _ := hx ⟨g, hgd⟩
  have hug : u.1 ⟨g, hgd⟩ = 0 := by
    rw [hx']
    simp only [localTwist, twist, MonoidHom.comp_apply,
      Subgroup.coe_subtype, hχ, Units.val_one, Int.cast_one, one_smul,
      D.unram q hqS _ hP hl g hg, one_apply_eq_self, sub_self]
  have e : θ g = _ := hθu ⟨g, hgd⟩
  have hz : (⟨u.1 ⟨g, hgd⟩, hu ⟨g, hgd⟩⟩ : Lat D d.lattice) = 0 := Subtype.ext hug
  rw [e, hz]
  exact QuotientAddGroup.mk_zero _

namespace CubeFrame

variable (fr : CubeFrame D)

theorem twistAt_spec (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) (t : ActiveTuple fr.k D.F)
    (ht : fr.IsAdmissible t) (g : Gal(D.L/D.F)) :
    quadraticBit D.L (fr.twistAt t) g = quadraticBit D.L fr.base g +
      ∑ i, sectionScalar fr.d (t.1 i) 1 g + sectionScalar fr.d t.2.1 1 g +
        sectionScalar fr.d t.2.2 1 g := by
  have spec : ∀ p, p ∉ enlargedSet D → IsLocallyConstant (sectionScalar fr.d p 1) ∧
      ∀ g h, sectionScalar fr.d p 1 (g * h) = sectionScalar fr.d p 1 g +
        sectionScalar fr.d p 1 h := fun p hp =>
    ⟨(sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).1,
      (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp) hp).2.1⟩
  have hpre : ∀ i, t.1 i ∉ enlargedSet D := fun i =>
    not_mem_enlargedSet_of_mem_candidates (ht.1 i)
  have hA := spec _ (not_mem_enlargedSet_of_mem_candidates ht.2.1)
  have hB := spec _ (not_mem_enlargedSet_of_mem_candidates ht.2.2.1)
  have hmul : ∀ i g h, sectionScalar fr.d (t.1 i) 1 (g * h) =
      sectionScalar fr.d (t.1 i) 1 g + sectionScalar fr.d (t.1 i) 1 h := fun i =>
    (spec _ (hpre i)).2
  obtain ⟨c, hc⟩ := exists_squareClass_of_character (L := D.L)
    (fun g => quadraticBit D.L fr.base g + ∑ i, sectionScalar fr.d (t.1 i) 1 g +
      sectionScalar fr.d t.2.1 1 g + sectionScalar fr.d t.2.2 1 g)
    ((((isLocallyConstant_quadraticBit fr.base).add (isLocallyConstant_finset_sum _ _
      fun i _ => (spec _ (hpre i)).1)).add hA.1).add hB.1)
    (by
      intro g h
      simp only [quadraticBit_mul, hmul, hA.2, hB.2, Finset.sum_add_distrib]
      ring)
  exact Classical.epsilon_spec (p := fun a : SquareClass D.F => ∀ g, quadraticBit D.L a g =
    quadraticBit D.L fr.base g + ∑ i, sectionScalar fr.d (t.1 i) 1 g +
      sectionScalar fr.d t.2.1 1 g + sectionScalar fr.d t.2.2 1 g) ⟨c, hc⟩ g

theorem quadraticCharacter_twistAt_selTau (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) (t : ActiveTuple fr.k D.F)
    (ht : fr.IsAdmissible t) (q : PrimeIdeal D.F) (hq : (2 : 𝓞 D.F) ∉ q.asIdeal)
    (hqS : q ∉ enlargedSet D) (hqi : q ∉ fr.inactive) (hq0 : ∀ i, q ≠ t.1 i)
    (hqA : q ≠ t.2.1) (hqB : q ≠ t.2.2) :
    quadraticCharacter D.L (fr.twistAt t) (selTau D.L q) = 1 := by
  have hin := (selTau_spec (L := D.L) q hq).1
  have zero : ∀ p, p ∉ enlargedSet D → q ≠ p → sectionScalar fr.d p 1 (selTau D.L q) = 0 :=
    fun p hp hqp => (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp)
      hp).2.2.2 q hqS hqp _ hin
  have hbase : quadraticBit D.L fr.base (selTau D.L q) = 0 := by
    rw [quadraticBit_eq_zero_iff]
    refine quadraticCharacter_inertia_of_even _ q hq ?_ hin
    by_contra hodd
    apply hqi
    have hmem : q ∈ oddSupport (enlargedSet D) fr.base := ⟨hqS, hodd⟩
    rw [ht.2.2.2.2] at hmem
    exact Finset.mem_coe.mp hmem
  rw [← quadraticBit_eq_zero_iff, fr.twistAt_spec hS hsec t ht, hbase,
    zero _ (not_mem_enlargedSet_of_mem_candidates ht.2.1) hqA,
    zero _ (not_mem_enlargedSet_of_mem_candidates ht.2.2.1) hqB,
    Finset.sum_eq_zero fun i _ =>
      zero _ (not_mem_enlargedSet_of_mem_candidates (ht.1 i)) (hq0 i)]
  simp

end CubeFrame

end B0198.Moment.Cube
