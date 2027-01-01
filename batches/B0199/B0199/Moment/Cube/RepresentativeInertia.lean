module

public import B0199.Moment.Cube.LabelInjectivity
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

theorem primeAbove_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (q : PrimeIdeal F) :
    (primeAbove L q).IsPrime ∧ (primeAbove L q).LiesOver q.asIdeal := by
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L)))
  exact Classical.epsilon_spec (p := fun P : Ideal (𝓞 L) => P.IsPrime ∧ P.LiesOver q.asIdeal)
    ⟨Q, hQ⟩

variable {D : Datum}

theorem inertia_le_decomposition (q : PrimeIdeal D.F) :
    inertiaAt D q ≤ decomposition D.L (.inl q) :=
  Ideal.inertia_le_stabilizer _

theorem rho_inertia {q : PrimeIdeal D.F} (hq : q ∉ D.S) {g : Gal(D.L/D.F)}
    (hg : g ∈ inertiaAt D q) : D.ρ g = 1 :=
  D.unram q hq _ (primeAbove_spec q).1
    (primeAbove_spec q).2 g hg

theorem localAllowed_inertia {T : Set (SpaceP D.p D.n)} {k : ℕ} {χ : PChar D.p D.F D.L}
    {q : PrimeIdeal D.F} (hq : q ∉ D.S) (hχ : ∀ g ∈ inertiaAt D q, χ.1 g = 1)
    {x : decomposition D.L (.inl q) → Residue D T k} (hx : x ∈ localAllowed D T k χ (.inl q))
    (g : decomposition D.L (.inl q)) (hg : (g : Gal(D.L/D.F)) ∈ inertiaAt D q) : x g = 0 := by
  obtain ⟨u, -, hnew, hu, hxu⟩ := hx
  have h0 := hnew (by exact hq)
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨y, hy⟩ := h0
  have hug : u.1 g = 0 := by
    have e1 := hy g
    rw [Submodule.subtype_apply] at e1
    rw [e1]
    simp [localTwistP, twistP, hχ _ hg, rho_inertia hq hg]
  rw [hxu g]
  have e : (⟨u.1 g, hu g⟩ : Lat D T) = 0 := Subtype.ext hug
  rw [e, Submodule.Quotient.mk_zero]

theorem isLocallyConstant_finsetSum {X M ι : Type} [TopologicalSpace X] [AddCommMonoid M]
    (s : Finset ι) (f : ι → X → M) (h : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact IsLocallyConstant.comp₂ (h i) ih fun a b => a + b

variable {d : LowDatum D} {m : ℕ}

theorem Shape.twistAt_spec (fr : Shape D d m) (x : ActiveTuple m D.F)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p]) (g : Gal(D.L/D.F)) :
    Multiplicative.toAdd ((fr.twistAt x).1 g) =
      Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g := by
  have hR := fun s => hsec (x s) (hx s).1 (hx s).2 1 rfl
  have hR1 : ∀ s, sectionScalar d (x s) 1 1 = 0 := fun s => by
    have e := (hR s).2.1 1 1
    rw [one_mul] at e
    exact (add_eq_left.mp e.symm)
  let f : Gal(D.L/D.F) →* Multiplicative (ZMod D.p) :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (fr.base.1 g) +
        ∑ s, fr.γ s * sectionScalar d (x s) 1 g)
      map_one' := by simp [hR1]
      map_mul' := fun a b => by
        rw [← ofAdd_add]
        congr 1
        rw [map_mul, toAdd_mul]
        simp only [(hR _).2.1 a b, mul_add, Finset.sum_add_distrib]
        abel }
  have hf : IsLocallyConstant f := by
    have h1 : IsLocallyConstant fun g => Multiplicative.toAdd (fr.base.1 g) :=
      fr.base.2.comp _
    have h2 := isLocallyConstant_finsetSum Finset.univ
      (fun s g => fr.γ s * sectionScalar d (x s) 1 g) fun s => (hR s).1.comp _
    exact (IsLocallyConstant.comp₂ h1 h2 fun a b => a + b).comp
      (fun a : ZMod D.p => Multiplicative.ofAdd a)
  exact Classical.epsilon_spec (p := fun χ : PChar D.p D.F D.L => ∀ g,
    Multiplicative.toAdd (χ.1 g) =
      Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g)
    ⟨⟨f, hf⟩, fun _ => rfl⟩ g

theorem Shape.twistAt_inertia (fr : Shape D d m) (x : ActiveTuple m D.F)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hadm : fr.IsAdmissible x)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hqZ : q ∉ fr.inactive) (hqx : ∀ s, q ≠ x s)
    {g : Gal(D.L/D.F)} (hg : g ∈ inertiaAt D q) : (fr.twistAt x).1 g = 1 := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hbase : fr.base.1 g = 1 := by
    by_contra hne
    have hmem : q ∈ supportSet D.p D.L (enlargedSet D) fr.base := ⟨hq, g, hg, hne⟩
    rw [hadm.2.2.2] at hmem
    exact hqZ hmem
  have hsum : ∀ s, sectionScalar d (x s) 1 g = 0 := fun s =>
    (hsec (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.1 q hq (hqx s) g hg
  have e := fr.twistAt_spec x hsec hx g
  simp only [hbase, hsum, mul_zero, Finset.sum_const_zero, add_zero, toAdd_one] at e
  exact toAdd_eq_zero.mp e

theorem Shape.representatives_vanish_inertia (fr : Shape D d m) (x : ActiveTuple m D.F)
    (hS : D.S ⊆ enlargedSet D) (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hadm : fr.IsAdmissible x) (k : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice k)
    (hθ : θ ∈ representatives D d.lattice k (fr.twistAt x)) (q : PrimeIdeal D.F)
    (hq : q ∉ enlargedSet D) (hqZ : q ∉ fr.inactive) (hqx : ∀ s, q ≠ x s) :
    ∀ g ∈ inertiaAt D q, θ g = 0 := fun g hg =>
  localAllowed_inertia (fun h => hq (hS h))
    (fun _ hg' => fr.twistAt_inertia x hsec hadm hq hqZ hqx hg') (hθ.2.2 (.inl q))
    ⟨g, inertia_le_decomposition q hg⟩ hg

end B0199.Moment.Cube
