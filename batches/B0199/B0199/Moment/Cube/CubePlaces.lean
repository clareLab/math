module

public import B0199.Moment.Cube.CubePhaseSum
public import B0199.Moment.Cube.TableAgreement
public import B0199.Moment.Cube.Conditions

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem prefixActionP_trivial {t : ℕ} {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {g : Gal(D.L/D.F)}
    (hη : ∀ i, η i g = 0) (hρ : ∀ x, residueAct D d.lattice 1 g x = x)
    (f : PrefixRingP D d.lattice t) : prefixActionP D d.lattice η g f = f := by
  have hp : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  funext J
  unfold prefixActionP
  rw [Finset.sum_eq_single ∅]
  · rw [Finset.prod_empty, ZMod.val_one, one_smul, sdiff_empty, hρ]
  · intro I _ hI
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    rw [Finset.prod_eq_zero hi (hη i), ZMod.val_zero, zero_smul]
  · intro h
    exact absurd (Finset.empty_mem_powerset J) h

variable {Q : CubeData D d m} {K : ControlData D d m}

theorem prefix_vanish_of_split {E : Set Gal(D.L/D.F)} (hK : IsControlP Q E K)
    {q : PrimeIdeal D.F} (hs : IsSplitIn (prefixFieldP d Q.prefixDifferences K.F) q) :
    ∀ g ∈ decomposition D.L (.inl q), K.F g = 0 := by
  have hT := lattice_stable d
  have hPP := hK.1
  have hη1 : ∀ i, Q.prefixDifferences i 1 = 0 := fun i => by
    have e := Local.eta_add Q (.inl i) 1 1
    rw [one_mul] at e
    exact (add_eq_left.mp e.symm)
  have hηinv : ∀ i g, Q.prefixDifferences i g = 0 → Q.prefixDifferences i g⁻¹ = 0 :=
    fun i g hg => by
      have e := Local.eta_add Q (.inl i) g g⁻¹
      rw [mul_inv_cancel] at e
      change Q.η (.inl i) 1 = Q.η (.inl i) g + Q.η (.inl i) g⁻¹ at e
      change Q.η (.inl i) g = 0 at hg
      change Q.η (.inl i) g⁻¹ = 0
      have h1 := hη1 i
      change Q.η (.inl i) 1 = 0 at h1
      rw [h1, hg, zero_add] at e
      exact e.symm
  have hF1 : K.F 1 = 0 := by
    have e := hPP.2.1 1 1
    rw [one_mul, prefixActionP_trivial hη1 (residueAct_one d.lattice)] at e
    exact (add_eq_left.mp e.symm)
  let S : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | g ∈ residualSubgroup d.lattice ∧ (∀ i, Q.prefixDifferences i g = 0) ∧
        K.F g = 0}
      mul_mem' := by
        rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
        refine ⟨mul_mem hg1 hh1, fun i => ?_, ?_⟩
        · change Q.η (.inl i) (g * h) = 0
          rw [Local.eta_add]
          exact (congrArg₂ (· + ·) (hg2 i) (hh2 i)).trans (add_zero 0)
        · rw [hPP.2.1, hg3, hh3, zero_add, prefixActionP_trivial hg2 hg1.1]
      one_mem' := ⟨one_mem _, hη1, hF1⟩
      inv_mem' := by
        rintro g ⟨hg1, hg2, hg3⟩
        have hi : ∀ i, Q.prefixDifferences i g⁻¹ = 0 := fun i => hηinv i g (hg2 i)
        refine ⟨inv_mem hg1, hi, ?_⟩
        have e := hPP.2.1 g g⁻¹
        rw [mul_inv_cancel, hF1, hg3, zero_add, prefixActionP_trivial hg2 hg1.1] at e
        exact e.symm }
  have hclosed : IsClosed (S : Set Gal(D.L/D.F)) := by
    have h1 : IsClosed (residualSubgroup d.lattice : Set Gal(D.L/D.F)) := by
      rw [← fixingSubgroup_residualField hT]
      have := finiteDimensional_residualField hT
      exact (residualField D d.lattice).fixingSubgroup_isClosed
    have h2 : ∀ i, IsClosed {g : Gal(D.L/D.F) | Q.prefixDifferences i g = 0} := fun i =>
      (eta_locallyConstant Q (.inl i)).isClosed_fiber 0
    have h3 : IsClosed {g : Gal(D.L/D.F) | K.F g = 0} := hPP.1.isClosed_fiber 0
    have e : (S : Set Gal(D.L/D.F)) = (residualSubgroup d.lattice : Set Gal(D.L/D.F)) ∩
        ((⋂ i, {g | Q.prefixDifferences i g = 0}) ∩ {g | K.F g = 0}) := by
      ext g
      simp [S]
    rw [e]
    exact h1.inter ((isClosed_iInter h2).inter h3)
  have hX : {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
      (∀ i, Q.prefixDifferences i g = 0) ∧ K.F g = 0} ⊆ S := by
    rintro g ⟨hg1, hg2, hg3⟩
    rw [fixingSubgroup_residualField hT] at hg1
    exact ⟨hg1, hg2, hg3⟩
  intro g hg
  exact (fixingSubgroup_fixedField_le hclosed hX (hs g hg)).2.2

def cornerOf (ε : Fin (m - 2) → Bool) (μ ν : Bool) : Algebra.Cube (Position m) :=
  fun s => Sum.elim ε (fun j => if j = 0 then μ else ν) s

theorem prefixTuple_eq {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple m F)
    (ε : Fin (m - 2) → Bool) (μ ν : Bool) :
    prefixTuple (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i)) (if μ then t₁ (posA m) else
      t₀ (posA m)) (if ν then t₁ (posB m) else t₀ (posB m)) ε =
      cubeCorner t₀ t₁ (cornerOf ε μ ν) := by
  funext s
  rcases s with i | j
  · simp only [prefixTuple, cubeCorner, cornerOf, Sum.elim_inl]
    by_cases h : ε i = true <;> simp [h]
  · fin_cases j <;> simp [prefixTuple, cubeCorner, cornerOf, posA, posB]

variable {fr : Shape D d m} {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}

theorem cube_places (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hPC : PrefixControlP) (hm : 3 ≤ m) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (hK : IsControlP Q ↑fr.separators K) (h1 : Q.inactive = fr.inactive)
    (h2 : ∀ s ν, Q.cand s ν = if ν then t₁ s else t₀ s) (h4 : Q.η = fr.difference t₀ t₁)
    (h6 : ∀ ε, Q.χ ε = fr.twistAt (cubeCorner t₀ t₁ ε))
    (hℓ : ∃ ℓ, ∀ ε, fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (Q.c ε) = ℓ) :
    (∀ v : B0198.Arithmetic.Place D.F, (∀ ν, v ≠ .inl (Q.secondEnd ν)) →
      ∃ kind, IsPlaceOf Q kind v ∧ ColourHyp K v kind ∧ TableHyp Q v kind) ∧
    ∀ ν, ColourHyp K (.inl (Q.secondEnd ν)) (.secondEnd ν) := by
  classical
  have hsec := (hsecs D d).2.2.2.2.1
  have hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε) := fun ε => (hsat ε).1
  have hrec := (hsat fun _ => false).2.1
  have htab : ∀ ε, fr.table (cubeCorner t₀ t₁ ε) = spec.table := fun ε => (hsat ε).2.2.1
  have hsplit : ∀ μ ν, IsSplitIn (prefixFieldP d Q.prefixDifferences K.F) (Q.cand (posA m) μ) ∧
      IsSplitIn (prefixFieldP d Q.prefixDifferences K.F) (Q.cand (posB m) ν) := by
    intro μ ν
    have ePairs : Q.prefixPairs = fun i => (t₀ (.inl i), t₁ (.inl i)) := by
      funext i
      simp [CubeData.prefixPairs, h2]
    have eDiff : Q.prefixDifferences =
        fr.prefixDifference (fun i => t₀ (.inl i)) (fun i => t₁ (.inl i)) := by
      funext i g
      simp only [CubeData.prefixDifferences, h4]
      rfl
    have hpp := hK.1
    rw [ePairs, eDiff] at hpp
    have hsat' : ∀ ε, fr.SatisfiesFixed spec (prefixTuple (fun i => t₀ (.inl i))
        (fun i => t₁ (.inl i)) (Q.cand (posA m) μ) (Q.cand (posB m) ν) ε) := by
      intro ε
      rw [h2, h2, prefixTuple_eq]
      exact hsat _
    have key := (hPC D d m fr spec _ _ _ _ hm (fun i => hne _) hsat').2 K.F hpp
    rw [eDiff]
    exact key
  have hcand_ne : ∀ s s' ν ν', (s, ν) ≠ (s', ν') → Q.cand s ν ≠ Q.cand s' ν' :=
    fun s s' ν ν' h e => h (Q.cand_injective e)
  have hηzero : ∀ s (g : Gal(D.L/D.F)), (Q.χ (Function.update (fun _ => false) s true)).1 g =
      (Q.χ fun _ => false).1 g → Q.η s g = 0 := by
    intro s g hg
    have e := Q.char_eq (Function.update (fun _ => false) s true) g
    rw [Shape.cornerSet_single, Finset.sum_singleton, hg] at e
    exact (add_eq_left.mp e.symm)
  have colA : ∀ v, (IsOld (enlargedSet D) v ∨ (∃ q ∈ Q.inactive, v = .inl q) ∨
      ∃ i ν, v = .inl (Q.cand (.inl i) ν)) →
      ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0 := hK.2.2.2.2.2.2.2.2.1
  have colB : ∀ ν, ColourHyp K (.inl (Q.secondEnd ν)) (.secondEnd ν) := by
    intro ν
    refine ⟨prefix_vanish_of_split hK (hsplit ν ν).2, fun q hq k hk => ?_⟩
    have hq' : q = Q.cand (posB m) ν := (Sum.inl.inj hq).symm
    subst hq'
    have hZ := hK.2.2.2.2.2.2.2.2.2.1 (Q.cand (posB m) ν) (Q.cand_not_enlarged _ _)
      (fun μ => hcand_ne _ _ _ _ (by simp [posA, posB])) k hk
    exact congrArg Prod.fst hZ
  refine ⟨fun v hv => ?_, colB⟩
  by_cases hα : IsOld (enlargedSet D) v ∨ ∃ q ∈ Q.inactive, v = .inl q
  · refine ⟨.alpha, hα, colA v (hα.elim Or.inl fun h => Or.inr (Or.inl h)), ?_, ?_⟩
    · intro s g hg
      apply hηzero s g
      rw [h6, h6]
      rcases hα with hold | ⟨w, hw, rfl⟩
      · rw [fr.twistAt_old hsec (hadm _) hrec hold hg, fr.twistAt_old hsec (hadm _) hrec hold hg]
      · rw [h1] at hw
        exact fr.twistAt_inactive hsec hT hS (hadm _) (hadm _) ((htab _).trans (htab _).symm) hw
          g hg
    · intro ε ε' g hg
      obtain ⟨ℓ, hl⟩ := hℓ
      have e1 := congrArg (fun l => l.2.1 v ⟨g, hg⟩) (hl ε)
      have e2 := congrArg (fun l => l.2.1 v ⟨g, hg⟩) (hl ε')
      have hcond : IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q := by
        rw [← h1]
        exact hα
      simp only [Shape.strictLabel, hcond, ↓reduceIte] at e1 e2
      exact e1.trans e2.symm
  · rcases v with q | w
    swap
    · exact absurd (Or.inl trivial) hα
    have hqS : q ∉ enlargedSet D := fun h => hα (Or.inl h)
    have hqI : q ∉ Q.inactive := fun h => hα (Or.inr ⟨q, h, rfl⟩)
    by_cases hc : ∃ s ν, q = Q.cand s ν
    · obtain ⟨s, ν, rfl⟩ := hc
      rcases s with i | j
      · exact ⟨.gamma, ⟨i, ν, rfl⟩, colA _ (Or.inr (Or.inr ⟨i, ν, rfl⟩)), trivial⟩
      · fin_cases j
        · exact ⟨.firstEnd ν, rfl, prefix_vanish_of_split hK (hsplit ν ν).1, trivial⟩
        · exact absurd rfl (hv ν)
    · simp only [not_exists] at hc
      have hqbad : q ∉ D.S := fun h => hqS ((hS D).1 h)
      have hqp : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hqS ((hS D).2.1 q h)
      refine ⟨.delta, ⟨q, rfl, hqS, hqbad, hqp, hqI, fun s ν h => hc s ν h⟩, trivial, ?_⟩
      intro q' hq' k hk
      have hq'' : q' = q := (Sum.inl.inj hq').symm
      subst hq''
      have hqZ : q' ∉ fr.inactive := by
        rw [← h1]
        exact hqI
      have hx : ∀ (ε : Algebra.Cube (Position m)) s, q' ≠ cubeCorner t₀ t₁ ε s := by
        intro ε s h
        apply hc s (ε s)
        rw [h, h2]
        simp [cubeCorner]
      have hb : (Q.χ fun _ => false).1 k = 1 := by
        rw [h6]
        exact fr.twistAt_inertia _ hsec (hadm _) hqS hqZ (hx _) hk
      refine ⟨hb, fun s => hηzero s k ?_⟩
      rw [hb, h6]
      exact fr.twistAt_inertia _ hsec (hadm _) hqS hqZ (hx _) hk

end B0199.Moment.Cube
