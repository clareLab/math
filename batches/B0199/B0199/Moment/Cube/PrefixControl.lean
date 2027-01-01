module

public import B0199.Moment.Cube.PrefixCorners
public import B0199.Moment.Cube.PrefixExistence

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

theorem prefixControlP_of (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hpu : Algebra.PrefixUniquenessAbstract) :
    PrefixControlP := by
  intro D d m fr spec t₀ t₁ A B hm hne hsat
  classical
  have hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d) := (hsecs D d).2.2.2.2.1
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  obtain ⟨C₀, hC₀⟩ := hsep D d
  have hE : IsSeparatingSet d ↑fr.inactive ↑fr.separators := (hC₀ fr.inactive).1
  let x : Cube (Fin (m - 2)) → ActiveTuple m D.F := fun ε => prefixTuple t₀ t₁ A B ε
  have hadm : ∀ ε, fr.IsAdmissible (x ε) := fun ε => (hsat ε).1
  have hrec : ∀ s, RecordSplits d (fr.record s) := (hsat fun _ => false).2.1
  have htab : ∀ ε, fr.table (x ε) = spec.table := fun ε => (hsat ε).2.2.1
  have hfirst : fr.IsFirstEligible spec.column := (hsat fun _ => false).2.2.2.2.2.2.1
  have hlifts : spec.lifts ≠ [] := (hsat fun _ => false).2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : spec.lifts.head hlifts ∈ spec.lifts := List.head_mem hlifts
  have hpick : ∀ ε, ∃ c : Gal(D.L/D.F) → Residue D d.lattice (m - 1),
      ∃ τ : Gal(D.L/D.F) → Residue D d.lattice 2,
      c ∈ representatives D d.lattice (m - 1) (fr.twistAt (x ε)) ∧
      fr.strictLabel (m - 1) (x ε) c = spec.lifts.head hlifts ∧
      τ ∈ representatives D d.lattice 2 (fr.twistAt (x ε)) ∧
      fr.strictLabel 2 (x ε) τ = spec.column ∧
      (∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by omega) (c g) = τ g) ∧
      ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g := by
    intro ε
    obtain ⟨τ, hτ, hlab, hcol, -, hl⟩ := (hsat ε).2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨c, hc, hcl, h2, hcr⟩ := hl _ hℓ₀
    exact ⟨c, τ, hc, hcl, hτ, hlab, hcr, hcol⟩
  choose c τ hc using hpick
  have hxl : ∀ ε i, x ε (.inl i) = if ε i then t₁ i else t₀ i := fun _ _ => rfl
  have hxc : ∀ ε i, x ε (.inl i) = x (fun _ => ε i) (.inl i) := fun _ _ => rfl
  have ht0 : ∀ i, x (fun _ => false) (.inl i) = t₀ i := fun i => by simp [hxl]
  have ht1 : ∀ i, x (fun _ => true) (.inl i) = t₁ i := fun i => by simp [hxl]
  have hxr : ∀ ε j, x ε (.inr j) = x (fun _ => false) (.inr j) := fun _ _ => rfl
  have hxA : ∀ ε, x ε (posA m) = A := fun _ => by simp [x, prefixTuple, posA]
  have hxB : ∀ ε, x ε (posB m) = B := fun _ => by simp [x, prefixTuple, posB]
  have hx : ∀ ε s, x ε s ∉ enlargedSet D ∧ Ideal.absNorm (x ε s).asIdeal ≡ 1 [MOD D.p] :=
    fun ε s => ⟨((hadm ε).1 s).1, ((hadm ε).1 s).2.1⟩
  have hτin : ∀ q, q ∉ enlargedSet D → selTau D q ∈ inertiaAt D q := fun q hq =>
    (hT D q fun h => hq ((hS D).2.1 q h)).1.1
  have hcolI : ∀ q, q ∉ enlargedSet D → ∀ g ∈ inertiaAt D q, d.column g = 0 :=
    fun q hq g hg => column_vanish hcols d g (inertia_le_residualField hS hζ hstab q hq hg)
  have hpos : ∀ ε s, c ε (selTau D (x ε s)) = (spec.lifts.head hlifts).2.2 s := fun ε s =>
    congrArg (fun ℓ : fr.StrictLabel (m - 1) => ℓ.2.2 s) (hc ε).2.1
  have hpos2 : ∀ ε s, τ ε (selTau D (x ε s)) = spec.column.2.2 s := fun ε s =>
    congrArg (fun ℓ : fr.StrictLabel 2 => ℓ.2.2 s) (hc ε).2.2.2.1
  have hvan : ∀ ε q, q ∉ enlargedSet D → q ∉ fr.inactive → (∀ s, q ≠ x ε s) →
      ∀ g ∈ inertiaAt D q, c ε g = 0 := fun ε q hq hqZ hqx =>
    fr.representatives_vanish_inertia (x ε) (hS D).1 hsec (hadm ε) (m - 1) (c ε) (hc ε).1 q hq
      hqZ hqx
  have hχ : ∀ ε g, Multiplicative.toAdd ((fr.twistAt (x ε)).1 g) =
      Multiplicative.toAdd ((fr.twistAt (x fun _ => false)).1 g) +
        ∑ i ∈ cornerSet ε, fr.prefixDifference t₀ t₁ i g := by
    intro ε g
    rw [fr.twistAt_spec _ hsec (hx ε) g, fr.twistAt_spec _ hsec (hx _) g, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Algebra.cornerSet, Finset.sum_filter]
    have e : ∀ i, fr.γ (.inl i) * sectionScalar d (x ε (.inl i)) 1 g =
        fr.γ (.inl i) * sectionScalar d (x (fun _ => false) (.inl i)) 1 g +
          if ε i = true then fr.prefixDifference t₀ t₁ i g else 0 := by
      intro i
      rw [hxl, hxl]
      cases h : ε i <;> simp [Shape.prefixDifference]
      ring
    simp only [e, Finset.sum_add_distrib, hxr ε]
    ring
  have hdistinct : ∀ i (ν : Bool) ε, ε i ≠ ν → ∀ s, x (fun _ => ν) (.inl i) ≠ x ε s := by
    intro i ν ε hε s heq
    have h1 : x (Function.update ε i ν) (.inl i) = x (fun _ => ν) (.inl i) := by
      rw [hxc, Function.update_self]
    by_cases hs : s = .inl i
    · subst hs
      rw [hxc ε i] at heq
      cases ν <;> cases h : ε i <;> rw [h] at heq hε
      · exact absurd rfl hε
      · rw [ht0, ht1] at heq
        exact hne i heq
      · rw [ht0, ht1] at heq
        exact hne i heq.symm
      · exact absurd rfl hε
    · have h2 : x (Function.update ε i ν) s = x ε s := by
        cases s with
        | inl j =>
          have hj : j ≠ i := fun e => hs (e ▸ rfl)
          rw [hxl, hxl, Function.update_of_ne hj]
        | inr k => rfl
      exact fr.ne_of_ne (hadm _) (fun e => hs e.symm) (h1.trans (heq.trans h2.symm))
  have hsepE : ∀ g ∈ (↑fr.separators : Set Gal(D.L/D.F)), ∀ ε,
      c ε g = c (fun _ => false) g := by
    intro g hg ε
    have h1 := congrArg (fun ℓ : fr.StrictLabel (m - 1) => ℓ.1 ⟨g, hg⟩) (hc ε).2.1
    have h2 := congrArg (fun ℓ : fr.StrictLabel (m - 1) => ℓ.1 ⟨g, hg⟩)
      (hc fun _ => false).2.1
    exact h1.trans h2.symm
  have hend : ∀ s₀ : Fin 2,
      (∀ i, ∀ g ∈ decomposition D.L (.inl (x (fun _ => false) (.inr s₀))),
        fr.prefixDifference t₀ t₁ i g = 0) ∧
      ∀ ε, ∀ g ∈ decomposition D.L (.inl (x (fun _ => false) (.inr s₀))),
        c ε g = c (fun _ => false) g := by
    intro s₀
    have hη : ∀ i, ∀ g ∈ decomposition D.L (.inl (x (fun _ => false) (.inr s₀))),
        fr.prefixDifference t₀ t₁ i g = 0 := by
      intro i g hg
      have e := fr.scalar_eq_on_decomposition hsec hT hS (hadm fun _ => true)
        (hadm fun _ => false) ((htab _).trans (htab _).symm) (s := .inl i) (s₀ := .inr s₀)
        Sum.inl_ne_inr rfl g hg
      rw [hxl, hxl] at e
      simp only [↓reduceIte, Bool.false_eq_true] at e
      simp only [Shape.prefixDifference, e, sub_self, mul_zero]
    refine ⟨hη, fun ε g hg => ?_⟩
    have hqS' := (hx (fun _ => false) (.inr s₀)).1
    refine eq_on_decomposition_of_coboundary (k := m - 1) (by omega)
      (fun h => hqS' ((hS D).1 h))
      (fun g hg => (split_residual hL d (fr.split_of_admissible (hadm ε) (.inr s₀) (hrec _))
        g hg).2)
      (hτin _ hqS') ?_ ?_ ((hc ε).1.2.2 _) ((hc _).1.2.2 _) ?_ g hg
    · have e := fr.twistAt_selTau hsec hT hS (hadm ε) (.inr s₀)
      rw [hxr ε s₀] at e
      rw [e]
      exact (hadm ε).2.1 _
    · intro g hg
      apply Multiplicative.toAdd.injective
      rw [hχ ε g, Finset.sum_eq_zero fun i _ => hη i g hg, add_zero]
    · exact (hpos ε (.inr s₀)).trans (hpos _ (.inr s₀)).symm
  have hxA0 : x (fun _ => false) (.inr 0) = A := hxA _
  have hxB0 : x (fun _ => false) (.inr 1) = B := hxB _
  obtain ⟨f₀, hf₀, hf₀D⟩ := prefixProblem_exists hT hS hL hbox hpu d (t := m - 2) (N := m - 1)
    (by omega) (by omega) ↑fr.inactive ↑fr.separators hE (fun i => (t₀ i, t₁ i))
    (fun ε => fr.twistAt (x ε)) (fr.prefixDifference t₀ t₁) hχ c (fun ε => (hc ε).1.1)
    (fun ε => (hc ε).1.2.1)
    (fun ε g => by
      rw [← residueMap_residueMap (show 1 ≤ 2 by norm_num) (show 2 ≤ m - 1 by omega),
        (hc ε).2.2.2.2.1 g, (hc ε).2.2.2.2.2 g])
    hcolI hsepE
    (by
      intro q hq hqZ J hJ
      by_cases hP : ∃ i, ∃ ν : Bool, q = x (fun _ => ν) (.inl i)
      · obtain ⟨i, ν, rfl⟩ := hP
        obtain ⟨s, hs, hsi⟩ := Finset.exists_mem_ne (show 1 < J.card by omega) i
        refine ⟨s, hs, fun ε b => ?_⟩
        have key : ∀ ε', c ε' (selTau D (x (fun _ => ν) (.inl i))) =
            if ε' i = ν then (spec.lifts.head hlifts).2.2 (.inl i) else 0 := by
          intro ε'
          split_ifs with h
          · have e : x ε' (.inl i) = x (fun _ => ν) (.inl i) := by rw [hxc, h]
            rw [← e]
            exact hpos ε' _
          · exact hvan ε' _ hq hqZ (hdistinct i ν ε' h) _ (hτin _ hq)
        rw [key, key, Function.update_of_ne hsi.symm]
      · obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
        refine ⟨s, hs, fun ε b => ?_⟩
        by_cases hA : q = A
        · subst hA
          have e : ∀ ε', c ε' (selTau D q) = (spec.lifts.head hlifts).2.2 (posA m) := by
            intro ε'
            have := hpos ε' (posA m)
            rwa [hxA] at this
          rw [e, e]
        · by_cases hB : q = B
          · subst hB
            have e : ∀ ε', c ε' (selTau D q) = (spec.lifts.head hlifts).2.2 (posB m) := by
              intro ε'
              have := hpos ε' (posB m)
              rwa [hxB] at this
            rw [e, e]
          · have hqx : ∀ ε' s', q ≠ x ε' s' := by
              intro ε' s' e
              rcases s' with i | j
              · exact hP ⟨i, ε' i, e.trans (hxc ε' i)⟩
              · fin_cases j
                · exact hA (e.trans (hxA ε'))
                · exact hB (e.trans (hxB ε'))
            rw [hvan _ q hq hqZ (hqx _) _ (hτin q hq), hvan ε q hq hqZ (hqx ε) _ (hτin q hq)])
    (by
      intro i
      have hlab2 : ∀ (ν : Bool) ε, residueMap D d.lattice (show 2 ≤ m - 1 by omega)
          (c ε (selTau D (x (fun _ => ν) (.inl i)))) = 0 := by
        intro ν ε
        have hq := (hx (fun _ => ν) (.inl i)).1
        by_cases h : ε i = ν
        · have e : x ε (.inl i) = x (fun _ => ν) (.inl i) := by rw [hxc, h]
          rw [← e, (hc ε).2.2.2.2.1, hpos2]
          refine levelOneLabel_eq_zero ((hadm ε).2.1 (.inl i)) ?_ (hfirst.1 i).1.2.1
          rw [← hpos2 ε (.inl i), (hc ε).2.2.2.2.2, e]
          exact hcolI _ hq _ (hτin _ hq)
        · rw [hvan ε _ hq (fr.ne_inactive (hadm _) (.inl i)) (hdistinct i ν ε h) _ (hτin _ hq),
            map_zero]
      refine ⟨?_, ?_, ?_, ?_, fun ε => ⟨?_, ?_⟩⟩
      · show t₀ i ∉ enlargedSet D
        rw [← ht0]
        exact (hx _ _).1
      · show t₀ i ∉ (↑fr.inactive : Set (PrimeIdeal D.F))
        rw [← ht0]
        exact fr.ne_inactive (hadm _) (.inl i)
      · show t₁ i ∉ enlargedSet D
        rw [← ht1]
        exact (hx _ _).1
      · show t₁ i ∉ (↑fr.inactive : Set (PrimeIdeal D.F))
        rw [← ht1]
        exact fr.ne_inactive (hadm _) (.inl i)
      · have := hlab2 false ε
        rw [ht0] at this
        exact this
      · have := hlab2 true ε
        rw [ht1] at this
        exact this)
    (by
      intro q hq hne' g hg ε
      by_cases hZ : q ∈ fr.inactive
      · have hgd : g ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hg
        have h1 := congrArg (fun ℓ : fr.StrictLabel (m - 1) => ℓ.2.1 (.inl q) ⟨g, hgd⟩)
          (hc ε).2.1
        have h2 := congrArg (fun ℓ : fr.StrictLabel (m - 1) => ℓ.2.1 (.inl q) ⟨g, hgd⟩)
          (hc fun _ => false).2.1
        simp only [Shape.strictLabel] at h1 h2
        have hcnd : IsOld (enlargedSet D) (.inl q) ∨
            ∃ q' ∈ fr.inactive, (Sum.inl q : Place D.F) = .inl q' :=
          Or.inr ⟨q, hZ, rfl⟩
        simp only [hcnd, ↓reduceIte] at h1 h2
        exact h1.trans h2.symm
      · by_cases hA : q = A
        · subst hA
          exact (hend 0).2 ε g (hxA0 ▸ inertia_le_decomposition _ hg)
        · by_cases hB : q = B
          · subst hB
            exact (hend 1).2 ε g (hxB0 ▸ inertia_le_decomposition _ hg)
          · have hqx : ∀ ε' s', q ≠ x ε' s' := by
              intro ε' s' e
              rcases s' with i | j
              · rw [hxc] at e
                cases h : ε' i <;> rw [h] at e
                · rw [ht0] at e
                  exact (hne' i).1 e
                · rw [ht1] at e
                  exact (hne' i).2 e
              · fin_cases j
                · exact hA (e.trans (hxA ε'))
                · exact hB (e.trans (hxB ε'))
            rw [hvan ε q hq hZ (hqx ε) g hg, hvan (fun _ => false) q hq hZ (hqx _) g hg])
  have huniq : ∀ f, PrefixProblemP d ↑fr.separators (fun i => (t₀ i, t₁ i))
      (fr.prefixDifference t₀ t₁) f → f = f₀ := fun f hf =>
    prefixProblem_unique hT hS hL hpu d _ _ hE _ _ f f₀ hf hf₀
  have hsplit : ∀ s₀ : Fin 2, IsSplitIn (prefixFieldP d (fr.prefixDifference t₀ t₁) f₀)
      (x (fun _ => false) (.inr s₀)) := by
    intro s₀ g hg
    have hres := (split_residual hL d (fr.split_of_admissible (hadm fun _ => false) (.inr s₀)
      (hrec _)) g hg).1
    have hgX : g ∈ {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
        (∀ i, fr.prefixDifference t₀ t₁ i g = 0) ∧ f₀ g = 0} :=
      ⟨hres, fun i => (hend s₀).1 i g hg,
        hf₀D g (fun ε => (hend s₀).2 ε g hg) (column_vanish hcols d g hres)⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy =>
      (IntermediateField.mem_fixedField_iff _ _).mp hy g (Subgroup.subset_closure hgX)
  refine ⟨⟨f₀, hf₀, huniq⟩, fun f hf => ?_⟩
  rw [huniq f hf, ← hxA0, ← hxB0]
  exact ⟨hsplit 0, hsplit 1⟩

end B0199.Moment.Cube
