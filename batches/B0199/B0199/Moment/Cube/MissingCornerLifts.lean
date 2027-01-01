module

public import B0199.Moment.Cube.MissingCornerCocycle
public import B0199.Moment.Cube.MissingCornerShape
public import B0199.Moment.Cube.TableDecides
public import B0199.Moment.Cube.UnramifiedLocal
public import B0199.Moment.Cube.EndpointAgreement
public import B0199.Moment.Cube.TableAgreement

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem representatives_map {T : Set (SpaceP D.p D.n)} {l k : ℕ} (h : l ≤ k)
    (χ : PChar D.p D.F D.L) {θ : Gal(D.L/D.F) → Residue D T k}
    (hθ : θ ∈ representatives D T k χ) :
    (fun g => residueMap D T h (θ g)) ∈ representatives D T l χ := by
  obtain ⟨hlc, hcoc, hloc⟩ := hθ
  refine ⟨hlc.comp _, fun g h' => ?_, fun v => ?_⟩
  · beta_reduce
    rw [hcoc, map_add, residueMap_twistedAct]
  · obtain ⟨u, hold, hnew, hu, hx⟩ := hloc v
    refine ⟨u, hold, hnew, hu, fun g => ?_⟩
    have e := hx g
    beta_reduce at e ⊢
    rw [e]
    rfl

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

def labelMap {l k : ℕ} (h : l ≤ k) (ℓ : fr.StrictLabel k) : fr.StrictLabel l :=
  (fun g => residueMap D d.lattice h (ℓ.1 g), fun v g => residueMap D d.lattice h (ℓ.2.1 v g),
    fun s => residueMap D d.lattice h (ℓ.2.2 s))

theorem strictLabel_map {l k : ℕ} (h : l ≤ k) (x : ActiveTuple m D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) :
    fr.strictLabel l x (fun g => residueMap D d.lattice h (θ g)) =
      fr.labelMap h (fr.strictLabel k x θ) := by
  refine Prod.ext rfl (Prod.ext (funext fun v => funext fun g => ?_) rfl)
  simp only [Shape.strictLabel, Shape.labelMap]
  split_ifs <;> simp

variable {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}

theorem lift_top (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hsep : SeparatingSetSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility)
    (hm : 3 ≤ m) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (τ : Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice 2)
    (hτ : ∀ ε, ε ≠ (fun _ => true) → ∀ g,
      residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ ε g) = d.column g)
    (ℓ : fr.StrictLabel (m - 1))
    (c : Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice (m - 1))
    (hlc : ∀ ε, IsLocallyConstant (c ε))
    (hc : ∀ ε, ε ≠ (fun _ => true) →
      c ε ∈ representatives D d.lattice (m - 1) (fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
        fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (c ε) = ℓ)
    (h2 : 2 ≤ m - 1)
    (hred : ∀ ε, ε ≠ (fun _ => true) → ∀ g, residueMap D d.lattice h2 (c ε g) = τ ε g) :
    (fun g => c (fun _ => true) g - mobius (fun ε => c ε g) univ) ∈
        representatives D d.lattice (m - 1) (fr.twistAt t₁) ∧
      fr.strictLabel (m - 1) t₁ (fun g => c (fun _ => true) g - mobius (fun ε => c ε g) univ) =
        ℓ ∧
      (∀ g, residueMap D d.lattice h2 (c (fun _ => true) g - mobius (fun ε => c ε g) univ) =
        τ (fun _ => true) g - mobius (fun ε => τ ε g) univ) ∧
      ∀ s g, mobius (fun ε => c ε g) (univ.erase s) = 0 := by
  have : Nonempty (Position m) := ⟨posA m⟩
  set c₁ : Gal(D.L/D.F) → Residue D d.lattice (m - 1) :=
    fun g => c (fun _ => true) g - mobius (fun ε => c ε g) univ with hc₁
  have hsec := (hsecs D d).2.2.2.2.1
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  obtain ⟨C₀, hC₀⟩ := hsep D d
  have hE : IsSeparatingSet d ↑fr.inactive ↑fr.separators := (hC₀ fr.inactive).1
  have hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cubeCorner t₀ t₁ ε) :=
    fun ε hε => (hsat ε hε).1
  have hadm₁ : fr.IsAdmissible t₁ := fr.admissible_top hm hsat
  have h0 : (fun _ : Position m => false) ≠ (fun _ => true) := fun e => by
    simpa using congrFun e (posA m)
  have hrec : ∀ s, RecordSplits d (fr.record s) := (hsat _ h0).2.1
  have htab : ∀ ε, ε ≠ (fun _ => true) → fr.table (cubeCorner t₀ t₁ ε) = spec.table :=
    fun ε hε => (hsat ε hε).2.2.1
  have htab₁ : fr.table t₁ = spec.table := fr.table_top hm hsat
  have hτin : ∀ q, q ∉ enlargedSet D → selTau D q ∈ inertiaAt D q := fun q hq =>
    (hT D q fun h => hq ((hS D).2.1 q h)).1.1
  have hlabpos : ∀ ε, ε ≠ (fun _ => true) → ∀ s,
      c ε (selTau D (cubeCorner t₀ t₁ ε s)) = ℓ.2.2 s := fun ε hε s =>
    congrArg (fun l : fr.StrictLabel (m - 1) => l.2.2 s) (hc ε hε).2
  have hvan : ∀ ε, ε ≠ (fun _ => true) → ∀ q, q ∉ enlargedSet D → q ∉ fr.inactive →
      (∀ s, q ≠ cubeCorner t₀ t₁ ε s) → ∀ g ∈ inertiaAt D q, c ε g = 0 :=
    fun ε hε q hq hqZ hqx =>
      fr.representatives_vanish_inertia (cubeCorner t₀ t₁ ε) (hS D).1 hsec (hadm ε hε) (m - 1)
        (c ε) (hc ε hε).1 q hq hqZ hqx
  have hone : ∀ q, q ∉ enlargedSet D → q ∉ (↑fr.inactive : Set (PrimeIdeal D.F)) →
      ∃ (s₀ : Position m) (a b : Residue D d.lattice (m - 1)), ∀ ε, ε ≠ (fun _ => true) →
        c ε (selTau D q) = if ε s₀ = true then a else b := by
    intro q hq hqZ
    by_cases hP : ∃ (s : Position m) (ν : Bool), q = (if ν then t₁ s else t₀ s)
    · obtain ⟨s, ν, rfl⟩ := hP
      have key : ∀ ε, ε ≠ (fun _ => true) →
          c ε (selTau D (if ν then t₁ s else t₀ s)) = if ε s = ν then ℓ.2.2 s else 0 := by
        intro ε hε
        by_cases h : ε s = ν
        · rw [ite_eq_left h]
          have e : cubeCorner t₀ t₁ ε s = (if ν then t₁ s else t₀ s) := by
            rw [cubeCorner_apply, h]
          rw [← e]
          exact hlabpos ε hε s
        · rw [ite_eq_right h]
          refine hvan ε hε _ hq hqZ (fun s' e => ?_) _ (hτin _ hq)
          obtain ⟨rfl, hν⟩ := fr.corner_inj hm hne hsat (e.trans (cubeCorner_apply _ _ _ _))
          exact h hν.symm
      refine ⟨s, if ν then ℓ.2.2 s else 0, if ν then 0 else ℓ.2.2 s, fun ε hε => ?_⟩
      rw [key ε hε]
      cases ν <;> cases ε s <;> rfl
    · refine ⟨posA m, 0, 0, fun ε hε => ?_⟩
      rw [ite_self]
      exact hvan ε hε q hq hqZ (fun s e => hP ⟨s, ε s, e.trans (cubeCorner_apply _ _ _ _)⟩) _
        (hτin q hq)
  obtain ⟨hfaceR, hcocR⟩ := missingCorner_cocycle hT hS hL hbox hdef d (S := Position m)
    (N := m - 1) (by omega) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
    ↑fr.inactive ↑fr.separators hE (fun ε => fr.twistAt (cubeCorner t₀ t₁ ε))
    (fr.difference t₀ t₁) (fr.corner_twist hm hsec hsat) c hlc
    (fun ε hε => (hc ε hε).1.2.1)
    (fun ε hε g => by
      rw [← residueMap_residueMap (show 1 ≤ 2 by norm_num) h2, hred ε hε, hτ ε hε,
        ← residueMap_residueMap (show 1 ≤ 2 by norm_num) h2, hred _ h0, hτ _ h0])
    (fun g hg ε hε => by
      have h1 := congrArg (fun l : fr.StrictLabel (m - 1) => l.1 ⟨g, hg⟩) (hc ε hε).2
      have h2 := congrArg (fun l : fr.StrictLabel (m - 1) => l.1 ⟨g, hg⟩) (hc _ h0).2
      exact h1.trans h2.symm)
    hone
  have hlc₁ : IsLocallyConstant c₁ :=
    (isLocallyConstant_pi c hlc).comp fun v => v (fun _ => true) - mobius v univ
  have hcoc₁ : ∀ g h, c₁ (g * h) = c₁ g + twistedAct D d.lattice (m - 1) (fr.twistAt t₁) g (c₁ h) :=
    hcocR
  have hX0 : ∀ g, mobius (Function.update (fun ε => c ε g) (fun _ => true) (c₁ g)) univ = 0 :=
    fun g => by
      rw [mobius_update_one]
      simp only [hc₁]
      abel
  have hXface : ∀ s g,
      mobius (Function.update (fun ε => c ε g) (fun _ => true) (c₁ g)) (univ.erase s) = 0 :=
    fun s g => by
      rw [mobius_update_one_of_ne _ _ (fun e => (Finset.erase_eq_self.mp e) (mem_univ s))]
      exact hfaceR s g
  have hval : ∀ g Y, (∀ ε, ε ≠ (fun _ => true) → c ε g = Y) → c₁ g = Y := by
    intro g Y hY
    have := eq_of_mobius_univ _ Y (hX0 g) fun ε hε => by
      rw [Function.update_of_ne hε]
      exact hY ε hε
    rwa [Function.update_self] at this
  have hvalf : ∀ g s₀ Y, (∀ ε, ε ≠ (fun _ => true) → ε s₀ = true → c ε g = Y) → c₁ g = Y := by
    intro g s₀ Y hY
    obtain ⟨s₁, hs₁, -⟩ := exists_third hm s₀ s₀
    have := eq_of_mobius_face _ Y hs₁ (hX0 g) (hXface s₀ g) fun ε hε h => by
      rw [Function.update_of_ne hε]
      exact hY ε hε h
    rwa [Function.update_self] at this
  have hloc : ∀ v, (fun g : decomposition D.L v => c₁ g.1) ∈
      localAllowed D d.lattice (m - 1) (fr.twistAt t₁) v := by
    intro v
    by_cases hold : IsOld (enlargedSet D) v ∨ ∃ w ∈ fr.inactive, v = .inl w
    · have heq : (fun g : decomposition D.L v => c₁ g.1) =
          fun g => c (fun _ => false) g.1 := by
        funext g
        have hl : ∀ ε, ε ≠ (fun _ => true) → c ε g.1 = ℓ.2.1 v g := by
          intro ε hε
          have h1 := congrArg (fun l : fr.StrictLabel (m - 1) => l.2.1 v g) (hc ε hε).2
          simp only [Shape.strictLabel, hold, ↓reduceIte] at h1
          exact h1
        rw [hval g.1 _ hl, hl _ h0]
      rw [heq, ← fr.localAllowed_eq_of_table hsec hT hS (hadm _ h0) hadm₁ hrec
        ((htab _ h0).trans htab₁.symm) (m - 1) v hold]
      exact (hc _ h0).1.2.2 v
    rcases v with q | w
    swap
    · exact (hold (Or.inl trivial)).elim
    have hq : q ∉ enlargedSet D := fun h => hold (Or.inl h)
    have hqi : q ∉ fr.inactive := fun h => hold (Or.inr ⟨q, h, rfl⟩)
    have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
    have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
    by_cases hex : ∃ s, t₁ s = q
    · obtain ⟨s₀, rfl⟩ := hex
      obtain ⟨εr, hεr, hεrs, -⟩ := exists_corner hm s₀ s₀ true true fun _ => rfl
      have hxr : cubeCorner t₀ t₁ εr s₀ = t₁ s₀ := by
        rw [cubeCorner_apply, hεrs]
        rfl
      have hagree : ∀ ε, ε ≠ (fun _ => true) → ε s₀ = true →
          ∀ g ∈ decomposition D.L (.inl (t₁ s₀)), c ε g = c εr g := by
        intro ε hε hεs g hg
        have hxe : cubeCorner t₀ t₁ ε s₀ = t₁ s₀ := by
          rw [cubeCorner_apply, hεs]
          rfl
        have htw := fr.twist_eq_on_decomposition hsec hT hS (hadm ε hε) (hadm εr hεr)
          ((htab ε hε).trans (htab εr hεr).symm) (hxe.trans hxr.symm)
        rw [hxe] at htw
        refine eq_on_decomposition_of_coboundary (k := m - 1) (by omega) hqS
          (fun g hg => (split_residual hL d (fr.split_of_admissible hadm₁ s₀ (hrec s₀)) g hg).2)
          (hτin _ hq) ?_ htw ((hc ε hε).1.2.2 _) ((hc εr hεr).1.2.2 _) ?_ g hg
        · have e := fr.twistAt_selTau hsec hT hS (hadm ε hε) s₀
          rw [hxe] at e
          rw [e]
          exact hadm₁.2.1 s₀
        · have a1 := hlabpos ε hε s₀
          have a2 := hlabpos εr hεr s₀
          rw [hxe] at a1
          rw [hxr] at a2
          rw [a1, a2]
      have heq : (fun g : decomposition D.L (.inl (t₁ s₀)) => c₁ g.1) = fun g => c εr g.1 :=
        funext fun g => hvalf g.1 s₀ _ fun ε hε hεs => hagree ε hε hεs g.1 g.2
      have htw₁ := fr.twist_eq_on_decomposition hsec hT hS hadm₁ (hadm εr hεr)
        (htab₁.trans (htab εr hεr).symm) hxr.symm
      rw [heq, localAllowed_congr htw₁]
      exact (hc εr hεr).1.2.2 _
    · simp only [not_exists] at hex
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Position m, ∀ ε, ε ≠ (fun _ => true) → ε s₀ = true →
          ∀ s, q ≠ cubeCorner t₀ t₁ ε s := by
        by_cases h0' : ∃ s, t₀ s = q
        · obtain ⟨s₀, rfl⟩ := h0'
          refine ⟨s₀, fun ε hε hεs s e => ?_⟩
          obtain ⟨rfl, h⟩ := fr.corner_inj hm hne hsat (μ := false) (ν := ε s)
            (e.trans (cubeCorner_apply _ _ _ _))
          rw [hεs] at h
          exact Bool.false_ne_true h
        · simp only [not_exists] at h0'
          refine ⟨posA m, fun ε _ _ s e => ?_⟩
          rw [cubeCorner_apply] at e
          cases h : ε s
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at e
            exact h0' s e.symm
          · simp only [h, ↓reduceIte] at e
            exact hex s e.symm
      obtain ⟨-, hφd, hφF, -⟩ := hT D q hpq
      refine unramified_mem_localAllowed hstab (m - 1) (fr.twistAt t₁) hqS hφd hφF
        (fun g hg => fr.twistAt_inertia t₁ hsec hadm₁ hq hqi (fun s h => hex s h.symm) hg) _
        (hlc₁.comp_continuous continuous_subtype_val) (fun g h => hcoc₁ g.1 h.1)
        (fun g hg => ?_)
      show c₁ g.1 = 0
      exact hvalf g.1 s₀ 0 fun ε hε hεs => hvan ε hε q hq hqi (hs₀ ε hε hεs) g.1 hg
  have hlab : fr.strictLabel (m - 1) t₁ c₁ = ℓ := by
    refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun v => funext fun g => ?_)
      (funext fun s => ?_))
    · refine hval g.1 _ fun ε hε => ?_
      exact congrArg (fun l : fr.StrictLabel (m - 1) => l.1 g) (hc ε hε).2
    · have h1 := congrArg (fun l : fr.StrictLabel (m - 1) => l.2.1 v g) (hc _ h0).2
      by_cases hcnd : IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q
      · simp only [Shape.strictLabel, hcnd, ↓reduceIte] at h1 ⊢
        refine hval g.1 _ fun ε hε => ?_
        have h2 := congrArg (fun l : fr.StrictLabel (m - 1) => l.2.1 v g) (hc ε hε).2
        simp only [Shape.strictLabel, hcnd, ↓reduceIte] at h2
        exact h2
      · simp only [Shape.strictLabel, hcnd, ↓reduceIte] at h1 ⊢
        exact h1
    · show c₁ (selTau D (t₁ s)) = ℓ.2.2 s
      refine hvalf _ s _ fun ε hε hεs => ?_
      have := hlabpos ε hε s
      simp only [cubeCorner_apply, hεs, ↓reduceIte] at this
      exact this
  have hred₁ : ∀ g, residueMap D d.lattice h2 (c₁ g) =
      τ (fun _ => true) g - mobius (fun ε => τ ε g) univ := by
    intro g
    have e := sub_mobius_eq (fun ε => residueMap D d.lattice h2 (c ε g)) (fun ε => τ ε g)
      fun ε hε => hred ε hε g
    have hmm := mobius_map (residueMap D d.lattice h2).toAddMonoidHom (fun ε => c ε g) univ
    simp only [LinearMap.toAddMonoidHom_coe] at hmm
    simp only [hc₁, map_sub]
    rw [hmm]
    exact e
  exact ⟨⟨hlc₁, hcoc₁, hloc⟩, hlab, hred₁, hfaceR⟩

end Shape

end B0199.Moment.Cube
