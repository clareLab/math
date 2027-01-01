module

public import B0199.Moment.Cube.MissingCornerShape
public import B0199.Moment.Cube.SplitTransfer
public import B0199.Moment.Cube.LevelOneTransfer
public import B0199.Moment.Cube.SeparatingSet
public import B0199.Moment.Cube.SpecifiedFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem exists_label_value {T : Set (SpaceP D.p D.n)} {χ : PChar D.p D.F D.L}
    {q : PrimeIdeal D.F} (hqS : q ∉ D.S) (hτ : selTau D q ∈ inertiaAt D q)
    (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0) {θ : Gal(D.L/D.F) → Residue D T 2}
    (hθ : (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T 2 χ (.inl q))
    (h0 : residueMap D T (show 1 ≤ 2 by norm_num) (θ (selTau D q)) = 0) :
    ∃ y z : Lat D T, (z : SpaceP D.p D.n) =
      (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) (y : SpaceP D.p D.n) ∧
        θ (selTau D q) = Submodule.Quotient.mk z := by
  obtain ⟨w, -, hwv⟩ := exists_coboundary_of_mem_localAllowed hqS hτ hγ hθ
  obtain ⟨hmem, hval⟩ := hwv _ (inertia_le_decomposition q hτ)
  have e : twistP D.p D.ρ D.Z χ.1 (selTau D q) w - w =
      (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) w := by
    rw [twistP_inertia hqS hτ, LinearMap.sub_apply, one_apply_eq_self]
  rw [e] at hmem hval
  have h1 : InLamPow D T 1 ((D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) w) := by
    rw [← toResidue_eq_zero_iff hmem]
    have e2 : toResidue D T 1 ((D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) w) =
        residueMap D T (show 1 ≤ 2 by norm_num) (θ (selTau D q)) := by
      rw [hval, toResidue_of_mem hmem, toResidue_of_mem hmem]
      rfl
    rw [e2, h0]
  obtain ⟨y, hy, hyw⟩ := inLamPow_of_Z_pow_sub_one hγ le_rfl h1
  simp only [Nat.sub_self, pow_zero, one_apply_eq_self] at hyw
  rw [← hyw] at hy
  refine ⟨⟨w, hy⟩, ⟨_, hmem⟩, rfl, ?_⟩
  rw [hval, toResidue_of_mem hmem]

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

theorem cornerSet_single {m : ℕ} (s : Position m) :
    cornerSet (Function.update (fun _ => false) s true) = {s} := by
  ext i
  by_cases h : i = s
  · subst h
    simp [cornerSet]
  · simp [cornerSet, h]

theorem exists_cubeData (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hsep : SeparatingSetSpec) {spec : fr.Specification}
    {t₀ t₁ : ActiveTuple m D.F} (hm : 3 ≤ m) (hpar : (-1 : ℤˣ) ^ m = levelSign D d.lattice)
    (hne : ∀ s, t₀ s ≠ t₁ s) (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    ∃ Q : CubeData D d m, Q.inactive = fr.inactive ∧
      (∀ s ν, Q.cand s ν = if ν then t₁ s else t₀ s) ∧ Q.γ = fr.γ ∧
      Q.η = fr.difference t₀ t₁ ∧ Q.label = fr.cubeLabel spec ∧
      (∀ ε, Q.χ ε = fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
      ∃ ℓ ∈ spec.lifts, ∀ ε, fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (Q.c ε) = ℓ ∧
        ∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by omega) (Q.c ε g) =
          fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column g := by
  have hsec := (hsecs D d).2.2.2.2.1
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hsat' : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε) :=
    fun ε _ => hsat ε
  have hadm : ∀ ε, fr.IsAdmissible (cubeCorner t₀ t₁ ε) := fun ε => (hsat ε).1
  have hrec : ∀ s, RecordSplits d (fr.record s) := (hsat fun _ => false).2.1
  have htab : ∀ ε, fr.table (cubeCorner t₀ t₁ ε) = spec.table := fun ε => (hsat ε).2.2.1
  have hfirst := (hsat fun _ => false).2.2.2.2.2.2.1
  have hlifts : spec.lifts ≠ [] := (hsat fun _ => false).2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ := List.head_mem hlifts
  have h2 : 2 ≤ m - 1 := by omega
  have hspecF := specifiedFacts_of_tame hT hsecs hS hL hsep
  have hτin : ∀ q, q ∉ enlargedSet D → selTau D q ∈ inertiaAt D q := fun q hq =>
    (hT D q fun h => hq ((hS D).2.1 q h)).1.1
  have hcolI : ∀ q, q ∉ enlargedSet D → ∀ g ∈ inertiaAt D q, d.column g = 0 :=
    fun q hq g hg => column_vanish hcols d g (inertia_le_residualField hS hζ hstab q hq hg)
  have hpick : ∀ ε, ∃ c : Gal(D.L/D.F) → Residue D d.lattice (m - 1),
      c ∈ representatives D d.lattice (m - 1) (fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
      fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) c = spec.lifts.head hlifts ∧
      ∀ g, residueMap D d.lattice h2 (c g) =
        fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column g := by
    intro ε
    obtain ⟨τ, hτ, hlab, -, -, hl⟩ := (hsat ε).2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨c, hc, hcl, h', hcr⟩ := hl _ hℓ₀
    have hτeq := (hspecF D d m fr spec _ (hsat ε)).2.2.2.2.2.2.2.2.1 τ hτ hlab
    exact ⟨c, hc, hcl, fun g => (hcr g).trans (congrFun hτeq g)⟩
  choose c hc using hpick
  have hx : ∀ ε s, cubeCorner t₀ t₁ ε s = if ε s then t₁ s else t₀ s := fun _ _ => rfl
  have hcand : ∀ s (ν : Bool), (if ν then t₁ s else t₀ s) ∉ enlargedSet D := fun s ν =>
    (fr.corner_cand hm hsat' s ν).1
  have hnotx : ∀ s (ν : Bool) ε, ε s ≠ ν → ∀ s',
      (if ν then t₁ s else t₀ s) ≠ cubeCorner t₀ t₁ ε s' := by
    intro s ν ε h s' e
    obtain ⟨rfl, hν⟩ := fr.corner_inj hm hne hsat' (e.trans (hx ε s'))
    exact h hν.symm
  have hunram : ∀ s (ν : Bool) ε, ε s ≠ ν →
      (fr.twistAt (cubeCorner t₀ t₁ ε)).1 (selTau D (if ν then t₁ s else t₀ s)) = 1 :=
    fun s ν ε h => fr.twistAt_inertia _ hsec (hadm ε) (hcand s ν)
      (fr.corner_not_inactive hm hsat' s ν) (hnotx s ν ε h) (hτin _ (hcand s ν))
  have hχ := fr.corner_twist hm hsec hsat'
  have hlabpos : ∀ ε s, c ε (selTau D (cubeCorner t₀ t₁ ε s)) = (spec.lifts.head hlifts).2.2 s :=
    fun ε s => congrArg (fun l : fr.StrictLabel (m - 1) => l.2.2 s) (hc ε).2.1
  refine ⟨{
    inactive := fr.inactive
    cand := fun s ν => if ν then t₁ s else t₀ s
    γ := fr.γ
    label := fr.cubeLabel spec
    χ := fun ε => fr.twistAt (cubeCorner t₀ t₁ ε)
    η := fr.difference t₀ t₁
    c := c
    three_le := hm
    parity := hpar
    char_eq := hχ
    cand_injective := fun a b h => by
      obtain ⟨h1, h2⟩ := fr.corner_inj hm hne hsat' h
      exact Prod.ext h1 h2
    cand_not_enlarged := hcand
    cand_not_bad := fun s ν h => hcand s ν ((hS D).1 h)
    cand_not_inactive := fr.corner_not_inactive hm hsat'
    inactive_not_enlarged := fun q hq => fr.not_mem_enlargedSet_of_inactive (hadm fun _ => false) hq
    cand_coprime := fun s ν h => hcand s ν ((hS D).2.1 _ h)
    cand_norm := fun s ν => (fr.corner_cand hm hsat' s ν).2.1
    cand_split := fun s ν => by
      have := fr.split_of_admissible (hadm fun _ => ν) s (hrec s)
      exact this
    γ_ne := (hadm fun _ => false).2.1
    η_other := fun s s' ν hss g hg => by
      obtain ⟨ε₁, -, hε₁s, hε₁s'⟩ := exists_corner hm s s' ν true fun e => absurd e hss
      let ε₂ := Function.update ε₁ s' false
      have hε₂s : ε₂ s = ν := by simp [ε₂, Function.update_of_ne hss, hε₁s]
      have h₀ : cubeCorner t₀ t₁ ε₁ s = cubeCorner t₀ t₁ ε₂ s := by rw [hx, hx, hε₁s, hε₂s]
      have hq : cubeCorner t₀ t₁ ε₁ s = if ν then t₁ s else t₀ s := by rw [hx, hε₁s]
      have e := fr.scalar_eq_on_decomposition hsec hT hS (hadm ε₁) (hadm ε₂)
        ((htab ε₁).trans (htab ε₂).symm) (Ne.symm hss) h₀ g (hq ▸ hg)
      rw [hx, hx, hε₁s'] at e
      simp only [ε₂, Function.update_self, ↓reduceIte, Bool.false_eq_true] at e
      simp only [Shape.difference, e, sub_self, mul_zero]
    base_inertia := fun s ν => by
      cases ν
      · have := fr.twistAt_selTau hsec hT hS (hadm fun _ => false) s
        exact this
      · have h := hunram s true (fun _ => false) (by simp)
        simp only [↓reduceIte] at h ⊢
        rw [h]
        rfl
    η_inertia := fun s ν => by
      have e := hχ (Function.update (fun _ => false) s true) (selTau D (if ν then t₁ s else t₀ s))
      rw [cornerSet_single, Finset.sum_singleton] at e
      have hε : (Function.update (fun _ => false) s true : Cube (Position m)) s = true := by simp
      cases ν
      · have a := hunram s false (Function.update (fun _ => false) s true)
          (by rw [hε]; simp)
        have b := fr.twistAt_selTau hsec hT hS (hadm fun _ => false) s
        simp only [Bool.false_eq_true, ↓reduceIte] at a e ⊢
        rw [a] at e
        change (0 : ZMod D.p) = _ + _ at e
        rw [show cubeCorner t₀ t₁ (fun _ => false) s = t₀ s from rfl] at b
        rw [b] at e
        linear_combination -e
      · have a := fr.twistAt_selTau hsec hT hS (hadm (Function.update (fun _ => false) s true)) s
        rw [hx, hε] at a
        have b := hunram s true (fun _ => false) (by simp)
        simp only [↓reduceIte] at a b e ⊢
        rw [a, b] at e
        change _ = (0 : ZMod D.p) + _ at e
        linear_combination -e
    c_mem := fun ε => (hc ε).1
    c_column := fun ε g => by
      rw [← residueMap_residueMap (show 1 ≤ 2 by norm_num) h2, (hc ε).2.2 g]
      exact (hspecF D d m fr spec _ (hsat ε)).2.2.2.2.2.2.2.2.2.1 g
    c_tame := fun s ε ε' => (hlabpos ε s).trans (hlabpos ε' s).symm
    label_value := fun s ε => by
      have hfacts := hspecF D d m fr spec _ (hsat ε)
      have hτv : fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column
          (selTau D (cubeCorner t₀ t₁ ε s)) = spec.column.2.2 s :=
        congrArg (fun l : fr.StrictLabel 2 => l.2.2 s) hfacts.2.2.2.2.2.2.2.1
      have hq := (hadm ε).1 s
      have hqS' : cubeCorner t₀ t₁ ε s ∉ enlargedSet D := hq.1
      have hγ := fr.twistAt_selTau hsec hT hS (hadm ε) s
      obtain ⟨y, z, hyz, hz⟩ := exists_label_value (fun h => hqS' ((hS D).1 h))
        (hτin _ hqS') (by rw [hγ]; exact (hadm ε).2.1 s) (hfacts.2.2.2.2.2.2.1.2.2 _)
        (by rw [hfacts.2.2.2.2.2.2.2.2.2.1]; exact hcolI _ hqS' _ (hτin _ hqS'))
      rw [hγ] at hyz
      have hex : ∃ s' : Residue D d.lattice 1, ∃ y z : Lat D d.lattice,
          (z : SpaceP D.p D.n) = (D.Z ^ (fr.γ s).val - 1) (y : SpaceP D.p D.n) ∧
            spec.column.2.2 s = Submodule.Quotient.mk z ∧ s' = Submodule.Quotient.mk y :=
        ⟨_, y, z, hyz, hτv ▸ hz, rfl⟩
      obtain ⟨y', z', h1, h2', h3⟩ := Classical.epsilon_spec hex
      refine ⟨y', z', h1, ?_, h3⟩
      show residueMap D d.lattice _ (c ε (selTau D (cubeCorner t₀ t₁ ε s))) = _
      rw [(hc ε).2.2, hτv]
      exact h2'
    prefix_label := fun i => (hfirst.1 i).1.2.1
    label_pairing := hfirst.2.1.2.2.2.2 }, rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl,
    spec.lifts.head hlifts, hℓ₀, fun ε => ⟨(hc ε).2.1, (hc ε).2.2⟩⟩

theorem exists_control (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hsep : SeparatingSetSpec) {spec : fr.Specification}
    {t₀ t₁ : ActiveTuple m D.F} {K : ControlData D d m} (hm : 3 ≤ m)
    (hpar : (-1 : ℤˣ) ^ m = levelSign D d.lattice) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (hK : fr.IsCubeControl spec t₀ t₁ K) :
    ∃ Q : CubeData D d m, Q.inactive = fr.inactive ∧
      (∀ s ν, Q.cand s ν = if ν then t₁ s else t₀ s) ∧ Q.γ = fr.γ ∧
      Q.η = fr.difference t₀ t₁ ∧ Q.label = fr.cubeLabel spec ∧
      (∀ ε, Q.χ ε = fr.twistAt (cubeCorner t₀ t₁ ε)) ∧
      (∃ ℓ ∈ spec.lifts, ∀ ε, fr.strictLabel (m - 1) (cubeCorner t₀ t₁ ε) (Q.c ε) = ℓ ∧
        ∀ g, residueMap D d.lattice (show 2 ≤ m - 1 by omega) (Q.c ε g) =
          fr.labelledRep (cubeCorner t₀ t₁ ε) 2 spec.column g) ∧
      IsControlP Q ↑fr.separators K := by
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7⟩ :=
    fr.exists_cubeData hT hsecs hS hL hζ hcols hsep hm hpar hne hsat
  exact ⟨Q, h1, h2, h3, h4, h5, h6, h7, hK Q h1 h2 h3 h4 h5⟩

end Shape

end B0199.Moment.Cube
