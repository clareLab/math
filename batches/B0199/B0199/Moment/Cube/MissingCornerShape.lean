module

public import B0199.Moment.Cube.PrefixCorners
public import B0199.Moment.Cube.SupportProfile

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem exists_third {m : ℕ} (hm : 3 ≤ m) (s s' : Position m) : ∃ s'', s'' ≠ s ∧ s'' ≠ s' := by
  by_contra h
  have hsub : (univ : Finset (Position m)) ⊆ {s, s'} := fun x _ => by
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h ⟨x, hx.1, hx.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : ({s, s'} : Finset (Position m)).card ≤ 2 := Finset.card_le_two
  omega

theorem exists_corner {m : ℕ} (hm : 3 ≤ m) (s s' : Position m) (μ ν : Bool)
    (h : s = s' → μ = ν) : ∃ ε : Cube (Position m), ε ≠ (fun _ => true) ∧ ε s = μ ∧ ε s' = ν := by
  obtain ⟨s'', h1, h2⟩ := exists_third hm s s'
  refine ⟨fun x => if x = s'' then false else if x = s then μ else ν, fun e => ?_, ?_, ?_⟩
  · simpa using congrFun e s''
  · simp [Ne.symm h1]
  · by_cases hs : s' = s
    · subst hs
      simp [Ne.symm h1, h rfl]
    · simp [Ne.symm h2, hs]

theorem cubeCorner_apply {m : ℕ} {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple m F)
    (ε : Cube (Position m)) (s : Position m) :
    cubeCorner t₀ t₁ ε s = if ε s then t₁ s else t₀ s := rfl

theorem cubeCorner_true {m : ℕ} {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple m F) :
    cubeCorner t₀ t₁ (fun _ => true) = t₁ := rfl

theorem cubeCorner_false {m : ℕ} {F : Type} [Field F] [NumberField F]
    (t₀ t₁ : ActiveTuple m F) : cubeCorner t₀ t₁ (fun _ => false) = t₀ := rfl

namespace Shape

variable {d : LowDatum D} {m : ℕ} (fr : Shape D d m)

section

variable {spec : fr.Specification} {t₀ t₁ : ActiveTuple m D.F}

theorem corner_cand (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (s : Position m) (ν : Bool) :
    (if ν then t₁ s else t₀ s) ∈ candP D m fr.H (fr.record s) := by
  obtain ⟨ε, hε, hs, -⟩ := exists_corner hm s s ν ν fun _ => rfl
  have := (hsat ε hε).1.1 s
  rwa [cubeCorner_apply, hs] at this

theorem corner_ne (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    {s s' : Position m} (hss : s ≠ s') (μ ν : Bool) :
    (if μ then t₁ s else t₀ s) ≠ (if ν then t₁ s' else t₀ s') := by
  obtain ⟨ε, hε, hs, hs'⟩ := exists_corner hm s s' μ ν fun e => absurd e hss
  have := fr.ne_of_ne (hsat ε hε).1 hss
  rwa [cubeCorner_apply, cubeCorner_apply, hs, hs'] at this

theorem corner_not_inactive (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (s : Position m) (ν : Bool) : (if ν then t₁ s else t₀ s) ∉ fr.inactive := by
  obtain ⟨ε, hε, hs, -⟩ := exists_corner hm s s ν ν fun _ => rfl
  have := fr.ne_inactive (hsat ε hε).1 s
  rwa [cubeCorner_apply, hs] at this

theorem admissible_top (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    fr.IsAdmissible t₁ := by
  have h0 := (hsat (fun _ => false) fun e => by simpa using congrFun e (posA m)).1
  refine ⟨fun s => by simpa using fr.corner_cand hm hsat s true, h0.2.1, ?_, h0.2.2.2⟩
  intro P Q hPQ
  rcases P with q | s <;> rcases Q with q' | s'
  · exact congrArg Sum.inl (Subtype.ext hPQ)
  · exfalso
    have hq : (q : PrimeIdeal D.F) = t₁ s' := hPQ
    have := fr.corner_not_inactive hm hsat s' true
    simp only [ite_true] at this
    exact this (hq ▸ q.2)
  · exfalso
    have hq : t₁ s = (q' : PrimeIdeal D.F) := hPQ
    have := fr.corner_not_inactive hm hsat s true
    simp only [ite_true] at this
    exact this (hq ▸ q'.2)
  · have hq : t₁ s = t₁ s' := hPQ
    by_contra hne
    have hss : s ≠ s' := fun e => hne (e ▸ rfl)
    have := fr.corner_ne hm hsat hss true true
    simp only [ite_true] at this
    exact this hq

theorem corner_inj (hm : 3 ≤ m) (hne : ∀ s, t₀ s ≠ t₁ s)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    {s s' : Position m} {μ ν : Bool}
    (h : (if μ then t₁ s else t₀ s) = (if ν then t₁ s' else t₀ s')) : s = s' ∧ μ = ν := by
  by_cases hss : s = s'
  · subst hss
    refine ⟨rfl, ?_⟩
    cases μ <;> cases ν
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (hne s)
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm (hne s)
    · rfl
  · exact absurd h (fr.corner_ne hm hsat hss μ ν)

theorem twist_eq_on_decomposition (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) {x x' : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x') (htab : fr.table x = fr.table x')
    {s₀ : Position m} (h₀ : x s₀ = x' s₀) :
    ∀ g ∈ decomposition D.L (.inl (x s₀)), (fr.twistAt x).1 g = (fr.twistAt x').1 g := by
  intro g hg
  apply Multiplicative.toAdd.injective
  rw [fr.twistAt_spec x hsec (fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩) g,
    fr.twistAt_spec x' hsec (fun s => ⟨(hadm'.1 s).1, (hadm'.1 s).2.1⟩) g]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = s₀
  · subst hs
    rw [h₀]
  · rw [fr.scalar_eq_on_decomposition hsec hT hS hadm hadm' htab hs h₀ g hg]

def tablePos : fr.TablePosition → Position m
  | .inl _ => posA m
  | .inr s => s

theorem primeAt_corner {ε : Cube (Position m)} (P : fr.TablePosition)
    (hP : ε (fr.tablePos P) = true) :
    fr.primeAt (cubeCorner t₀ t₁ ε) P = fr.primeAt t₁ P := by
  rcases P with q | s
  · rfl
  · change (if ε s then t₁ s else t₀ s) = t₁ s
    rw [show ε s = true from hP]
    simp

theorem table_top (hm : 3 ≤ m)
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) :
    fr.table t₁ = spec.table := by
  funext P Q
  obtain ⟨ε, hε, hP, hQ⟩ := exists_corner hm (fr.tablePos P) (fr.tablePos Q) true true
    fun _ => rfl
  have h := congrFun (congrFun (hsat ε hε).2.2.1 P) Q
  simp only [Shape.table, fr.primeAt_corner P hP, fr.primeAt_corner Q hQ] at h
  exact h

theorem corner_twist (hm : 3 ≤ m) (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (hsat : ∀ ε, ε ≠ (fun _ => true) → fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε))
    (ε : Cube (Position m)) (g : Gal(D.L/D.F)) :
    Multiplicative.toAdd ((fr.twistAt (cubeCorner t₀ t₁ ε)).1 g) =
      Multiplicative.toAdd ((fr.twistAt (cubeCorner t₀ t₁ fun _ => false)).1 g) +
        ∑ s ∈ cornerSet ε, fr.difference t₀ t₁ s g := by
  have hx : ∀ (ε : Cube (Position m)) s, cubeCorner t₀ t₁ ε s ∉ enlargedSet D ∧
      Ideal.absNorm (cubeCorner t₀ t₁ ε s).asIdeal ≡ 1 [MOD D.p] := by
    intro ε s
    have h := fr.corner_cand hm hsat s (ε s)
    rw [← cubeCorner_apply] at h
    exact ⟨h.1, h.2.1⟩
  rw [fr.twistAt_spec _ hsec (hx ε) g, fr.twistAt_spec _ hsec (hx _) g, Algebra.cornerSet,
    Finset.sum_filter, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cubeCorner_apply, cubeCorner_apply]
  cases h : ε s
  · simp
  · simp only [ite_true, Bool.false_eq_true, ite_false, Shape.difference]
    ring

end

end Shape

end B0199.Moment.Cube
