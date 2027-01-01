module

public import B0199.Moment.Means.SumConditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem isLocallyConstant_finset_sum {X ι : Type} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ZMod D.p) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def IsAllowedTuple (x : ActiveTuple m D.F) : Prop :=
  ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p]

theorem twistAt_spec (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (fr : Shape D d m) (x : ActiveTuple m D.F) (hx : IsAllowedTuple x) :
    ∀ g, Multiplicative.toAdd ((fr.twistAt x).1 g) =
      Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g := by
  have hfam := fun s => (hsec D d).2.2.2.2.1 (x s) (hx s).1 (hx s).2 1 rfl
  let χ₀ : Gal(D.L/D.F) →* Multiplicative (ZMod D.p) :=
    { toFun := fun g => Multiplicative.ofAdd
        (Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g)
      map_one' := by
        have h1 : ∀ s, sectionScalar d (x s) 1 1 = 0 := by
          intro s
          have h := (hfam s).2.1 1 1
          simp only [mul_one] at h
          exact left_eq_add.mp h
        simp [h1]
      map_mul' := by
        intro g h
        have hm : ∀ s, sectionScalar d (x s) 1 (g * h) =
            sectionScalar d (x s) 1 g + sectionScalar d (x s) 1 h := fun s => (hfam s).2.1 g h
        simp only [← ofAdd_add]
        congr 1
        simp only [map_mul, toAdd_mul, hm, mul_add, Finset.sum_add_distrib]
        ring }
  have hlc : IsLocallyConstant χ₀ := by
    have h1 : IsLocallyConstant fun g : Gal(D.L/D.F) =>
        Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g :=
      (fr.base.2.comp _).add (isLocallyConstant_finset_sum _ _ fun s _ =>
        ((hfam s).1.comp fun t => fr.γ s * t))
    exact h1.comp (Multiplicative.ofAdd : ZMod D.p → Multiplicative (ZMod D.p))
  have : Nonempty (PChar D.p D.F D.L) := ⟨⟨1, by exact IsLocallyConstant.const 1⟩⟩
  unfold Shape.twistAt
  exact Classical.epsilon_spec (p := fun χ : PChar D.p D.F D.L => ∀ g,
      Multiplicative.toAdd (χ.1 g) =
        Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g)
    ⟨⟨χ₀, hlc⟩, fun g => rfl⟩

theorem twistAt_inertia (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (fr : Shape D d m) (x : ActiveTuple m D.F) (hx : IsAllowedTuple x) (q : PrimeIdeal D.F)
    (hq : q ∉ enlargedSet D) (hqx : ∀ s, q ≠ x s) :
    ∀ g ∈ inertiaAt D q, (fr.twistAt x).1 g = fr.base.1 g := by
  intro g hg
  apply Multiplicative.toAdd.injective
  rw [twistAt_spec hsec fr x hx g]
  have h0 : ∀ s, sectionScalar d (x s) 1 g = 0 := fun s =>
    ((hsec D d).2.2.2.2.1 (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.1 q hq (hqx s) g hg
  simp [h0]

theorem not_dvd_of_allowed (hES : Arith.EnlargedSetSpec) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hES D).2.1 q h)

theorem base_eq_one (fr : Shape D d m) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    (hb : q ∉ supportSet D.p D.L (enlargedSet D) fr.base) :
    ∀ g ∈ inertiaAt D q, fr.base.1 g = 1 := by
  intro g hg
  by_contra h
  exact hb ⟨hq, g, hg, h⟩

theorem twistAt_selTau (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (fr : Shape D d m) (x : ActiveTuple m D.F) (hx : IsAllowedTuple x)
    (hinj : Function.Injective x) (s : Position m)
    (hb : x s ∉ supportSet D.p D.L (enlargedSet D) fr.base) :
    Multiplicative.toAdd ((fr.twistAt x).1 (selTau D (x s))) = fr.γ s := by
  have hτ : selTau D (x s) ∈ inertiaAt D (x s) :=
    (htame D (x s) (not_dvd_of_allowed hES (hx s).1)).1.1
  rw [twistAt_spec hsec fr x hx, base_eq_one fr (hx s).1 hb _ hτ, toAdd_one, zero_add,
    Finset.sum_eq_single s]
  · have h1 : sectionScalar d (x s) 1 (selTau D (x s)) = 1 :=
      ((hsec D d).2.2.2.2.1 (x s) (hx s).1 (hx s).2 1 rfl).2.2.1
    rw [h1, mul_one]
  · intro s' _ hs'
    have h0 : sectionScalar d (x s') 1 (selTau D (x s)) = 0 :=
      ((hsec D d).2.2.2.2.1 (x s') (hx s').1 (hx s').2 1 rfl).2.2.2.1 (x s) (hx s).1
        (fun h => hs' (hinj h.symm)) _ hτ
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem supportSet_twistAt (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (fr : Shape D d m) (x : ActiveTuple m D.F) (hx : IsAllowedTuple x)
    (hinj : Function.Injective x) (hγ : ∀ s, fr.γ s ≠ 0)
    (hb : ∀ s, x s ∉ supportSet D.p D.L (enlargedSet D) fr.base) :
    supportSet D.p D.L (enlargedSet D) (fr.twistAt x) =
      supportSet D.p D.L (enlargedSet D) fr.base ∪ Set.range x := by
  ext q
  constructor
  · rintro ⟨hq, g, hg, hne⟩
    by_cases hr : q ∈ Set.range x
    · exact Or.inr hr
    · refine Or.inl ⟨hq, g, hg, ?_⟩
      rw [← twistAt_inertia hsec fr x hx q hq (fun s h => hr ⟨s, h.symm⟩) g hg]
      exact hne
  · rintro (⟨hq, g, hg, hne⟩ | ⟨s, rfl⟩)
    · have hqx : ∀ s, q ≠ x s := fun s h => hb s (h ▸ ⟨hq, g, hg, hne⟩)
      refine ⟨hq, g, hg, ?_⟩
      rw [twistAt_inertia hsec fr x hx q hq hqx g hg]
      exact hne
    · refine ⟨(hx s).1, selTau D (x s),
        (htame D (x s) (not_dvd_of_allowed hES (hx s).1)).1.1, fun h => hγ s ?_⟩
      rw [← twistAt_selTau htame hES hsec fr x hx hinj s (hb s), h, toAdd_one]

end B0199.Moment.Means
