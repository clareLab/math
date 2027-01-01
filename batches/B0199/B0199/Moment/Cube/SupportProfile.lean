module

public import B0199.Moment.Cube.PrefixCorners

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem Shape.supportSet_twistAt (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hT : Local.TameGeneratorP)
    (hS : Arith.EnlargedSetSpec) (hadm : fr.IsAdmissible x) :
    supportSet D.p D.L (enlargedSet D) (fr.twistAt x) = ↑fr.inactive ∪ Set.range x := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  ext q
  constructor
  · rintro ⟨hq, g, hg, hne⟩
    by_contra hc
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_range, not_or, not_exists] at hc
    exact hne (fr.twistAt_inertia x hsec hadm hq hc.1 (fun s e => hc.2 s e.symm) hg)
  · rintro (hq | ⟨s, rfl⟩)
    · have hmem : q ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
        rw [hadm.2.2.2]
        exact hq
      obtain ⟨hqS, g, hg, hne⟩ := hmem
      refine ⟨hqS, g, hg, fun h1 => hne ?_⟩
      have e := fr.twistAt_spec x hsec hx g
      have hsum : ∑ s, fr.γ s * sectionScalar d (x s) 1 g = 0 :=
        Finset.sum_eq_zero fun s _ => by
          rw [(hsec (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.1 q hqS
            (fun e => fr.ne_inactive hadm s (e ▸ hq)) g hg, mul_zero]
      rw [h1, hsum, add_zero, toAdd_one] at e
      exact toAdd_eq_zero.mp e.symm
    · have hq := (hx s).1
      have hpq : (D.p : 𝓞 D.F) ∉ (x s).asIdeal := fun h => hq ((hS D).2.1 _ h)
      refine ⟨hq, selTau D (x s), (hT D _ hpq).1.1, fun h1 => (hadm.2.1 s) ?_⟩
      rw [← fr.twistAt_selTau hsec hT hS hadm s, h1, toAdd_one]

end B0199.Moment.Cube
