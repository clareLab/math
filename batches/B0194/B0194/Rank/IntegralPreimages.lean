module

public import B0194.Rank.FreePermutationExtension
public import B0194.Rank.IntegralExtension

@[expose] public noncomputable section

namespace B0194

universe u

variable {F G H : Type u} [Group F] [Group G] [Group H]

def IntegralPreimages (p : F →* G) : Prop :=
  ∀ D : Subgroup G, IntegralRanks D → TwistPreimages D →
    IntegralRanks (D.comap p) ∧ TwistPreimages (D.comap p)

theorem IntegralPreimages.comp {p : F →* G} {q : H →* F}
    (hp : IntegralPreimages p) (hq : IntegralPreimages q) : IntegralPreimages (p.comp q) := by
  intro D hd ht
  obtain ⟨hr, hh⟩ := hp D hd ht
  exact hq _ hr hh

theorem TwistPreimages.of_injective {p : F →* G} (h : TwistPreimages G)
    (hp : Function.Injective p) : TwistPreimages F :=
  h.comap p (locallyIndicable_ker_injective hp)

theorem IntegralPreimages.of_injective {p : F →* G} (hp : Function.Injective p) :
    IntegralPreimages p := by
  intro D hd ht
  exact ⟨hd.of_injective (comapInclusion_injective hp D),
    ht.of_injective (comapInclusion_injective hp D)⟩

theorem IntegralPreimages.restrict {p : F →* G} (hp : IntegralPreimages p) (S : Subgroup G) :
    IntegralPreimages (comapInclusion p S) := by
  intro D hd ht
  let e := D.equivMapOfInjective S.subtype S.subtype_injective
  obtain ⟨hr, hh⟩ := hp (D.map S.subtype)
    (hd.of_injective (i := e.symm.toMonoidHom) e.symm.injective)
    (ht.of_injective (p := e.symm.toMonoidHom) e.symm.injective)
  let L := D.comap (comapInclusion p S)
  let j := ((S.comap p).subtype.comp L.subtype).codRestrict ((D.map S.subtype).comap p)
    fun x => ⟨comapInclusion p S x.val, x.property, rfl⟩
  have hj : Function.Injective j := fun _ _ he =>
    have hv := congrArg Subtype.val he
    Subtype.ext (Subtype.ext hv)
  exact ⟨hr.of_injective hj, hh.of_injective hj⟩

theorem IntegralPreimages.of_tree (T : TreeAction F) (p : F →* G)
    (hi : ∀ v, Function.Injective (p.comp (T.stab v).subtype)) : IntegralPreimages p := by
  intro D hd ht
  let U := T.comap (D.comap p).subtype
  have hv (v : U.V) : IntegralRanks (U.stab v) ∧ TwistPreimages (U.stab v) := by
    let j := (comapInclusion p D).comp (U.stab v).subtype
    have hj : Function.Injective j := by
      intro x y he
      let i := comapInclusion (D.comap p).subtype (T.stab v)
      have ha : i x = i y := hi v (congrArg Subtype.val he)
      exact comapInclusion_injective (D.comap p).subtype_injective (T.stab v) ha
    exact ⟨hd.of_injective hj, ht.of_injective hj⟩
  have hr := rankDenominator_of_selection U (d := 1) zero_lt_one
    (fun v => (hv v).1.denominator) (fun v => (hv v).2.1.selection)
  exact ⟨fun m n A => by simpa using hr m n A,
    twistPreimages_treeClosed _ U fun v => (hv v).2⟩

theorem GroupDouble.integralPreimages (i : H →* G) : IntegralPreimages (fold i) := by
  have hr := IntegralPreimages.of_tree (PermutedBasis.tree (action i) (action_permuted i))
    SemidirectProduct.rightHom (PermutedBasis.injective_on_stabilizers _ _)
  exact hr.comp (IntegralPreimages.of_injective (inclusion_injective i))

theorem FreePermutationExtension.integralPreimages (J : Subgroup G) :
    IntegralPreimages (projection J) :=
  IntegralPreimages.of_tree (PermutedBasis.tree (action J) (permuted J))
    (projection J) (PermutedBasis.injective_on_stabilizers _ _)

def IntegralPreimageRanks (G : Type u) [Group G] : Prop :=
  ∀ (F : Type u) [Group F] (p : F →* G), IntegralPreimages p →
    IntegralRanks F ∧ MaximalComplexRank F ∧
      ∀ d : ℕ, ∀ π : F →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists π

theorem IntegralPreimageRanks.comap {p : F →* G} (h : IntegralPreimageRanks G)
    (hp : IntegralPreimages p) : IntegralPreimageRanks F :=
  fun H _ q hq => h H (p.comp q) (hp.comp hq)

theorem IntegralPreimageRanks.self_of_id (h : IntegralPreimageRanks G) :
    IntegralRanks G ∧ MaximalComplexRank G ∧
      ∀ d : ℕ, ∀ π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists π :=
  h G (MonoidHom.id G) (IntegralPreimages.of_injective Function.injective_id)

theorem integralPreimageRanks_of_twistPreimages (hi : IntegralRanks G)
    (ht : TwistPreimages G) : IntegralPreimageRanks G := by
  intro F _ p hp
  obtain ⟨hr, hh⟩ := hp ⊤ (hi.of_injective (⊤ : Subgroup G).subtype_injective)
    (ht.of_injective (⊤ : Subgroup G).subtype_injective)
  let j := (MonoidHom.id F).codRestrict ((⊤ : Subgroup G).comap p) fun _ => trivial
  have hj : Function.Injective j := fun _ _ he => congrArg Subtype.val he
  exact ⟨hr.of_injective hj, (hh.of_injective hj).1.maximal, fun _ => (hh.of_injective hj).twists⟩

end B0194
