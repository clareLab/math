module

public import B0194.Rank.FreeQuotient
public import B0194.Rank.FiniteImages
public import B0194.Rank.GraphClassTwist

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u

variable {F G H : Type u} [Group F] [Group G] [Group H] {K L : Subgroup G}

structure RankTransfer (K : Subgroup G) : Prop where
  rank_eq : ∀ p : SylvesterRank (MonoidAlgebra ℂ G),
    (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ p.rank A) →
    AgreesOnSubgroup p K → ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), p.rank A = vnRank A
  twists : ∀ {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    Twists (π.comp K.subtype) → Twists π

theorem mapDomain_comp_matrix {F G H : Type*} [Group F] [Group G] [Group H]
    (f : F →* G) (g : G →* H) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ F) m n) :
    (A.map (mapDomain f)).map (mapDomain g) = A.map (mapDomain (g.comp f)) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply]
  induction A a b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mapDomain_add, hx, hy]
  | single x c => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl

theorem AgreesOnSubgroup.of_injective {p : SylvesterRank (MonoidAlgebra ℂ G)}
    {i : F →* G} (hi : Function.Injective i)
    (h : ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n), p.rank (A.map (mapDomain i)) = vnRank A)
    (hk : K ≤ i.range) : AgreesOnSubgroup p K := by
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), i.rangeRestrict_surjective⟩
  let j := e.symm.toMonoidHom.comp (Subgroup.inclusion hk)
  have he : i.comp j = K.subtype := MonoidHom.ext fun x => congrArg Subtype.val
    (e.apply_symm_apply (Subgroup.inclusion hk x))
  intro m n A
  rw [← he, ← mapDomain_comp_matrix, h]
  exact vnRank_map_hom (e.symm.injective.comp (Subgroup.inclusion_injective hk)) A

theorem RankTransfer.agrees {p : SylvesterRank (MonoidAlgebra ℂ G)}
    (hd : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ p.rank A)
    (ha : AgreesOnSubgroup p K) (h : RankTransfer (K.comap L.subtype)) :
    AgreesOnSubgroup p L := by
  let r := p.comap (mapDomainRingHom ℂ L.subtype)
  refine h.rank_eq r ?_ ?_
  · intro m n A
    rw [← vnRank_map_hom L.subtype_injective A]
    exact hd _ _ _
  intro m n A
  let j := comapInclusion L.subtype K
  change p.rank ((A.map (mapDomain _)).map (mapDomain L.subtype)) = _
  rw [mapDomain_comp_matrix, show L.subtype.comp (K.comap L.subtype).subtype =
    K.subtype.comp j from rfl, ← mapDomain_comp_matrix, ha]
  exact vnRank_map_hom (comapInclusion_injective L.subtype_injective K) A

theorem RankTransfer.restrict {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}
    (ht : Twists (π.comp K.subtype)) (h : RankTransfer (K.comap L.subtype)) :
    Twists (π.comp L.subtype) :=
  h.twists (π.comp L.subtype) (Twists.comp_injective (π.comp K.subtype)
    (i := comapInclusion L.subtype K) ht
    (comapInclusion_injective L.subtype_injective K))

theorem RankTransfer.trans (h : RankTransfer L) (hk : RankTransfer (K.comap L.subtype)) :
    RankTransfer K :=
  ⟨fun p hd ha => h.rank_eq p hd (agrees hd ha hk),
    fun π ht => h.twists π (restrict (π := π) ht hk)⟩

theorem RankTransfer.top : RankTransfer (⊤ : Subgroup G) := by
  let i : G →* (⊤ : Subgroup G) := (MonoidHom.id G).codRestrict ⊤ fun _ => trivial
  have hi : Function.Injective i := fun _ _ he => congrArg Subtype.val he
  constructor
  · intro p _ h m n A
    have he := h m n (A.map (mapDomain i))
    rw [mapDomain_comp_matrix, vnRank_map_hom hi, show (⊤ : Subgroup G).subtype.comp i =
      MonoidHom.id G from rfl, mapDomain_id_matrix] at he
    exact he
  · intro d π ht
    exact Twists.comp_injective (π.comp (⊤ : Subgroup G).subtype) (i := i) ht hi

theorem RankTransfer.free {α : Type u} (q : G →* FreeGroup α) : RankTransfer q.ker := by
  exact ⟨fun p hd h _ _ A => le_antisymm (rank_le_of_free_quotient q p h A) (hd _ _ A),
    fun π => twists_of_free_quotient q π⟩

theorem RankTransfer.coamenable (hk : IsCoamenable K) : RankTransfer K := by
  refine ⟨?_, fun π => twists_of_isCoamenable π _ hk⟩
  intro p hd h m n A
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
  refine relativelyMaximal_of_isCoamenable K hk ⊤ (p.comap (toComplexHom ⊤ G))
    (fun _ _ Y => hd _ _ (Y.map (toComplex ⊤))) ?_ m n B
  intro m n X
  have hh : (X.map (mapDomain K.subtype)).map (toComplex ⊤) =
      (X.map (toComplex ⊤)).map (mapDomain K.subtype) :=
    Matrix.ext fun i j => toComplex_mapDomain ⊤ (X i j)
  change p.rank ((X.map (mapDomain K.subtype)).map (toComplex ⊤)) =
    vnRank ((X.map (mapDomain K.subtype)).map (toComplex ⊤))
  rw [hh, vnRank_map_hom K.subtype_injective, h]

theorem RankTransfer.of_local (h : ∀ S : Finset G, ∃ L : Subgroup G,
    (∀ g ∈ S, g ∈ L) ∧ RankTransfer (K.comap L.subtype)) : RankTransfer K := by
  constructor
  · intro p hd ha m n A
    obtain ⟨L, hl, B, rfl⟩ := exists_subgroup_matrix
      (fun L => RankTransfer (K.comap L.subtype)) h A
    rw [vnRank_map_subtype]
    exact agrees hd ha hl m n B
  · intro d π ht
    apply twists_of_local
    intro S
    obtain ⟨L, hs, hl⟩ := h S
    exact ⟨L, hs, restrict (π := π) ht hl⟩

end B0194
