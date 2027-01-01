module

public import B0199.Pieces.Blocks

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

theorem isStableUnder_map_proj_mul (a b : Fin D.length)
    {E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E) :
    IsStableUnder (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)))
      ((D.part b).map (D.proj a * E)) := by
  have hF := (isEquivariantP_proj D a).mul hE
  have hb := isStableUnder_actionFamily.mp (D.simple b).1
  rw [isStableUnder_actionFamily]
  refine ⟨fun g _ ⟨z, hz, hze⟩ => ⟨_, hb.1 g z hz, ?_⟩, fun _ ⟨z, hz, hze⟩ => ⟨_, hb.2 z hz, ?_⟩⟩
  · rw [← hze]
    exact hF.1 g z
  · rw [← hze]
    exact hF.2 z

theorem proj_dichotomy (a : Fin D.length)
    {E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E)
    (hidem : ∀ x ∈ D.part a, D.proj a (E (D.proj a (E x))) = D.proj a (E x)) :
    (∀ x ∈ D.part a, D.proj a (E x) = x) ∨ ∀ x ∈ D.part a, D.proj a (E x) = 0 := by
  have hle : (D.part a).map (D.proj a * E) ≤ D.part a := by
    rintro _ ⟨z, -, rfl⟩
    exact D.mem a _
  rcases (D.simple a).2.2 _ hle (isStableUnder_map_proj_mul D a a hE) with h | h
  · right
    intro x hx
    have : (D.proj a * E) x ∈ (D.part a).map (D.proj a * E) := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this
  · left
    intro x hx
    have hx' : x ∈ (D.part a).map (D.proj a * E) := by rw [h]; exact hx
    obtain ⟨x', hx'', rfl⟩ := hx'
    exact hidem x' hx''

theorem isGenerating_of_block (s : Finset (Fin D.length)) (Q : Piece A)
    (hQ : ∀ x, Q.proj x = blockProj D s x)
    (hcross : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∀ E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E →
      ∀ x ∈ D.part b, D.proj a (E x) = 0)
    (χ : PChar p F L)
    (u : cocyclesP p (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1))
    (hu : Submodule.Quotient.mk u ∈ A.selmerTwist χ)
    (hnc : ∀ a ∈ s, ¬ ∃ x, ∀ g, D.proj a (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x) :
    IsGeneratingP p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q) χ := by
  have hint := twistP_intertwine p (fun g x => pieceRetraction_rep A Q g x)
    (pieceRetraction_op A Q) χ.1
  let w := cocycleMapP p _ _ (pieceRetraction A Q) hint u
  have hw := mem_selmerP_of_map p (pieceRetraction_rep A Q) (pieceRetraction_op A Q)
    (localMap_pieceRetraction A Q) u w (fun _ => rfl) hu
  refine ⟨w, hw, fun e he hZ hee h0 => ?_⟩
  rintro ⟨y, hy⟩
  let E := pieceConjugate A Q e
  have hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E :=
    isEquivariantP_pieceConjugate A Q e he hZ
  have hEapp : ∀ x, E x = pieceInclusion A Q (e (pieceRetraction A Q x)) := fun x => rfl
  have hEE : ∀ x, E (E x) = E x := by
    intro x
    rw [hEapp (E x), hEapp x, pieceRetraction_inclusion, ← mul_apply_eq_comp, hee]
  have hEpart : ∀ x, blockProj D s (E x) = E x := by
    intro x
    rw [← hQ]
    exact Q.proj_self _ (inclusionP_mem p _)
  have hEproj : ∀ x, E (blockProj D s x) = E x := by
    intro x
    have h1 : pieceRetraction A Q (blockProj D s x) = pieceRetraction A Q x := by
      apply pieceInclusion_injective A Q
      rw [pieceInclusion_retraction, pieceInclusion_retraction, hQ, hQ]
      exact blockProj_blockProj D s x
    rw [hEapp, hEapp x, h1]
  have hK : ∀ a ∈ s, ∀ z, D.proj a (E z) = D.proj a (E (D.proj a z)) := by
    intro a ha z
    rw [← hEproj z, blockProj_apply, map_sum, map_sum, Finset.sum_eq_single a]
    · intro b hb hba
      exact hcross a ha b hb (Ne.symm hba) E hE _ (D.mem b z)
    · intro h
      exact absurd ha h
  have hdich : ∀ a ∈ s, (∀ x ∈ D.part a, D.proj a (E x) = x) ∨
      ∀ x ∈ D.part a, D.proj a (E x) = 0 := fun a ha =>
    proj_dichotomy D a hE fun x _ => by rw [← hK a ha (E x), hEE]
  have hcob : ∀ g, E (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g (pieceInclusion A Q y) -
        pieceInclusion A Q y := by
    intro g
    have := congrArg (pieceInclusion A Q) (hy g)
    rw [map_sub, twistP_intertwine p (fun g y => pieceInclusion_rep A Q g y)
      (pieceInclusion_op A Q) χ.1 g y] at this
    exact this
  by_cases hall : ∃ a ∈ s, ∀ x ∈ D.part a, D.proj a (E x) = x
  · obtain ⟨a, ha, hid⟩ := hall
    apply hnc a ha
    refine ⟨D.proj a (pieceInclusion A Q y), fun g => ?_⟩
    rw [← hid (D.proj a (u.1 g)) (D.mem a _), ← hK a ha, hcob g, map_sub,
      twistP_intertwine p (isEquivariantP_proj D a).1 (isEquivariantP_proj D a).2 χ.1 g]
  · push Not at hall
    have hzero : ∀ a ∈ s, ∀ x ∈ D.part a, D.proj a (E x) = 0 := fun a ha =>
      (hdich a ha).resolve_left fun h => by
        obtain ⟨x, hx, hne⟩ := hall a ha
        exact hne (h x hx)
    have hE0 : ∀ x, E x = 0 := by
      intro x
      rw [← hEpart x, blockProj_apply]
      exact Finset.sum_eq_zero fun a ha => by rw [hK a ha]; exact hzero a ha _ (D.mem a x)
    apply h0
    refine LinearMap.ext fun z => ?_
    have h1 : pieceInclusion A Q (e z) = E (pieceInclusion A Q z) := by
      rw [hEapp, pieceRetraction_inclusion]
    rw [LinearMap.zero_apply, ← pieceRetraction_inclusion A Q (e z), h1, hE0, map_zero]

theorem exists_cocycle_of_selmer_part (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hKE : TwistKummerEndP A) (j : Fin D.length) (χ : PChar p F L)
    (hj : selmerP p L (partRep A D j) (partOp A D j) A.badPrimes (partConditions A D j) χ ≠ ⊥) :
    ∃ t : cocyclesP p (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1),
      Submodule.Quotient.mk t ∈ A.selmerTwist χ ∧ (∀ g, t.1 g ∈ D.part j) ∧
      ¬ ∃ x, ∀ g, D.proj j (t.1 g) =
        twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
  obtain ⟨t₀, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hint := twistP_intertwine p (fun g y => partInclusion_rep A D j g y)
    (partInclusion_op A D j) χ.1
  let t := cocycleMapP p _ _ (partInclusion A D j) hint t₀
  have hloc : LocalMapP p (partRep A D j) (partOp A D j) (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) (partInclusion A D j) (partConditions A D j)
      A.twistKummer := by
    intro v ψ u₀ w hw hu₀
    obtain ⟨k, hk, hku⟩ := hu₀
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ k
    have hPj := isEquivariantP_proj D j
    have hz' := localMap_of_equivariant hEq hF hKE (D.proj j) hPj v ψ z
      (cocycleMapP p _ _ (D.proj j) (localTwistP_intertwine hPj v ψ) z) (fun _ => rfl) hk
    have hincl : ∀ d y, partInclusion A D j
        (localTwistP p L (partRep A D j) (partOp A D j) v ψ d y) =
        localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
          (partInclusion A D j y) := partInclusion_twist A D j v ψ
    have h1 := congrArg (h1MapP p _ _ (partInclusion A D j) hincl) hku
    simp only [h1MapP_mk] at h1
    have hw' : (Submodule.Quotient.mk w : H1P p
        (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ)) =
        Submodule.Quotient.mk (cocycleMapP p _ _ (partInclusion A D j) hincl u₀) := by
      congr 1
      exact Subtype.ext (funext fun d => hw d)
    rw [hw', ← h1]
    have he : cocycleMapP p _ _ (partInclusion A D j) hincl
        (cocycleMapP p _ _ (partRetraction A D j) (partRetraction_twist A D j v ψ) z) =
        cocycleMapP p _ _ (D.proj j) (localTwistP_intertwine hPj v ψ) z :=
      Subtype.ext (funext fun d => partInclusion_retraction A D j _)
    rw [he]
    exact hz'
  refine ⟨t, mem_selmerP_of_map p (partInclusion_rep A D j) (partInclusion_op A D j) hloc t₀ t
    (fun _ => rfl) hc, fun g => inclusionP_mem p _, ?_⟩
  rintro ⟨x, hx⟩
  apply hc0
  rw [mk_eq_zero_iffP]
  refine ⟨partRetraction A D j x, fun g => ?_⟩
  have h1 := congrArg (partRetraction A D j) (hx g)
  have hself : D.proj j (t.1 g) = t.1 g := D.proj_self j _ (inclusionP_mem p _)
  rw [hself, map_sub, twistP_intertwine p (fun g x => partRetraction_rep A D j g x)
    (partRetraction_op A D j) χ.1 g x] at h1
  rw [← h1]
  exact (partRetraction_inclusion A D j _).symm

end B0199.Cyclic
