module

public import B0205.Crossed.CyclicConverse
public import B0205.Crossed.CyclicInjectivity
public import B0205.Crossed.PGroupTwist
public import B0194.Rank.RankRealization
public import B0194.Rank.DivisionEquivalence
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.SetTheory.Ordinal.Univ
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Ring.Shrink

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix Filter Topology
open scoped Classical

universe u v

namespace CrossedProduct

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U] {C : CrossedProduct E G R}

theorem CyclicInvariant.congr {r r' : SylvesterRank R}
    (he : ∀ m n (A : Mat R m n), r.rank A = r'.rank A) {H : Subgroup G}
    {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) : C.CyclicInvariant r' χ := by
  intro N _ m n A hA
  have h1 := h N m n A hA
  unfold SylvesterRank.rankOf at h1 ⊢
  rw [← he, ← he]
  exact h1

theorem CyclicInvariant.twist {φ : R →+* U} (p : SylvesterRank U) {H : Subgroup G}
    {χ : H →* Multiplicative ℤ} (hc : C.CyclicInvariant (p.comap φ) χ) {X : Type*} [Fintype X]
    [Nonempty X] (ρ : G →* Equiv.Perm X) :
    C.CyclicInvariant ((p.amplification X).comap (φ.mapMatrix.comp (C.twistHom ρ))) χ := by
  intro N _ m n A hA
  let B := C.twistFlat ρ A
  have hB : ∀ i j, C.IsSupportedIn H (B i j) := fun i j => (hA i.1 j.1).twistWith _ i.2 j.2
  have hh := hc.rankOf N B hB
  rw [twistFlat_twistFlat, SylvesterRank.rankOf_submatrix_equiv] at hh
  change (p.amplification X).rankOf
      ((C.twistFlat (cyclicShift χ N) A).map (φ.mapMatrix.comp (C.twistHom ρ))) =
    N * (p.amplification X).rank (A.map (φ.mapMatrix.comp (C.twistHom ρ)))
  rw [rankOf_amplification]
  have e1 : SylvesterRank.flatten
      ((C.twistFlat (cyclicShift χ N) A).map (φ.mapMatrix.comp (C.twistHom ρ))) =
      ((C.twistFlat (productShift ρ (cyclicShift χ N)) A).map φ).submatrix
        (swapAssocEquiv _ _ _) (swapAssocEquiv _ _ _) := by
    ext ⟨⟨i, c⟩, x⟩ ⟨⟨j, c'⟩, y⟩
    change φ (C.twistWith ρ (C.twistWith (cyclicShift χ N) (A i j) c c') x y) =
      φ (C.twistWith (productShift ρ (cyclicShift χ N)) (A i j) (x, c) (y, c'))
    rw [twistWith_twistWith, twistWith_productShift_swap]
  rw [e1, SylvesterRank.rankOf_submatrix_equiv]
  change p.rankOf _ / Fintype.card X = N * (p.rankOf (B.map φ) / Fintype.card X)
  have hh' : p.rankOf ((C.twistFlat (productShift ρ (cyclicShift χ N)) A).map φ) =
      N * p.rankOf (B.map φ) := hh
  rw [hh', mul_div_assoc]

end CrossedProduct

section Transfer

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]
  {C : CrossedProduct E G R}

theorem IsHughesFreeCP.map {D D' : Type*} [DivisionRing D] [DivisionRing D'] {ψ : R →+* D}
    (h : IsHughesFreeCP C D ψ) (e : D ≃+* D') : IsHughesFreeCP C D' (e.toRingHom.comp ψ) := by
  obtain ⟨hi, hc, hind⟩ := h
  refine ⟨e.injective.comp hi, ?_, ?_⟩
  · have hle : Subfield.closure (Set.range ψ) ≤
        (Subfield.closure (Set.range (e.toRingHom.comp ψ))).comap e.toRingHom := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Subfield.subset_closure ⟨x, rfl⟩
    rw [hc] at hle
    refine top_unique fun y (_ : y ∈ (⊤ : Subfield D')) => ?_
    have hy := hle (Subfield.mem_top (e.symm y))
    simpa using hy
  · intro H hg χ hs t ht s c hcs he
    have hle : Subfield.closure ((e.toRingHom.comp ψ) ''
        {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g}) ≤
        (Subfield.closure (ψ ''
          {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g})).comap
            e.symm.toRingHom := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have hmem : ψ x ∈ Subfield.closure (ψ ''
          {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g}) :=
        Subfield.subset_closure ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Subfield.mem_comap]
      simpa using hmem
    have he' : ∑ z ∈ s, e.symm (c z) * ψ (C.u t) ^ z = 0 := by
      have h1 := congrArg e.symm he
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, map_zpow₀]
      simp
    intro z hz
    have h2 := hind H hg χ hs t ht s (fun z => e.symm (c z)) (fun z hz => hle (hcs z hz)) he' z hz
    simpa using congrArg e h2

theorem small_of_closure_eq_top {R : Type u} [Ring R] {D : Type v} [DivisionRing D]
    (ψ : R →+* D) (hc : Subfield.closure (Set.range ψ) = ⊤) : Small.{u} D := by
  refine Cardinal.small_of_lift_mk_le_lift (c := max (Cardinal.mk R) Cardinal.aleph0) ?_
  have h1 : Cardinal.mk D ≤ Cardinal.mk (Subfield.closure (Set.range ψ)) :=
    Cardinal.mk_le_of_injective
      (f := fun x : D => (⟨x, by rw [hc]; exact Subfield.mem_top x⟩ :
        Subfield.closure (Set.range ψ)))
      (fun x y h => congrArg Subtype.val h)
  have h2 := h1.trans (Subfield.cardinalMk_closure_le_max (Set.range ψ))
  have h3 : Cardinal.lift.{u} (Cardinal.mk D) ≤
      Cardinal.lift.{u} (max (Cardinal.mk (Set.range ψ)) Cardinal.aleph0) :=
    Cardinal.lift_le.mpr h2
  rw [Cardinal.lift_max, Cardinal.lift_aleph0] at h3
  rw [Cardinal.lift_max, Cardinal.lift_aleph0]
  exact h3.trans (max_le_max Cardinal.mk_range_le_lift le_rfl)

theorem exists_hughesFree_in_universe {R : Type u} [Ring R] {C : CrossedProduct E G R}
    {D : Type v} [DivisionRing D] {ψ : R →+* D} (h : IsHughesFreeCP C D ψ) :
    ∃ (D' : Type u) (_ : DivisionRing D') (ψ' : R →+* D'), IsHughesFreeCP C D' ψ' := by
  have := small_of_closure_eq_top ψ h.2.1
  exact ⟨Shrink.{u} D, inferInstance, (Shrink.ringEquiv D).symm.toRingHom.comp ψ,
    h.map (Shrink.ringEquiv D).symm⟩

theorem IsHughesFreeCP.rowRank_eq {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    {φ₁ : R →+* D₁} {φ₂ : R →+* D₂} (hl : LocallyIndicable G) (h₁ : IsHughesFreeCP C D₁ φ₁)
    (h₂ : IsHughesFreeCP C D₂ φ₂) (m n : ℕ) (A : Mat R m n) :
    rowRank (A.map φ₁) = rowRank (A.map φ₂) := by
  have h := rank_eq_of_common_cyclicInvariant (divisionRank D₁) (divisionRank D₂) C φ₁ φ₂
    (divisionRank_faithful D₁) (divisionRank_isUnit D₁) (divisionRank_faithful D₂)
    (divisionRank_isUnit D₂) (fun H hn hg => by
      obtain ⟨χ, hp⟩ := hl H hn hg
      exact ⟨χ, hp, CrossedProduct.IsHughesFreeCP.cyclicInvariant h₁ χ hg hp,
        CrossedProduct.IsHughesFreeCP.cyclicInvariant h₂ χ hg hp⟩) A
  rw [SylvesterRank.rank_eq_rowRank, SylvesterRank.rank_eq_rowRank] at h
  exact_mod_cast h

end Transfer

theorem crossedProductUniqueness : Statements.CrossedProductUniqueness.{u} := by
  intro G E R _ _ _ C hl D₁ D₂ _ _ φ₁ φ₂ h₁ h₂
  have he := IsHughesFreeCP.rowRank_eq hl h₁ h₂
  exact ⟨he, (rowRank_eq_iff_unique_equiv φ₁ φ₂ h₁.2.1 h₂.2.1).mp he⟩

theorem crossedProductExactTwist : Statements.CrossedProductExactTwist.{u} := by
  intro G E R D X _ _ _ _ _ C φ hl hf ρ m n A
  rcases isEmpty_or_nonempty X with hX | hX
  · have h1 : rowRank ((C.twistMatrix ρ A).map φ) = 0 := by
      unfold rowRank
      rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨i, _⟩; exact (IsEmpty.false i.2).elim),
        finrank_bot]
    rw [h1, Fintype.card_eq_zero, zero_mul]
  · let φ' : R →+* Matrix X X D := φ.mapMatrix.comp (C.twistHom ρ)
    let p := (divisionRank D).amplification X
    have he := rank_eq_of_common_cyclicInvariant p (divisionRank D) C φ' φ
      ((divisionRank D).amplification_matrix_faithful (divisionRank_faithful D))
      ((divisionRank D).amplification_matrix_isUnit (divisionRank_isUnit D))
      (divisionRank_faithful D) (divisionRank_isUnit D)
      (fun H hn hg => by
        obtain ⟨χ, hp⟩ := hl H hn hg
        have h₀ := CrossedProduct.IsHughesFreeCP.cyclicInvariant hf χ hg hp
        exact ⟨χ, hp, h₀.twist (divisionRank D) ρ, h₀⟩) A
    have h1 : p.rank (A.map φ') = rowRank ((C.twistMatrix ρ A).map φ) / Fintype.card X := by
      change (divisionRank D).rankOf (SylvesterRank.flatten (A.map φ')) / _ = _
      unfold SylvesterRank.rankOf
      rw [SylvesterRank.rank_eq_rowRank, rowRank_submatrix_equiv]
      rfl
    rw [h1, SylvesterRank.rank_eq_rowRank] at he
    have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    rw [div_eq_iff hc.ne'] at he
    exact_mod_cast he.trans (mul_comm _ _)

theorem crossedProductApproximation : Statements.CrossedProductApproximation.{u} := by
  intro G E R I _ _ _ C l _ P hP
  have hl := locallyIndicable_of_growing P l hP
  have hω : ∀ ω : Ultrafilter I, (ω : Filter I) ≤ l → P.Growing ω :=
    fun ω hω H hn hg => (hP H hn hg).mono_left hω
  have key : ∀ (s : SylvesterRank R) (ω : Ultrafilter I), (ω : Filter I) ≤ l →
      ∃ (U : Type (u + 1)) (_ : Ring U) (φ : R →+* U) (p : SylvesterRank U),
        (∀ n (A : Mat U n n), p.rank A = 0 → A = 0) ∧
        (∀ n (A : Mat U n n), p.rank A = n → IsUnit A) ∧
        C.LocallyCyclicInvariant (p.comap φ) ∧
        ∀ m n (A : Mat R m n), Tendsto (fun i => s.rankOf (C.twistMatrix (leftAction (P.π i)) A) /
          Fintype.card (P.Q i)) ω (𝓝 (p.rank (A.map φ))) := by
    intro s ω hωl
    obtain ⟨r, hr⟩ := SylvesterRank.exists_limit ω fun i => C.twistRank s (leftAction (P.π i))
    have hc := C.limit_locallyCyclicInvariant P ω (hω ω hωl) s r hr
    obtain ⟨U, _, φ, p, hp, hz, hu⟩ := r.exists_realization
    refine ⟨U, inferInstance, φ, p, fun n A => hz n n A, hu, ?_, fun m n A => ?_⟩
    · intro H hn hg
      obtain ⟨χ, hs, hχ⟩ := hc H hn hg
      exact ⟨χ, hs, hχ.congr fun m n A => (hp m n A).symm⟩
    · rw [hp]
      exact hr m n A
  refine ⟨hl, fun D₁ D₂ _ _ φ₁ φ₂ h₁ h₂ =>
    (crossedProductUniqueness G E R C hl D₁ D₂ φ₁ φ₂ h₁ h₂).2, ?_, ?_⟩
  · rintro ⟨s⟩
    obtain ⟨U, _, φ, p, hz, hu, hc, _⟩ := key s (Ultrafilter.of l) (Ultrafilter.of_le l)
    have hi := C.injective_of_locallyCyclicInvariant φ p hz hu hc
    obtain ⟨D, _, ψ, hψ, _⟩ := C.exists_hughesFree_of_locallyCyclicInvariant φ p hi hz hu hc
    exact exists_hughesFree_in_universe hψ
  · intro s D _ φ hφ m n A
    rw [Filter.tendsto_iff_ultrafilter]
    intro ω hωl
    obtain ⟨U, _, φU, p, hz, hu, hc, ht⟩ := key s ω hωl
    have he := rank_eq_of_common_cyclicInvariant p (divisionRank D) C φU φ hz hu
      (divisionRank_faithful D) (divisionRank_isUnit D) (fun H hn hg => by
        obtain ⟨χ, hs, hχ⟩ := hc H hn hg
        exact ⟨χ, hs, hχ, CrossedProduct.IsHughesFreeCP.cyclicInvariant hφ χ hg hs⟩) A
    have h1 := ht m n A
    rw [he, SylvesterRank.rank_eq_rowRank] at h1
    exact h1

theorem crossedProductGreatestRank : Statements.CrossedProductGreatestRank.{u} := by
  intro G E R I _ _ _ C l _ P hP p _ _ hp s D _ φ hφ m n A
  have ht := (crossedProductApproximation G E R I C l P hP).2.2.2 s D φ hφ m n A
  refine ge_of_tendsto ht ?_
  filter_upwards [hp] with i hi
  have hK : IsPGroup p (leftAction (P.π i)).range := by
    have h := hi.map (MulAction.toPermHom (P.Q i) (P.Q i))
    rwa [MonoidHom.map_range] at h
  exact pGroup_twist_domination C p (leftAction (P.π i)) hK s A

end B0205
