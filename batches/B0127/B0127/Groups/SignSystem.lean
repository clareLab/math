module

public import B0127.Groups.DoublingModel
public import B0127.Groups.Balanced

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements DoubleLetter

universe u

theorem halfProj_false_sub_true {R : Type*} [Ring R] [Algebra ℂ R] (Y : R) :
    halfProj Y false - halfProj Y true = Y := by
  simp only [halfProj, sgn, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]
  rw [← smul_sub]
  have h : (1 + Y) - (1 + -Y) = (2 : ℂ) • Y := by
    rw [two_smul]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem one_eq_zero_of_one_eq_neg_one {R : Type*} [Ring R] [Algebra ℂ R] (h : (1 : R) = -1) :
    (1 : R) = 0 := by
  have h2 : (1 : R) + 1 = 0 := by
    calc (1 : R) + 1 = 1 + -1 := by rw [← h]
      _ = 0 := add_neg_cancel 1
  calc (1 : R) = (2⁻¹ : ℂ) • ((2 : ℂ) • (1 : R)) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = 0 := by rw [two_smul, h2, smul_zero]

theorem wordVal_singleton {α M : Type*} [Group M] (f : α → M) (x : α) :
    wordVal f [(x, true)] = f x := by
  simp [wordVal]

namespace RelSystem

variable {V : Type} (𝓡 : RelSystem V)

def liftTriple (t : DoubleLetter V × DoubleLetter V × DoubleLetter V × Bool) :
    Option (DoubleLetter V) × Option (DoubleLetter V) × Option (DoubleLetter V) × Bool :=
  (some t.1, some t.2.1, some t.2.2.1, t.2.2.2)

def signSystem (L : List V) (a : V) : RelSystem (Option (DoubleLetter V)) where
  par := (𝓡.double L).par.map liftTriple
  conj := (𝓡.double L).conj.map liftTriple ++ [(none, some (X a), some (X a), true)]

theorem holds_of_commutingTriple [Fintype V] {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] {Y : 𝓡.Letter → R} (hsa : ∀ w, IsSelfAdjoint (Y w))
    (hsq : ∀ w, Y w * Y w = 1)
    (ht : ∀ t ∈ 𝓡.triples, CommutingTriple (Y t.1) (Y t.2.1) (Y t.2.2.1) (sgnOf t.2.2.2)) :
    𝓡.Holds fun v => Y (.inl v) := by
  have h := 𝓡.holds_of_isSolution (isSolution_of_commutingTriple Y hsa hsq ht)
  simpa only [parityReflection, halfProj_false_sub_true] using h

theorem not_holds_signSystem {L : List V} (hL : ∀ x, x ∈ L) (hu : 𝓡.Unsigned) {a : V}
    (ha : (PresentedGroup.of a : 𝓡.Γ L) = 1) {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [Nontrivial R] {W : Option (DoubleLetter V) → R} (h : (𝓡.signSystem L a).Holds W) :
    False := by
  have hd : (𝓡.double L).Holds fun d => W (some d) :=
    ⟨fun d => h.sa _, fun d => h.sq _, fun t ht => h.par _ (List.mem_map_of_mem ht),
      fun t ht => h.conj _ (List.mem_append_left _ (List.mem_map_of_mem ht))⟩
  have h1 : W (some (X a)) = 1 := (𝓡.holds_of_holds_double hL hd).eq_one_of_of_eq_one 𝓡 hu ha
  have ht := h.conj (none, some (X a), some (X a), true)
    (List.mem_append_right _ (List.mem_singleton_self _))
  change W none * W (some (X a)) * W none = sgnOf true * W (some (X a)) at ht
  rw [h1, mul_one, h.sq none, mul_one] at ht
  simp only [sgnOf, ↓reduceIte] at ht
  exact one_ne_zero (one_eq_zero_of_one_eq_neg_one ht)

theorem solvable_qa_signSystem [Fintype V] {L : List V} (hL : ∀ x, x ∈ L) (hu : 𝓡.Unsigned)
    {a : V} {G : Type*} [Group G] (hG : FolnerCondition G) (φ : V → G)
    (hφ : ∀ r ∈ 𝓡.relWords L, wordVal φ r = 1) (ha1 : φ a ≠ 1) :
    SolvableIn Statements.qaModel.{u} (𝓡.signSystem L a).toConstraintSystem := by
  classical
  have hD := (𝓡.groupHolds_of_wordVal hL hφ).double L
  have hL' : ∀ x, x ∈ (Finset.univ : Finset (DoubleLetter V)).toList :=
    fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hR : ∀ r ∈ (𝓡.double L).relWords (Finset.univ : Finset (DoubleLetter V)).toList ++
      (𝓡.double L).conj.map (fun t => commutatorWord t.2.1 t.2.2.1),
      wordVal (doubleModel φ) r = 1 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hD.wordVal_eq_one _ hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      rw [wordVal_commutatorWord, (𝓡.commute_double (φ := φ) L t ht).eq, mul_inv_cancel_right,
        mul_inv_cancel]
  obtain ⟨𝒜, _, h𝒜, v, T, hv, hT1, hT2, hT3⟩ :=
    FolnerCondition.exists_unitary_sign (FolnerCondition.wreath G hG) (doubleModel φ) _ hR
      [(X a, true)] (by rw [wordVal_singleton]; exact hD.sq _) (by
        rw [wordVal_singleton]
        intro h1
        exact ha1 (congrArg (fun x : Wreath G => x.left.1) h1))
  rw [wordVal_singleton] at hT3
  have hHd : (𝓡.double L).Holds fun d => (v d : 𝒜) :=
    (𝓡.double L).holds_of_wordVal v hL' (hu.double 𝓡 L) fun r hr =>
      hv r (List.mem_append_left _ hr)
  have hcomm : ∀ t ∈ (𝓡.double L).conj, Commute (v t.2.1 : 𝒜) (v t.2.2.1) := fun t ht =>
    congrArg Subtype.val (commute_of_wordVal v
      (hv _ (List.mem_append_right _ (List.mem_map_of_mem ht))))
  let W : Option (DoubleLetter V) → 𝒜 := fun o => Option.elim o T fun d => (v d : 𝒜)
  have hW : (𝓡.signSystem L a).Holds W := by
    refine ⟨fun o => ?_, fun o => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · cases o
      · exact hT1
      · exact hHd.sa _
    · cases o
      · exact hT2
      · exact hHd.sq _
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact hHd.par s hs
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact hHd.conj s hs
      · rw [List.mem_singleton] at ht
        subst ht
        show T * (v (X a) : 𝒜) * T = sgnOf true * (v (X a) : 𝒜)
        rw [hT3]
        simp [sgnOf]
  have hWc : ∀ t ∈ (𝓡.signSystem L a).conj, Commute (W t.2.1) (W t.2.2.1) := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact hcomm s hs
    · rw [List.mem_singleton] at ht
      subst ht
      exact Commute.refl _
  exact (𝓡.signSystem L a).solvable_qa_of_holds h𝒜 hW hWc

end RelSystem

end B0127.Groups
