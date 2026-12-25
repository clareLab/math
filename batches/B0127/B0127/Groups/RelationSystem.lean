module

public import B0127.Groups.ParitySystem

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements Matrix

universe u

structure RelSystem (V : Type) where
  par : List (V × V × V × Bool)
  conj : List (V × V × V × Bool)

namespace RelSystem

variable {V : Type} (𝓡 : RelSystem V)

abbrev Letter := V ⊕ (Fin 𝓡.conj.length × Fin 7)

def encoding (κ : Fin 𝓡.conj.length) : List (𝓡.Letter × 𝓡.Letter × 𝓡.Letter × Bool) :=
  [(.inr (κ, 0), .inr (κ, 1), .inl (𝓡.conj.get κ).1, false),
    (.inr (κ, 1), .inr (κ, 2), .inl (𝓡.conj.get κ).2.1, false),
    (.inr (κ, 2), .inr (κ, 4), .inr (κ, 3), false),
    (.inr (κ, 4), .inr (κ, 5), .inl (𝓡.conj.get κ).1, false),
    (.inr (κ, 0), .inr (κ, 3), .inr (κ, 6), false),
    (.inr (κ, 6), .inr (κ, 5), .inl (𝓡.conj.get κ).2.2.1, (𝓡.conj.get κ).2.2.2)]

def triples : List (𝓡.Letter × 𝓡.Letter × 𝓡.Letter × Bool) :=
  𝓡.par.map (fun t => (.inl t.1, .inl t.2.1, .inl t.2.2.1, t.2.2.2)) ++
    (List.finRange 𝓡.conj.length).flatMap 𝓡.encoding

def toConstraintSystem [Fintype V] : ConstraintSystem := paritySystem 𝓡.Letter 𝓡.triples

structure Holds {R : Type*} [Ring R] [StarRing R] (X : V → R) : Prop where
  sa : ∀ v, IsSelfAdjoint (X v)
  sq : ∀ v, X v * X v = 1
  par : ∀ t ∈ 𝓡.par, CommutingTriple (X t.1) (X t.2.1) (X t.2.2.1) (sgnOf t.2.2.2)
  conj : ∀ t ∈ 𝓡.conj, X t.1 * X t.2.1 * X t.1 = sgnOf t.2.2.2 * X t.2.2.1

theorem mem_triples_of_mem_encoding {κ : Fin 𝓡.conj.length} {s} (hs : s ∈ 𝓡.encoding κ) :
    s ∈ 𝓡.triples :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨κ, List.mem_finRange κ, hs⟩)

theorem holds_of_isSolution [Fintype V] {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜]
    {q : (w : 𝓡.toConstraintSystem.V) → 𝓡.toConstraintSystem.D w → 𝒜}
    (hq : IsSolution 𝓡.toConstraintSystem q) :
    𝓡.Holds fun v => parityReflection q (.inl v) := by
  have hT : ∀ t ∈ 𝓡.triples, CommutingTriple (parityReflection q t.1) (parityReflection q t.2.1)
      (parityReflection q t.2.2.1) (sgnOf t.2.2.2) := fun t ht =>
    commutingTriple_of_isSolution hq ht
  refine ⟨fun v => parityReflection_sa hq _, fun v => parityReflection_sq hq _,
    fun t ht => hT _ (List.mem_append_left _ (List.mem_map_of_mem ht)), fun t ht => ?_⟩
  obtain ⟨κ, rfl⟩ := List.mem_iff_get.mp ht
  have r : ∀ s ∈ 𝓡.encoding κ, CommutingTriple (parityReflection q s.1) (parityReflection q s.2.1)
      (parityReflection q s.2.2.1) (sgnOf s.2.2.2) := fun s hs =>
    hT s (𝓡.mem_triples_of_mem_encoding hs)
  have r0 := r (.inr (κ, 0), .inr (κ, 1), .inl (𝓡.conj.get κ).1, false) (by simp [encoding])
  have r1 := r (.inr (κ, 1), .inr (κ, 2), .inl (𝓡.conj.get κ).2.1, false) (by simp [encoding])
  have r2 := r (.inr (κ, 2), .inr (κ, 4), .inr (κ, 3), false) (by simp [encoding])
  have r3 := r (.inr (κ, 4), .inr (κ, 5), .inl (𝓡.conj.get κ).1, false) (by simp [encoding])
  have r4 := r (.inr (κ, 0), .inr (κ, 3), .inr (κ, 6), false) (by simp [encoding])
  have r5 := r (.inr (κ, 6), .inr (κ, 5), .inl (𝓡.conj.get κ).2.2.1, (𝓡.conj.get κ).2.2.2)
    (by simp [encoding])
  exact conj_of_encoding (y := fun l => parityReflection q (.inr (κ, l)))
    (fun _ => parityReflection_sq hq _) (parityReflection_sq hq _) (parityReflection_sq hq _)
    (parityReflection_sq hq _) r0.prod r1.prod r2.prod r3.prod r4.prod r5.prod

section Realization

variable {R : Type*} [Ring R] [StarRing R] {X : V → R}

omit [StarRing R] in
theorem sgnOf_mul (b : Bool) (x : R) : sgnOf b * x = if b then -x else x := by
  cases b <;> simp [sgnOf]

theorem Holds.conjData (h : 𝓡.Holds X) {t : V × V × V × Bool} (ht : t ∈ 𝓡.conj)
    (hc : Commute (X t.2.1) (X t.2.2.1)) :
    ConjData (X t.1) (X t.2.1) (sgnOf t.2.2.2 * X t.2.2.1) := by
  have hk : IsSelfAdjoint (sgnOf t.2.2.2 * X t.2.2.1) ∧
      sgnOf t.2.2.2 * X t.2.2.1 * (sgnOf t.2.2.2 * X t.2.2.1) = 1 ∧
      Commute (X t.2.1) (sgnOf t.2.2.2 * X t.2.2.1) := by
    rw [sgnOf_mul]
    split_ifs
    · exact ⟨(h.sa _).neg, by rw [neg_mul_neg, h.sq], hc.neg_right⟩
    · exact ⟨h.sa _, h.sq _, hc⟩
  exact ⟨h.sa _, h.sa _, hk.1, h.sq _, h.sq _, hk.2.1, h.conj t ht, hk.2.2.eq⟩

def realization (X : V → R) : 𝓡.Letter → Matrix (Fin 2) (Fin 2) R
  | .inl v => !![X v, 0; 0, X v]
  | .inr (κ, l) => conjY (X (𝓡.conj.get κ).1) (X (𝓡.conj.get κ).2.1)
      (sgnOf (𝓡.conj.get κ).2.2.2 * X (𝓡.conj.get κ).2.2.1) l

theorem Holds.realization_sa_sq (h : 𝓡.Holds X)
    (hc : ∀ t ∈ 𝓡.conj, Commute (X t.2.1) (X t.2.2.1)) (w : 𝓡.Letter) :
    IsSelfAdjoint (𝓡.realization X w) ∧ 𝓡.realization X w * 𝓡.realization X w = 1 := by
  rcases w with v | ⟨κ, l⟩
  · exact ⟨diag_two_sa (h.sa v), diag_two_sq (h.sq v)⟩
  · have hd := h.conjData 𝓡 (List.get_mem _ κ) (hc _ (List.get_mem _ κ))
    exact ⟨hd.conjY_sa l, hd.conjY_sq l⟩

theorem Holds.commutingTriple (h : 𝓡.Holds X) (hc : ∀ t ∈ 𝓡.conj, Commute (X t.2.1) (X t.2.2.1))
    {s : 𝓡.Letter × 𝓡.Letter × 𝓡.Letter × Bool} (hs : s ∈ 𝓡.triples) :
    CommutingTriple (𝓡.realization X s.1) (𝓡.realization X s.2.1) (𝓡.realization X s.2.2.1)
      (sgnOf s.2.2.2) := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have hl := h.par t ht
    refine ⟨diag_two_commute hl.ab, diag_two_commute hl.ac, diag_two_commute hl.bc, ?_⟩
    show !![X t.1, 0; 0, X t.1] * !![X t.2.1, 0; 0, X t.2.1] * !![X t.2.2.1, 0; 0, X t.2.2.1] =
      sgnOf t.2.2.2
    rw [diag_two_mul, diag_two_mul, hl.prod]
    cases t.2.2.2
    · simp [sgnOf, one_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sgnOf]
  · obtain ⟨κ, -, hs⟩ := List.mem_flatMap.mp hs
    have hd := h.conjData 𝓡 (List.get_mem _ κ) (hc _ (List.get_mem _ κ))
    simp only [encoding, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd.t₀
    · exact hd.t₁
    · exact hd.t₂
    · exact hd.t₃
    · exact hd.t₄
    · show CommutingTriple !![X (𝓡.conj.get κ).2.1, 0; 0, sgnOf (𝓡.conj.get κ).2.2.2 *
          X (𝓡.conj.get κ).2.2.1]
        !![X (𝓡.conj.get κ).2.1 * (sgnOf (𝓡.conj.get κ).2.2.2 * X (𝓡.conj.get κ).2.2.1), 0;
          0, 1] !![X (𝓡.conj.get κ).2.2.1, 0; 0, X (𝓡.conj.get κ).2.2.1]
        (sgnOf (𝓡.conj.get κ).2.2.2)
      have h5 := hd.t₅
      have h6 := hd.sq₆
      have h7 := hd.sq₇
      revert h5 h6 h7
      rw [sgnOf_mul]
      cases (𝓡.conj.get κ).2.2.2
      · intro h5 h6 h7
        exact commutingTriple_of h5.1 h7 h6 h5.2
      · intro h5 h6 h7
        exact commutingTriple_of_neg h5.1 h7 h6 (h5.2.trans (diag_two_neg _))

theorem Holds.isSolution [Fintype V] [Algebra ℂ R] [StarModule ℂ R] (h : 𝓡.Holds X)
    (hc : ∀ t ∈ 𝓡.conj, Commute (X t.2.1) (X t.2.2.1)) :
    IsSolution 𝓡.toConstraintSystem fun w b => halfProj (𝓡.realization X w) b :=
  isSolution_of_commutingTriple _ (fun w => (h.realization_sa_sq 𝓡 hc w).1)
    (fun w => (h.realization_sa_sq 𝓡 hc w).2) fun _ hs => h.commutingTriple 𝓡 hc hs

end Realization

theorem solvable_qa_of_holds [Fintype V] {R : Type u} [CStarAlgebra R]
    (hR : Statements.qaModel R) {X : V → R} (h : 𝓡.Holds X)
    (hc : ∀ t ∈ 𝓡.conj, Commute (X t.2.1) (X t.2.2.1)) :
    SolvableIn Statements.qaModel.{u} 𝓡.toConstraintSystem := by
  obtain ⟨𝒞, _, ι, μ, h𝒞, hcomm⟩ := qaModel.exists_commCopies_m₂ hR
  exact ⟨𝒞, inferInstance, h𝒞, _, isSolution_map (φ := matrixUnitsHom ι μ hcomm)
    (matrixUnitsSum_star ι μ hcomm) (h.isSolution 𝓡 hc)⟩

end RelSystem

end B0127.Groups
