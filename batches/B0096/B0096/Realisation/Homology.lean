module

public import B0096.Realisation.Complex

@[expose] public section

namespace B0096

noncomputable section

open Module

namespace System

open Vertex

variable {S Q : Type} [Finite S] [Group Q] (A : System S) (k : Type) [Field k]
  (φ : FreeGroup S →* Q)

abbrev coverSet : ∀ n : ℕ, Set (Fin (n + 1) → Q × A.Vertex) :=
  heightSet (A.labels.map φ).cover (height ∘ Prod.snd)

theorem isFaceClosed_coverSet : IsFaceClosed (A.coverSet φ) := isFaceClosed_heightSet _ _

@[simp] def placeOn (x : Q × A.Equation) : PairOfPants.Point → Q × A.Vertex
  | .inl y => (x.1, .inner x.2 y)
  | .inr (i, j) => ((A.terms φ x i).1, .outer (A.terms φ x i).2 j)

theorem lift_tetrahedron (g : Q) (ρ : A.Equation) (σ : PairOfPants.Cell) (l : Fin 4) :
    ((A.labels.map φ).lift g (A.tetrahedron (ρ, σ))).1 l =
      A.placeOn φ (g, ρ) (PairOfPants.vertices σ l) := by
  rw [Cocycle.lift_apply, Cocycle.map_label,
    label_eq ((A.tetrahedron (ρ, σ)).2.1.monotone l.zero_le)]
  rcases h : PairOfPants.vertices σ l with _ | ⟨i, j⟩
  · simp [tetrahedron, h, step, not_isHigh_inner]
  obtain ⟨_, first | first⟩ := PairOfPants.eq_of_touches_cuff σ l i j h 0
  · simpa [first] using PairOfPants.isLeft_vertices σ
  · simp [tetrahedron, h, first, step, IsHigh, height, Vertex.letter, terms]

abbrev pantsFaces (x : (Q × A.Equation) × PairOfPants.Cell) (i : Fin 4) : Fin 3 → Q × A.Vertex :=
  A.placeOn φ x.1 ∘ PairOfPants.vertices x.2 ∘ i.succAbove

variable [Fintype Q] {A k φ}

omit [Finite S] in
theorem mul_sign_mem_cyclesOf {y : Q × A.Equation → k} :
    (fun x => y x.1 * PairOfPants.sign x.2) ∈ cyclesOf k (A.pantsFaces φ) ↔
      y ∈ cyclesOf k (A.terms φ) := by
  have onto : Function.Surjective fun (c : (Fin 3 → Q × A.Vertex) → k) (z : Q × A.Name) =>
      alternatingFaceSum c fun j => (z.1, outer z.2 j) :=
    fun Φ => ⟨fun τ => match τ 0 with
      | (g, outer v j) => if j = 1 then Φ (g, v) else 0
      | _ => 0, by simp [alternatingFaceSum_eq]⟩
  rw [mem_cyclesOf, mem_cyclesOf, onto.forall]
  refine forall_congr' fun c => Eq.congr_left
    ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => ?_))
  simp only [coboundary_apply, mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (PairOfPants.sum_alternatingFaceSum fun τ => c (A.placeOn φ x ∘ τ))

omit [Finite S] in
theorem isRelativeCycle {f : (Q × A.Equation) × PairOfPants.Cell → k}
    (h : f ∈ cyclesOf k (A.pantsFaces φ)) (x : Q × A.Equation) :
    PairOfPants.IsRelativeCycle fun σ => f (x, σ) := by
  classical
  intro c hc
  let forget : Q × A.Vertex → PairOfPants.Inner ⊕ Fin 4
    | (_, .inner _ y) => .inl y
    | (_, outer _ j) => .inr j
    | _ => .inr 0
  let extension (τ : Fin 3 → Q × A.Vertex) :=
    if ∃ y, τ 0 = (x.1, .inner x.2 y) then c (forget ∘ τ) else 0
  have restrict (x' τ) : extension (A.placeOn φ x' ∘ τ) =
      if x' = x then c (PairOfPants.forgetCuff ∘ τ) else 0 := by
    have : forget ∘ A.placeOn φ x' = PairOfPants.forgetCuff :=
      funext fun | .inl _ | .inr _ => rfl
    cases h : τ 0 <;>
      simp [extension, ← Function.comp_assoc, this, h, Prod.ext_iff, hc, PairOfPants.forgetCuff]
  have zero := mem_cyclesOf.1 h extension
  rw [Fintype.sum_prod_type] at zero
  simpa [restrict, coboundary_apply, alternatingFaceSum, Function.comp_assoc,
    -Fintype.sum_sum_type] using zero

variable (A k φ)

theorem finrank_cycles_three :
    finrank k (cyclesOf k (simplexFaces (A.isFaceClosed_coverSet φ) 2)) =
      finrank k (cyclesOf k (A.terms φ)) := by
  let tetrahedra : (Q × A.Equation) × PairOfPants.Cell ≃ A.coverSet φ 3 :=
    (Equiv.prodAssoc ..).trans <|
      .trans (.prodCongr (.refl Q) (.ofBijective _ A.bijective_tetrahedron)) (Cocycle.liftEquiv _)
  rw [finrank_cyclesOf_congr k (simplexFaces (A.isFaceClosed_coverSet φ) 2)
    (t' := A.pantsFaces φ) tetrahedra Subtype.val_injective
    fun _ _ => funext fun _ => (A.lift_tetrahedron φ ..).symm]
  exact LinearEquiv.finrank_eq
    { toFun f := ⟨fun x => f.1 (x, .inl 0), mul_sign_mem_cyclesOf.1 <| by
        simp only [← (isRelativeCycle f.2 _).eq_mul_sign]; exact f.2⟩
      invFun y := ⟨_, mul_sign_mem_cyclesOf.2 y.2⟩
      left_inv f := Subtype.ext (funext fun x => ((isRelativeCycle f.2 x.1).eq_mul_sign x.2).symm)
      right_inv y := by simp [PairOfPants.sign]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

section

variable {A k} {u v w : A.Vertex}

omit [Fintype Q]

def edge (g : Q) (u v : A.Vertex) (h : u.height < v.height) : A.coverSet φ 1 :=
  Cocycle.lift _ g ⟨![u, v], by simpa [Fin.strictMono_iff_lt_succ],
    spans_iff.2 ((isFace_pair h).mono (by simp [Set.insert_subset_iff]))⟩

theorem add_edge {c : A.coverSet φ 1 → k}
    (hc : c ∈ cocycles k (simplexFaces (A.isFaceClosed_coverSet φ) 1)) (g : Q)
    (h : u.height < v.height) (h' : v.height < w.height) (face : A.IsFace {u, v, w}) :
    c (edge φ (g * φ (A.labels.label u v)) v w h') + c (edge φ g u v h) =
      c (edge φ g u w (h.trans h')) := by
  convert mem_cocycles_three.1 hc (Cocycle.lift _ g ⟨![u, v, w],
    by simp [Fin.strictMono_iff_lt_succ, h, h'],
    spans_iff.2 (face.mono (by simp [Set.insert_subset_iff]))⟩) <;>
    refine Subtype.ext (funext fun i => ?_) <;>
    fin_cases i <;>
    simp [edge, simplexFace, Fin.succAbove, mul_assoc, ← A.labels.mul_label (spans_iff.2 face)]

theorem coboundary_add_mem_cocycles (f : Q × A.Vertex → k) (c : Q → S → k) :
    (fun σ : A.coverSet φ 1 => f (σ.1 1) - f (σ.1 0) +
      (step (σ.1 0).2 (σ.1 1).2).elim 0 (c (σ.1 0).1)) ∈
      cocycles k (simplexFaces (A.isFaceClosed_coverSet φ) 1) := by
  refine mem_cocycles_three.2 fun τ => ?_
  obtain ⟨g, σ, rfl⟩ := Cocycle.exists_lift _ τ
  have first : (σ.1 0).height < (σ.1 1).height := σ.2.1 (by decide)
  have second : (σ.1 1).height < (σ.1 2).height := σ.2.1 (by decide)
  have same := (spans_iff.1 σ.2.2).letter_eq _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ _ ⟨2, rfl⟩
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ : step (σ.1 0) (σ.1 1) = none ∧
      step (σ.1 1) (σ.1 2) = step (σ.1 0) (σ.1 2) ∨
      step (σ.1 1) (σ.1 2) = none ∧ step (σ.1 0) (σ.1 1) = step (σ.1 0) (σ.1 2) := by
    grind [step, letter_eq_none]
  all_goals simp [simplexFace, Fin.succAbove, label_eq first.le, h, h']; ring

end

theorem finrank_cocycles_one :
    finrank k (cocycles k (simplexFaces (A.isFaceClosed_coverSet φ) 1)) =
      Nat.card Q * Nat.card ({v : A.Vertex // v ≠ base} ⊕ S) := by
  classical
  let basic : Q × ({v : A.Vertex // v ≠ base} ⊕ S) → A.coverSet φ 1
    | (g, .inl v) => edge φ g base v (height_pos v.2)
    | (g, .inr s) => edge φ g (loopVertex s) apex (by simp [height])
  let restrict := LinearMap.funLeft k k basic ∘ₗ
    (cocycles k (simplexFaces (A.isFaceClosed_coverSet φ) 1)).subtype
  suffices h : Function.Bijective restrict by
    have := Fintype.ofFinite ({v : A.Vertex // v ≠ base} ⊕ S)
    rw [(LinearEquiv.ofBijective _ h).finrank_eq, finrank_pi, ← Nat.card_eq_fintype_card,
      Nat.card_prod]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c zero => ?_, fun b => ?_⟩
  · have edges : ∀ u v h g, c.1 (edge φ g u v h) = 0 := by
      refine edge_induction (fun v h g => congrFun zero (g, .inl ⟨v, ne_of_apply_ne _ h.ne'⟩))
        (fun s _ g => congrFun zero (g, .inr s)) fun {u v w} h h' face first => ?_
      simp only [← add_edge φ c.2 _ h h' face, first, add_zero]
      exact (mul_right_surjective _).forall
    ext τ
    obtain ⟨g, σ, rfl⟩ := Cocycle.exists_lift _ τ
    refine .trans (congrArg (fun σ => c.1 (Cocycle.lift _ g σ)) ?_)
      (edges (σ.1 0) (σ.1 1) (σ.2.1 (by decide)) g)
    exact Subtype.ext (FinVec.etaExpand_eq σ.1).symm
  · let f (x : Q × A.Vertex) := if h : x.2 = base then 0 else b (x.1, .inl ⟨x.2, h⟩)
    refine ⟨⟨_, coboundary_add_mem_cocycles φ f fun g s =>
      b (g, .inr s) - (f (g * φ (.of s), apex) - f (g, loopVertex s))⟩, ?_⟩
    ext ⟨g, v | s⟩
    · simp [restrict, basic, edge, label_base, f, v.2, step, Vertex.letter]
    · simp [restrict, basic, edge, label_loopVertex, step, Vertex.letter, IsHigh, height]

theorem betti_three :
    betti (C := fun n => A.coverSet φ n →₀ k) (orderedBoundary (A.isFaceClosed_coverSet φ)) 3 =
      finrank k (cyclesOf k (A.terms φ)) := by
  have h : (betti (C := fun n => A.coverSet φ n →₀ k)
      (orderedBoundary (A.isFaceClosed_coverSet φ)) 3 : ℤ) =
      finrank k (cyclesOf k (simplexFaces (A.isFaceClosed_coverSet φ) 2)) +
        finrank k (cyclesOf k (simplexFaces (A.isFaceClosed_coverSet φ) 3)) -
          Nat.card (A.coverSet φ 4) :=
    betti_eq_cyclesOf k (A.isFaceClosed_coverSet φ) 2
  have : IsEmpty (A.coverSet φ 4) := (Cocycle.liftEquiv _).symm.isEmpty
  rw [finrank_cycles_three, finrank_zero_of_subsingleton
    (M := cyclesOf k (simplexFaces (A.isFaceClosed_coverSet φ) 3)),
    Nat.card_of_isEmpty (α := A.coverSet φ 4)] at h
  omega

theorem exists_betti_two : ∃ χ : ℤ, ∀ (Q : Type) [Group Q] [Fintype Q] (φ : FreeGroup S →* Q),
    (betti (C := fun n => A.coverSet φ n →₀ k) (orderedBoundary (A.isFaceClosed_coverSet φ)) 2 :
      ℤ) = finrank k (cyclesOf k (A.terms φ)) + χ * Nat.card Q := by
  let count (n : ℕ) : ℤ := Nat.card (heightSet A.complex height n)
  refine ⟨Nat.card ({v : A.Vertex // v ≠ base} ⊕ S) - count 1 + count 2 - count 3,
    fun Q _ _ φ => ?_⟩
  rw [betti_eq_cyclesOf k (A.isFaceClosed_coverSet φ) 1, finrank_cycles_three,
    finrank_cyclesOf, finrank_cocycles_one, Cocycle.card_cover, Cocycle.card_cover,
    Cocycle.card_cover]
  simp only [Nat.cast_mul, count]
  ring

end System

end

end B0096

