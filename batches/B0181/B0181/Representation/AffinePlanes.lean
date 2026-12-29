module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section

noncomputable section

namespace B0181

open Submodule

section Triples

variable {D : Type} [DivisionRing D] {ι V : Type} [AddCommGroup V] [Module D V]

theorem linearIndepOn_pair_iff' (u : ι → V) {a b : ι} (hab : a ≠ b) :
    LinearIndepOn D u {a, b} ↔ u a ∉ span D {u b} ∧ u b ≠ 0 := by
  have ha : a ∉ ({b} : Set ι) := fun h => hab (Set.mem_singleton_iff.1 h)
  rw [linearIndepOn_insert ha, linearIndepOn_singleton_iff, Set.image_singleton, and_comm]

theorem linearIndepOn_triple_iff (u : ι → V) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    LinearIndepOn D u {a, b, c} ↔ u a ∉ span D {u b, u c} ∧ u b ∉ span D {u c} ∧ u c ≠ 0 := by
  have ha : a ∉ ({b, c} : Set ι) := by simp [hab, hac]
  rw [linearIndepOn_insert ha, linearIndepOn_pair_iff' u hbc, Set.image_pair]
  tauto

end Triples

variable {D : Type} [DivisionRing D] {G : Type} [DecidableEq G]

variable (G) in
def lineVector (v : Fin 2 → D) : Fin 2 ⊕ G → D := Sum.elim v 0

def affineVector (g : G) (v : Fin 2 → D) : Fin 2 ⊕ G → D := Sum.elim v (Pi.single g 1)

variable (D G) in
def lineMap : (Fin 2 → D) →ₗ[D] (Fin 2 ⊕ G → D) where
  toFun v := lineVector G v
  map_add' v w := by
    funext i
    cases i <;> simp [lineVector]
  map_smul' t v := by
    funext i
    cases i <;> simp [lineVector]

omit [DecidableEq G] in
theorem lineMap_apply (v : Fin 2 → D) : lineMap D G v = lineVector G v := rfl

omit [DecidableEq G] in
theorem lineMap_injective : Function.Injective (lineMap D G) := fun v w h => by
  funext j
  have := congrFun h (Sum.inl j)
  simpa [lineMap_apply, lineVector] using this

theorem affineVector_sub_affineVector (g : G) (v w : Fin 2 → D) :
    affineVector g v - affineVector g w = lineVector G (v - w) := by
  funext i
  cases i <;> simp [affineVector, lineVector]

omit [DecidableEq G] in
theorem smul_lineVector (t : D) (v : Fin 2 → D) : t • lineVector G v = lineVector G (t • v) :=
  ((lineMap D G).map_smul t v).symm

omit [DecidableEq G] in
theorem lineVector_apply_inr (v : Fin 2 → D) (g : G) : lineVector G v (Sum.inr g) = 0 := rfl

theorem affineVector_apply_inr_self (g : G) (v : Fin 2 → D) :
    affineVector g v (Sum.inr g) = 1 := by
  simp [affineVector]

theorem affineVector_apply_inr_of_ne {g g' : G} (h : g' ≠ g) (v : Fin 2 → D) :
    affineVector g v (Sum.inr g') = 0 := by
  simp [affineVector, h]

theorem affineVector_apply_inl (g : G) (v : Fin 2 → D) (j : Fin 2) :
    affineVector g v (Sum.inl j) = v j := rfl

omit [DecidableEq G] in
theorem lineVector_apply_inl (v : Fin 2 → D) (j : Fin 2) : lineVector G v (Sum.inl j) = v j :=
  rfl

omit [DecidableEq G] in
theorem notMem_span_of_apply_inr {x : Fin 2 ⊕ G → D} {g : G} (hx : x (Sum.inr g) ≠ 0)
    {s : Set (Fin 2 ⊕ G → D)} (hs : ∀ y ∈ s, y (Sum.inr g) = 0) : x ∉ span D s := by
  intro hmem
  have hle : span D s ≤ LinearMap.ker (LinearMap.proj (R := D) (φ := fun _ : Fin 2 ⊕ G => D)
      (Sum.inr g)) :=
    span_le.2 fun y hy => by simp [hs y hy]
  exact hx (by simpa using hle hmem)

omit [DecidableEq G] in
theorem lineVector_mem_span_lineVector_iff {x : Fin 2 → D} {s : Set (Fin 2 → D)} :
    lineVector G x ∈ span D (lineVector G '' s) ↔ x ∈ span D s := by
  rw [show lineVector G '' s = lineMap D G '' s from rfl, ← Submodule.map_span]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← lineMap_injective hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem affineVector_mem_span_pair_iff (g : G) (x v w : Fin 2 → D) :
    affineVector g x ∈ span D {affineVector g v, affineVector g w} ↔ x - v ∈ span D {w - v} := by
  rw [mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrFun h (Sum.inr g)
    have h2 (j : Fin 2) := congrFun h (Sum.inl j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self,
      mul_one, affineVector_apply_inl] at h1 h2
    refine ⟨b, funext fun j => ?_⟩
    have := h2 j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← this, eq_sub_of_add_eq h1]
    noncomm_ring
  · rintro ⟨b, h⟩
    refine ⟨1 - b, b, funext fun i => ?_⟩
    cases i with
    | inl j =>
      have := congrFun h j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inl]
      rw [eq_sub_iff_add_eq] at this
      rw [← this]
      noncomm_ring
    | inr g' =>
      by_cases hg : g' = g
      · subst hg
        simp [affineVector_apply_inr_self]
      · simp [affineVector_apply_inr_of_ne hg]

theorem affineVector_mem_span_affineVector_lineVector_iff (g : G) (x v w : Fin 2 → D) :
    affineVector g x ∈ span D {affineVector g v, lineVector G w} ↔ x - v ∈ span D {w} := by
  rw [mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrFun h (Sum.inr g)
    have h2 (j : Fin 2) := congrFun h (Sum.inl j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self,
      mul_one, lineVector_apply_inr, mul_zero, add_zero, affineVector_apply_inl,
      lineVector_apply_inl] at h1 h2
    refine ⟨b, funext fun j => ?_⟩
    have := h2 j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← this, h1, one_mul]
    abel
  · rintro ⟨b, h⟩
    refine ⟨1, b, funext fun i => ?_⟩
    cases i with
    | inl j =>
      have := congrFun h j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inl,
        lineVector_apply_inl, one_mul]
      rw [this]
      abel
    | inr g' =>
      by_cases hg : g' = g
      · subst hg
        simp [affineVector_apply_inr_self, lineVector_apply_inr]
      · simp [affineVector_apply_inr_of_ne hg, lineVector_apply_inr]

theorem lineVector_mem_span_affineVector_pair_iff (g : G) (x v w : Fin 2 → D) :
    lineVector G x ∈ span D {affineVector g v, affineVector g w} ↔ x ∈ span D {w - v} := by
  rw [mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrFun h (Sum.inr g)
    have h2 (j : Fin 2) := congrFun h (Sum.inl j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self,
      mul_one, lineVector_apply_inr, affineVector_apply_inl, lineVector_apply_inl] at h1 h2
    refine ⟨b, funext fun j => ?_⟩
    have := h2 j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← this, eq_neg_of_add_eq_zero_left h1]
    noncomm_ring
  · rintro ⟨b, h⟩
    refine ⟨-b, b, funext fun i => ?_⟩
    cases i with
    | inl j =>
      have := congrFun h j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inl,
        lineVector_apply_inl]
      rw [← this]
      noncomm_ring
    | inr g' =>
      by_cases hg : g' = g
      · subst hg
        simp [affineVector_apply_inr_self, lineVector_apply_inr]
      · simp [affineVector_apply_inr_of_ne hg, lineVector_apply_inr]

theorem lineVector_mem_span_affineVector_lineVector_iff (g : G) (x v w : Fin 2 → D) :
    lineVector G x ∈ span D {affineVector g v, lineVector G w} ↔ x ∈ span D {w} := by
  rw [mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrFun h (Sum.inr g)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self,
      mul_one, lineVector_apply_inr, mul_zero, add_zero] at h1
    rw [h1, zero_smul, zero_add, smul_lineVector] at h
    exact ⟨b, lineMap_injective h⟩
  · rintro ⟨b, rfl⟩
    exact ⟨0, b, by rw [zero_smul, zero_add, smul_lineVector]⟩

theorem lineVector_mem_span_affineVector_pair_iff_of_ne {g g' : G} (hg : g ≠ g')
    (x v w : Fin 2 → D) :
    lineVector G x ∈ span D {affineVector g v, affineVector g' w} ↔ x = 0 := by
  rw [mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    have h1 := congrFun h (Sum.inr g)
    have h2 := congrFun h (Sum.inr g')
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self,
      affineVector_apply_inr_of_ne hg, affineVector_apply_inr_of_ne hg.symm, mul_one, mul_zero,
      add_zero, zero_add, lineVector_apply_inr] at h1 h2
    rw [h1, h2, zero_smul, zero_smul, add_zero] at h
    exact lineMap_injective (h.symm.trans (map_zero (lineMap D G)).symm)
  · rintro rfl
    exact ⟨0, 0, by
      rw [zero_smul, zero_smul, add_zero]
      exact (map_zero (lineMap D G)).symm⟩

theorem affineVector_mem_span_singleton_iff (g : G) (x v : Fin 2 → D) :
    affineVector g x ∈ span D {affineVector g v} ↔ x = v := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨a, h⟩
    have h1 := congrFun h (Sum.inr g)
    simp only [Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self, mul_one] at h1
    rw [h1, one_smul] at h
    funext j
    exact (congrFun h (Sum.inl j)).symm
  · rintro rfl
    exact ⟨1, one_smul D _⟩

theorem lineVector_mem_span_affineVector_iff (g : G) (x v : Fin 2 → D) :
    lineVector G x ∈ span D {affineVector g v} ↔ x = 0 := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨a, h⟩
    have h1 := congrFun h (Sum.inr g)
    simp only [Pi.smul_apply, smul_eq_mul, affineVector_apply_inr_self, mul_one,
      lineVector_apply_inr] at h1
    rw [h1, zero_smul] at h
    exact lineMap_injective (h.symm.trans (map_zero (lineMap D G)).symm)
  · rintro rfl
    exact ⟨0, by rw [zero_smul]; exact (map_zero (lineMap D G)).symm⟩

theorem affineVector_ne_zero (g : G) (v : Fin 2 → D) : affineVector g v ≠ 0 := fun h => by
  have := congrFun h (Sum.inr g)
  simp [affineVector_apply_inr_self] at this

omit [DecidableEq G] in
theorem lineVector_ne_zero {v : Fin 2 → D} (hv : v ≠ 0) : lineVector G v ≠ 0 := fun h =>
  hv (lineMap_injective (h.trans (map_zero (lineMap D G)).symm))

end B0181
