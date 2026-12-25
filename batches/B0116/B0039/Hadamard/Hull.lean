module

public import B0039.Hadamard.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

section Hull

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]

def hullStep (S : Set X) : Set X := S ∪ {z | ∃ x ∈ S, ∃ y ∈ S, z = mid x y}

def hullSeq (S : Set X) : ℕ → Set X
  | 0 => S
  | j + 1 => hullStep (hullSeq S j)

def hullCore (S : Set X) : Set X := ⋃ j, hullSeq S j

def hull (S : Set X) : Set X := closure (hullCore S)

theorem hullSeq_mono (S : Set X) : Monotone (hullSeq S) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem subset_hull (S : Set X) : S ⊆ hull S :=
  fun _ hx => subset_closure (mem_iUnion.2 ⟨0, hx⟩)

theorem hullCore_mid (S : Set X) {x y : X} (hx : x ∈ hullCore S) (hy : y ∈ hullCore S) :
    mid x y ∈ hullCore S := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨max j k + 1, Or.inr ⟨x, hullSeq_mono S (le_max_left j k) hj, y,
    hullSeq_mono S (le_max_right j k) hk, rfl⟩⟩

theorem midConvex_hull (S : Set X) : MidConvex (hull S) := fun _ hx _ hy =>
  map_mem_closure₂ (f := fun a b : X => mid a b) continuous_mid hx hy
    fun _ ha _ hb => hullCore_mid S ha hb

theorem isClosed_hull (S : Set X) : IsClosed (hull S) := isClosed_closure

theorem countable_hullSeq {S : Set X} (hS : S.Countable) (j : ℕ) : (hullSeq S j).Countable := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    refine ih.union ?_
    have e : {z | ∃ x ∈ hullSeq S j, ∃ y ∈ hullSeq S j, z = mid x y} =
        (fun p : X × X => mid p.1 p.2) '' (hullSeq S j ×ˢ hullSeq S j) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [e]
    exact (ih.prod ih).image _

theorem isSeparable_hull {S : Set X} (hS : S.Countable) : TopologicalSpace.IsSeparable (hull S) :=
  (countable_iUnion (countable_hullSeq hS)).isSeparable.closure

theorem mapsTo_hull {S : Set X} {f : X → X} (hf : Isometry f) (h : MapsTo f S S) :
    MapsTo f (hull S) (hull S) := by
  have hseq : ∀ j, MapsTo f (hullSeq S j) (hullSeq S j) := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      rintro z (hz | ⟨x, hx, y, hy, rfl⟩)
      · exact Or.inl (ih hz)
      · exact Or.inr ⟨f x, ih hx, f y, ih hy, map_mid_of_isometry hf x y⟩
  have hcore : MapsTo f (hullCore S) (hullCore S) := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨j, hseq j hj⟩
  exact hcore.closure hf.continuous

theorem fixes_hull {S : Set X} {f : X → X} (hf : Isometry f) (h : ∀ x ∈ S, f x = x) :
    ∀ x ∈ hull S, f x = x := by
  have hseq : ∀ j, ∀ x ∈ hullSeq S j, f x = x := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      rintro z (hz | ⟨x, hx, y, hy, rfl⟩)
      · exact ih z hz
      · rw [map_mid_of_isometry hf, ih x hx, ih y hy]
  have hcore : hullCore S ⊆ {x | f x = x} := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact hseq j z hj
  have hcl : IsClosed {x | f x = x} := isClosed_eq hf.continuous continuous_id
  exact fun x hx => closure_minimal hcore hcl hx

end Hull

section Restrict

variable {X : Type*} [MetricSpace X]

def restrictIso (e : X ≃ᵢ X) (Z : Set X) (h₁ : MapsTo e Z Z) (h₂ : MapsTo e.symm Z Z) :
    Z ≃ᵢ Z where
  toFun x := ⟨e x, h₁ x.2⟩
  invFun x := ⟨e.symm x, h₂ x.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  isometry_toFun := Isometry.of_dist_eq fun x y => e.dist_eq x y

variable {G : Type*} [Group G]

theorem mapsTo_symm_of_hom (ρ : G →* (X ≃ᵢ X)) (Z : Set X) (h : ∀ g, MapsTo (ρ g) Z Z) (g : G) :
    MapsTo (ρ g).symm Z Z := by
  have e : ⇑(ρ g).symm = ⇑(ρ g⁻¹) := by rw [map_inv]; rfl
  rw [e]
  exact h g⁻¹

def restrictHom (ρ : G →* (X ≃ᵢ X)) (Z : Set X) (h : ∀ g, MapsTo (ρ g) Z Z) :
    G →* (Z ≃ᵢ Z) where
  toFun g := restrictIso (ρ g) Z (h g) (mapsTo_symm_of_hom ρ Z h g)
  map_one' := by
    refine IsometryEquiv.ext fun x => Subtype.ext ?_
    change ρ 1 x = x
    rw [map_one]
    rfl
  map_mul' g g' := by
    refine IsometryEquiv.ext fun x => Subtype.ext ?_
    change ρ (g * g') x = ρ g (ρ g' x)
    rw [map_mul]
    rfl

end Restrict

def hullSpace {X : Type} [MetricSpace X] [CompleteSpace X] [IsHadamard X] (S : Set X) :
    HadamardSpace :=
  subspace (hull S) (isClosed_hull S) (midConvex_hull S)

theorem separableSpace_hullSpace {X : Type} [MetricSpace X] [CompleteSpace X] [IsHadamard X]
    {S : Set X} (hS : S.Countable) : TopologicalSpace.SeparableSpace (hullSpace S) :=
  (isSeparable_hull hS).separableSpace

end

end B0039
