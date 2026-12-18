import B0008.Attachment.Classes

namespace B0008

open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {X : Type} (u : X) (C Y₀ : Finset X)

abbrev AttachSite := BookSite {v : X // v ≠ u} C ⊕ Y₀

def leftSite (v : X) : AttachSite u C Y₀ :=
  if h : v = u then .inl (.inl ()) else .inl (.inr (.inl ⟨v, h⟩))

def rightSite (v : X) : AttachSite u C Y₀ :=
  if h : v ∈ C then .inl (.inr (.inr ⟨v, h⟩)) else .inl (.inl ())

def auxSite (v : X) : AttachSite u C Y₀ :=
  if h : v ∈ Y₀ then .inr ⟨v, h⟩ else .inl (.inl ())

def placeA : AttachSite u C Y₀ → X
  | .inl (.inl _) => u
  | .inl (.inr (.inl b)) => b.val
  | .inl (.inr (.inr c)) => c.val
  | .inr o => o.val

def placeB : AttachSite u C Y₀ → X
  | .inl (.inl _) => u
  | .inl (.inr (.inl b)) => b.val
  | .inl (.inr (.inr _)) => u
  | .inr _ => u

def placeC : AttachSite u C Y₀ → X
  | .inl (.inl _) => u
  | .inl (.inr (.inl _)) => u
  | .inl (.inr (.inr c)) => c.val
  | .inr _ => u

theorem leftSite_self : leftSite u C Y₀ u = .inl (.inl ()) := by simp [leftSite]

theorem leftSite_of_ne {v : X} (h : v ≠ u) : leftSite u C Y₀ v = .inl (.inr (.inl ⟨v, h⟩)) := by
  simp [leftSite, h]

theorem rightSite_of_mem {v : X} (h : v ∈ C) :
    rightSite u C Y₀ v = .inl (.inr (.inr ⟨v, h⟩)) := by
  simp [rightSite, h]

theorem rightSite_self (hu : u ∉ C) : rightSite u C Y₀ u = .inl (.inl ()) := by
  simp [rightSite, hu]

theorem auxSite_of_mem {v : X} (h : v ∈ Y₀) : auxSite u C Y₀ v = .inr ⟨v, h⟩ := by
  simp [auxSite, h]

theorem leftSite_ne_right (v : X) (c : C) : leftSite u C Y₀ v ≠ .inl (.inr (.inr c)) := by
  unfold leftSite
  split_ifs <;> simp

theorem leftSite_ne_aux (v : X) (o : Y₀) : leftSite u C Y₀ v ≠ .inr o := by
  unfold leftSite
  split_ifs <;> simp

theorem rightSite_ne_left (v : X) (b : {v : X // v ≠ u}) :
    rightSite u C Y₀ v ≠ .inl (.inr (.inl b)) := by
  unfold rightSite
  split_ifs <;> simp

theorem rightSite_ne_aux (v : X) (o : Y₀) : rightSite u C Y₀ v ≠ .inr o := by
  unfold rightSite
  split_ifs <;> simp

theorem placeA_leftSite (v : X) : placeA u C Y₀ (leftSite u C Y₀ v) = v := by
  by_cases h : v = u <;> simp [leftSite, placeA, h]

theorem placeB_leftSite (v : X) : placeB u C Y₀ (leftSite u C Y₀ v) = v := by
  by_cases h : v = u <;> simp [leftSite, placeB, h]

theorem placeC_leftSite (v : X) : placeC u C Y₀ (leftSite u C Y₀ v) = u := by
  by_cases h : v = u <;> simp [leftSite, placeC, h]

theorem placeA_rightSite (hu : u ∉ C) {v : X} (hv : v = u ∨ v ∈ C) :
    placeA u C Y₀ (rightSite u C Y₀ v) = v := by
  rcases hv with rfl | hv <;> simp [rightSite, placeA, *]

theorem placeB_rightSite (v : X) : placeB u C Y₀ (rightSite u C Y₀ v) = u := by
  unfold rightSite
  split_ifs <;> rfl

theorem placeC_rightSite (hu : u ∉ C) {v : X} (hv : v = u ∨ v ∈ C) :
    placeC u C Y₀ (rightSite u C Y₀ v) = v := by
  rcases hv with rfl | hv <;> simp [rightSite, placeC, *]

variable [Fintype X]

theorem joint_price {Y : Type} [MetricSpace Y] (Q : SpectralPlacementPrices K Y)
    (x : AttachSite u C Y₀ → Y) :
    Q.price (jointRaw K {v : X // v ≠ u} C Y₀) x = Q.diagonal (Finset.univ.image (x ∘ Sum.inl)) :=
  (price_congr_of_class Q (joint_class _ _ _).symm x).trans (price_diagonal_group Q Sum.inl x)

theorem left_diagonal_price {Y : Type} [MetricSpace Y] (Q : SpectralPlacementPrices K Y)
    (x : AttachSite u C Y₀ → Y) :
    Q.price ((privateDiagonal K {v : X // v ≠ u}).leftRaw Y₀ C) x =
      Q.diagonal (Finset.univ.image (x ∘ leftSiteIndex)) :=
  (price_congr_of_class Q (left_class _ _ _).symm x).trans (price_diagonal_group Q _ x)

theorem image_placeA_inl :
    Finset.univ.image (placeA u C Y₀ ∘ Sum.inl) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => Finset.mem_image.2 ?_
  by_cases h : v = u
  · exact ⟨.inl (), Finset.mem_univ _, h.symm⟩
  · exact ⟨.inr (.inl ⟨v, h⟩), Finset.mem_univ _, rfl⟩

theorem image_placeB_inl :
    Finset.univ.image (placeB u C Y₀ ∘ Sum.inl) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => Finset.mem_image.2 ?_
  by_cases h : v = u
  · exact ⟨.inl (), Finset.mem_univ _, h.symm⟩
  · exact ⟨.inr (.inl ⟨v, h⟩), Finset.mem_univ _, rfl⟩

theorem image_placeA_leftSiteIndex :
    Finset.univ.image (placeA u C Y₀ ∘ leftSiteIndex) = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => Finset.mem_image.2 ?_
  by_cases h : v = u
  · exact ⟨.inl (), Finset.mem_univ _, h.symm⟩
  · exact ⟨.inr ⟨v, h⟩, Finset.mem_univ _, rfl⟩

theorem image_placeC_inl :
    Finset.univ.image (placeC u C Y₀ ∘ Sum.inl) = insert u C := by
  ext v
  constructor
  · intro hv
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hv
    rcases s with (_ | (_ | c))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem c.2
  · intro hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_image.2 ⟨.inl (), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨.inr (.inr ⟨v, hv⟩), Finset.mem_univ _, rfl⟩

theorem image_sites_union {Y : Type} (hu : u ∉ C) (x : AttachSite u C Y₀ → Y) :
    Finset.univ.image (x ∘ leftSite u C Y₀) ∪ C.image (x ∘ rightSite u C Y₀) =
      Finset.univ.image (x ∘ Sum.inl) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
    · by_cases h : v = u
      · subst h
        exact ⟨.inl (), by rw [leftSite_self]⟩
      · exact ⟨.inr (.inl ⟨v, h⟩), by rw [leftSite_of_ne u C Y₀ h]⟩
    · exact ⟨.inr (.inr ⟨v, hv⟩), by rw [rightSite_of_mem u C Y₀ hv]⟩
  · rintro ⟨s, rfl⟩
    rcases s with (⟨⟩ | (b | c))
    · exact Or.inl ⟨u, by rw [leftSite_self]⟩
    · exact Or.inl ⟨b.1, by rw [leftSite_of_ne u C Y₀ b.2]⟩
    · exact Or.inr ⟨c.1, c.2, by rw [rightSite_of_mem u C Y₀ c.2]⟩

end

end B0008
