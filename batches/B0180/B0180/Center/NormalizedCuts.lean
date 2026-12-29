module

public import B0180.Center.CenterMap
public import B0180.Center.FiberMaximum
import Mathlib.Tactic.Abel

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {i : ℕ}

theorem mem_normalized_iff (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) {A : Finset (Cut d)}
    {p : Fin d} {z : Fin d → ℤ} {c : ℤ} :
    (z, p, c) ∈ A.image (nrmA Λ i) ↔ ∃ w, (w, p, c) ∈ A ∧ redS Λ i w = z := by
  constructor
  · intro h
    obtain ⟨⟨w, q, b⟩, hw, he⟩ := mem_image.1 h
    simp only [nrmA, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact mem_image.2 ⟨_, hw, rfl⟩

theorem cutsOf_eq_of_normalized {A A' : Finset (Cut d)}
    (he : A.image (nrmA Λ i) = A'.image (nrmA Λ i)) (L : ℕ) :
    cutsOf Λ i L A = cutsOf Λ i L A' := by
  let f := fun a : Cut d =>
    ({(a.2.1, a.2.2 - a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ)),
      (a.2.1, a.2.2 - a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ))} : Finset (Fin d × ℤ))
  have h : ∀ S, cutsOf Λ i L S = (S.image (nrmA Λ i)).biUnion f := by
    intro S
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, he'⟩ := mem_biUnion.1 hx
      exact mem_biUnion.2 ⟨_, mem_image_of_mem _ ha, he'⟩
    · intro hx
      obtain ⟨a, ha, he'⟩ := mem_biUnion.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact mem_biUnion.2 ⟨b, hb, he'⟩
  rw [h A, h A', he]

theorem stripCell_iff_of_normalized {A A' : Finset (Cut d)}
    (he : A.image (nrmA Λ i) = A'.image (nrmA Λ i)) (L : ℕ) (lo hi : Fin d → ℤ) :
    StripCell Λ i L A lo hi ↔ StripCell Λ i L A' lo hi := by
  have h : ∀ S T : Finset (Cut d), S.image (nrmA Λ i) = T.image (nrmA Λ i) →
      StripCell Λ i L S lo hi → StripCell Λ i L T lo hi := by
    rintro S T hst ⟨⟨v, p, c⟩, hv, hl, hu⟩
    have hm : (redS Λ i v, p, c) ∈ T.image (nrmA Λ i) :=
      hst ▸ mem_image_of_mem (nrmA Λ i) hv
    obtain ⟨w, hw, hw'⟩ := (mem_normalized_iff _ _).1 hm
    refine ⟨(w, p, c), hw, ?_⟩
    change c - redS Λ i w p - _ ≤ lo p ∧ hi p < c - redS Λ i w p + _
    rw [hw']
    exact ⟨hl, hu⟩
  exact ⟨h A A' he, h A' A he.symm⟩

theorem cellsMap_eq_of_normalized {A A' : Finset (Cut d)}
    (he : A.image (nrmA Λ i) = A'.image (nrmA Λ i)) (L : ℕ) (lo hi : Fin d → ℤ)
    (ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ) :
    cellsMap Λ i L A lo hi ws = cellsMap Λ i L A' lo hi ws := by
  have h : cellChoice Λ i L A ws = cellChoice Λ i L A' ws := by
    funext a b
    unfold cellChoice
    by_cases hs : StripCell Λ i L A a b
    · rw [ite_eq_left hs, ite_eq_left ((stripCell_iff_of_normalized he L a b).1 hs)]
    · rw [ite_eq_right hs, ite_eq_right (mt (stripCell_iff_of_normalized he L a b).2 hs)]
  unfold cellsMap
  rw [cutsOf_eq_of_normalized he, h]

theorem tileMap_eq_of_normalized {A A' : Finset (Cut d)}
    (he : A.image (nrmA Λ i) = A'.image (nrmA Λ i)) (lo hi : Fin d → ℤ) :
    tileMap Λ i lo hi A = tileMap Λ i lo hi A' := by
  cases i with
  | zero =>
    rw [tileMap, tileMap]
    exact cellsMap_eq_of_normalized he _ _ _ _
  | succ i =>
    have hd : descA Λ i A = descA Λ i A' := by unfold descA; rw [he]
    rw [tileMap, tileMap, hd]
    exact cellsMap_eq_of_normalized he _ _ _ _

theorem xexpNorm_eq_of_normalized {A A' : Finset (Cut d)} {b t K : ℕ}
    (he : A.image (nrmA Λ (b + t)) = A'.image (nrmA Λ (b + t))) :
    (xexpNorm Λ b K t A).image (nrmA Λ b) = (xexpNorm Λ b K t A').image (nrmA Λ b) := by
  cases t with
  | zero => exact he
  | succ t =>
    rw [← Nat.add_assoc] at he
    rw [xexpNorm, xexpNorm, he]

theorem normalized_boxA_eq {v w : Fin d → ℤ} (he : redS Λ i v = redS Λ i w) (R : ℕ) :
    (boxA Λ i R v).image (nrmA Λ i) = (boxA Λ i R w).image (nrmA Λ i) := by
  have h : ∀ a b, redS Λ i a = redS Λ i b →
      (boxA Λ i R a).image (nrmA Λ i) ⊆ (boxA Λ i R b).image (nrmA Λ i) := by
    intro a b hab z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    obtain ⟨q, hq, hu⟩ := mem_biUnion.1 hu
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_image.2 ⟨(b, q, -(R : ℤ)), mem_biUnion.2 ⟨q, hq, mem_insert_self _ _⟩,
        by simp [nrmA, hab]⟩
    · obtain rfl := mem_singleton.1 hu
      exact mem_image.2 ⟨(b, q, (R : ℤ) + 1), mem_biUnion.2 ⟨q, hq, by simp⟩,
        by simp [nrmA, hab]⟩
  exact Subset.antisymm (h _ _ he) (h _ _ he.symm)

end B0180
