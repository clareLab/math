module

public import B0180.Center.NormalizedCuts
import Mathlib.Tactic.Abel

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {i : ℕ}

theorem image_boxes_subset {S T : Finset (Fin d → ℤ)} (R : ℕ) (g : (Fin d → ℤ) → Fin d → ℤ)
    (h : ∀ v ∈ S, ∃ w ∈ T, redS Λ i (g v) = redS Λ i (g w)) :
    (S.biUnion fun v => boxA Λ i R (g v)).image (nrmA Λ i) ⊆
      (T.biUnion fun v => boxA Λ i R (g v)).image (nrmA Λ i) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
  obtain ⟨v, hv, hb⟩ := mem_biUnion.1 hb
  obtain ⟨w, hw, he⟩ := h v hv
  have hm := mem_image_of_mem (nrmA Λ i) hb
  rw [normalized_boxA_eq he] at hm
  obtain ⟨c, hc, he'⟩ := mem_image.1 hm
  exact mem_image.2 ⟨c, mem_biUnion.2 ⟨w, hw, hc⟩, he'⟩

open Classical in
noncomputable def latticePoints (Λ : AddSubgroup (Fin d → ℤ)) (R : ℕ) :=
  (box R).filter (· ∈ Λ)

theorem normalized_latticeBoxes (Λ : AddSubgroup (Fin d → ℤ)) {r : ℕ} (hr : 1 ≤ r)
    (R W : ℕ) (g : (Fin d → ℤ) → Fin d → ℤ) (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (he : ∀ v w, v - w ∈ Hs Λ (lev Λ r) → g v - g w ∈ Hs Λ (lev Λ r) ∧ (P v → P w)) :
    (((latticePoints Λ W).filter P).biUnion fun v => boxA Λ (lev Λ r) R (g v)).image
      (nrmA Λ (lev Λ r)) =
    (((repOf Λ r W).filter P).biUnion fun v => boxA Λ (lev Λ r) R (g v)).image
      (nrmA Λ (lev Λ r)) := by
  classical
  obtain ⟨hs, -, ha⟩ := repOf_spec Λ hr W
  apply Subset.antisymm
  · apply image_boxes_subset
    intro v hv
    obtain ⟨hv', hp⟩ := mem_filter.1 hv
    obtain ⟨w, hw, hsub⟩ := ha v hv'
    obtain ⟨hg, hP⟩ := he v w hsub
    exact ⟨w, mem_filter.2 ⟨hw, hP hp⟩, (secOK_lev Λ r le_rfl).red_congr hg⟩
  · apply image_boxes_subset
    intro v hv
    obtain ⟨hv', hp⟩ := mem_filter.1 hv
    exact ⟨v, mem_filter.2 ⟨hs hv', hp⟩, rfl⟩

theorem normalized_neighborBoxes (Λ : AddSubgroup (Fin d → ℤ)) {r : ℕ} (hr : 1 ≤ r)
    (R W : ℕ) (c : Fin d → ℤ) :
    (nbA Λ (lev Λ r) R c (latticePoints Λ W)).image (nrmA Λ (lev Λ r)) =
    (nbA Λ (lev Λ r) R c (repOf Λ r W)).image (nrmA Λ (lev Λ r)) := by
  have h := normalized_latticeBoxes Λ hr R W (fun v => -c - v) (fun _ => True) (by
    intro v w he
    rw [show -c - v - (-c - w) = -(v - w) by abel]
    exact ⟨(Hs Λ _).neg_mem he, id⟩)
  simpa only [filter_true, nbA] using h

variable {X : Type*} (s : Fin d → Equiv.Perm X) (x : X) (r : ℕ)

open Classical in
noncomputable def positiveBoxes : Finset (Cut d) :=
  ((latticePoints (latC s x r) (2 * c0B d * r)).filter fun v => 0 < piC s x r v).biUnion
    fun v => boxA (latC s x r) (levC s x r) (c0B d * r) v

noncomputable def neighborBoxes (ry : ℕ) (c : Fin d → ℤ) : Finset (Cut d) :=
  xexpNorm (latC s x r) (levC s x r) (kNorm d) (lev (latC s x r) ry - levC s x r)
    (nbA (latC s x r) (lev (latC s x r) ry) (c0B d * ry) c
      (latticePoints (latC s x r) ((3 * c0B d + 3 * c1B d) * r)))

noncomputable def latticeCuts (P : Finset X) (sc : X → ℕ) (cf : X → Fin d → ℤ) :=
  positiveBoxes s x r ∪ P.biUnion fun y => neighborBoxes s x r (sc y) (cf y)

variable {s x r}

theorem normalized_positiveBoxes (hr : 1 ≤ r) :
    (positiveBoxes s x r).image (nrmA (latC s x r) (levC s x r)) =
      (dupA s x r).image (nrmA (latC s x r) (levC s x r)) := by
  classical
  exact normalized_latticeBoxes (latC s x r) hr (c0B d * r) (2 * c0B d * r)
    (fun v => v) (fun v => 0 < piC s x r v)
    (fun _ _ he => ⟨he, fun h => (piC_congr (s := s) (x := x) (r := r) he) ▸ h⟩)

theorem normalized_neighborBoxes_eq (hr : 1 ≤ r) {ry : ℕ} (hle : r ≤ ry) (c : Fin d → ℤ) :
    (neighborBoxes s x r ry c).image (nrmA (latC s x r) (levC s x r)) =
      (nbXNorm s x r ry c).image (nrmA (latC s x r) (levC s x r)) := by
  unfold neighborBoxes nbXNorm
  apply xexpNorm_eq_of_normalized
  have h : levC s x r ≤ lev (latC s x r) ry := lev_mono _ hle
  rw [Nat.add_sub_of_le h]
  exact normalized_neighborBoxes _ (hr.trans hle) _ _ _

theorem image_biUnion_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {P : Finset α} {f g : α → Finset β} {u : β → γ}
    (h : ∀ x ∈ P, (f x).image u = (g x).image u) :
    (P.biUnion f).image u = (P.biUnion g).image u := by
  have he : ∀ k : α → Finset β, (P.biUnion k).image u = P.biUnion fun x => (k x).image u := by
    intro k
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
      obtain ⟨a, ha, hb'⟩ := mem_biUnion.1 hb
      exact mem_biUnion.2 ⟨a, ha, mem_image_of_mem u hb'⟩
    · intro hz
      obtain ⟨a, ha, hu⟩ := mem_biUnion.1 hz
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
      exact mem_image.2 ⟨b, mem_biUnion.2 ⟨a, ha, hb⟩, rfl⟩
  rw [he, he]
  exact biUnion_congr rfl h

theorem tileMap_latticeCuts {P : Finset X} {sc : X → ℕ} (hr : 1 ≤ r)
    (hle : ∀ y ∈ P, r ≤ sc y) (cf : X → Fin d → ℤ) (lo hi : Fin d → ℤ) :
    tileMap (latC s x r) (levC s x r) lo hi (latticeCuts s x r P sc cf) =
      tileMap (latC s x r) (levC s x r) lo hi (cutsXNorm s x r P sc cf) := by
  apply tileMap_eq_of_normalized
  unfold latticeCuts cutsXNorm
  rw [image_union, image_union, normalized_positiveBoxes hr]
  exact congrArg _ (image_biUnion_congr fun y hy => normalized_neighborBoxes_eq hr (hle y hy) _)

end B0180
