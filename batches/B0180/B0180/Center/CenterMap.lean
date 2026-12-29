module

public import B0180.Center.CloseGrid
public import B0180.Commuting.Permutation
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} (s : Fin d → Equiv.Perm X)

noncomputable def centerMap [DecidableEq X] (x : X) (r : ℕ) (P : Finset X) (sc : X → ℕ)
    (cf : X → Fin d → ℤ) : Fin d → X → X :=
  imageMap (orbitMap s x) (RX s x r P sc)
    (tileMap (latC s x r) (levC s x r) (-hiC d r) (hiC d r) (cutsXNorm s x r P sc cf))

variable {s}

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)
include hx hr

theorem approximatedBy_center_norm [DecidableEq X] (P : Finset X) (sc : X → ℕ) (cf : X → Fin d → ℤ)
    (hP : ∀ y ∈ P, DefectFree s y (aB d * sc y) ∧ r ≤ sc y ∧ sc y ≤ 2 * r ∧ y = orbitMap s x (cf
          y) ∧
      l1 (cf y) ≤ 3 * c1B d * r) (hcard : P.card ≤ nNb d) :
    ApproximatedBy (fun j => ⇑(s j)) ((EC s x r).filter fun p => ∀ y ∈ P, p ∉ EC s y (sc y))
      (cclGrid d (levC s x r) (nTotNorm d) (2 * c0B d + 1) * ms (latC s x r) (levC s x r) *
        r ^ (d - levC s x r - 1)) (centerMap s x r P sc cf) := by
  classical
  have hout : ∀ m < levC s x r, Out (latC s x r) (Wc (latC s x r) m) := fun m hm => out_C hm
  have hcl : ∀ j < levC s x r, cl (latC s x r) j ≤ r := fun j hj => cl_le_C hj
  have hfree : ∀ a ∈ cutsXNorm s x r P sc cf, a.2.1 ∉ Piv (latC s x r) (levC s x r) := by
    intro a ha
    unfold cutsXNorm at ha
    rcases mem_union.1 ha with h1 | h1
    · unfold dupA boxA at h1
      obtain ⟨v, -, h2⟩ := mem_biUnion.1 h1
      obtain ⟨q, hq, h3⟩ := mem_biUnion.1 h2
      simp only [mem_insert, mem_singleton] at h3
      rcases h3 with rfl | rfl <;> exact mem_compl.1 hq
    · obtain ⟨y, hy, h2⟩ := mem_biUnion.1 h1
      have hle : levC s x r ≤ lev (latC s x r) (sc y) := lev_mono _ (hP y hy).2.1
      have hle2 : lev (latC s x r) (sc y) ≤ lev (latC s x r) (2 * r) :=
        lev_mono _ (hP y hy).2.2.1
      have e : levC s x r + (lev (latC s x r) (sc y) - levC s x r) = lev (latC s x r) (sc y) := by
        omega
      refine xexpNorm_free (r := 2 * r) (levC s x r) (kNorm d)
        (lev (latC s x r) (sc y) - levC s x r) _ (by omega) (fun a' ha' => ?_) a h2
      rw [e]
      unfold nbA boxA at ha'
      obtain ⟨v, -, h3⟩ := mem_biUnion.1 ha'
      obtain ⟨q, hq, h4⟩ := mem_biUnion.1 h3
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with rfl | rfl <;> exact mem_compl.1 hq
  have hsat : CutSet (QC s x r) (cutsXNorm s x r P sc cf) (cutHolds (latC s x r) (levC s x r))
      (RX s x r P sc) := by
    refine ⟨fun z hz => (mem_filter.1 (mem_filter.1 hz).1).1, fun z hz z' hz' hzz hzR => ?_⟩
    obtain ⟨hzS, hzy⟩ := mem_filter.1 hzR
    obtain ⟨-, hzD⟩ := mem_filter.1 hzS
    refine mem_filter.2 ⟨mem_filter.2 ⟨hz', fun hD => hzD ((dup_congr fun a ha =>
      hzz a (mem_union_left _ ha)).2 hD)⟩, fun y hy hmem => hzy y hy ?_⟩
    obtain ⟨hcy, h1, h2, h3, h4⟩ := hP y hy
    exact (nb_congr_norm hx hr h1 h2 hcy h3 h4 hz hz' fun a ha =>
      hzz a (mem_union_right _ (mem_biUnion.2 ⟨y, hy, ha⟩))).2 hmem
  have hside : ∀ t ∉ Piv (latC s x r) (levC s x r),
      hiC d r t - (-hiC d r) t + 1 ≤ ((2 * c0B d + 1 : ℕ) : ℤ) * r := by
    intro t _
    simp only [hiC, Pi.neg_apply]
    have : (1 : ℤ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith
  have hcl' := approximatedBy_of_cuts (latC s x r) (levC s x r) (nTotNorm d) (2 * c0B d + 1) r
    (-hiC d r) (hiC d r) (cutsXNorm s x r P sc cf) (RX s x r P sc) hout hr hcl
    (card_cutsXNorm_le hr cf (fun y hy => ⟨(hP y hy).2.1, (hP y hy).2.2.1⟩) hcard) hfree hside
    hsat
  have hinj : Set.InjOn (orbitMap s x) ↑(RX s x r P sc) :=
    (injOn_QS hx hr).mono (coe_subset.2 (filter_subset _ _))
  have hT : ∀ j, ∀ z ∈ RX s x r P sc, orbitMap s x (stepS (latC s x r) (levC s x r) j z) =
      (fun j => ⇑(s j)) j (orbitMap s x z) := fun j z hz =>
    (step_QC hx hr (mem_filter.1 (mem_filter.1 hz).1).1 j).symm
  have himg : (RX s x r P sc).image (orbitMap s x) =
      (EC s x r).filter fun p => ∀ y ∈ P, p ∉ EC s y (sc y) := by
    ext p
    simp only [RX, mem_image, mem_filter]
    constructor
    · rintro ⟨z, ⟨hzS, hzy⟩, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_filter.1 hzS).1, hzy⟩
    · rintro ⟨hp, hpy⟩
      rw [← image_QS hx hr] at hp
      obtain ⟨z, hzS, rfl⟩ := mem_image.1 hp
      exact ⟨z, ⟨hzS, hpy⟩, rfl⟩
  rw [← himg]
  exact approximatedBy_image (orbitMap s x) hinj hT hcl'

end Center

end B0180
