module

public import B0013.RegisterDepth

@[expose] public section

namespace B0013.Register
open Statements Finset

def FalseOn (S : Finset Assignment) (p : Instance) :=
  ∃ y ∈ S, ∀ x ∈ S, ∃ u ∈ S, ∀ v ∈ S,
    eval p.2 (step (step (fun _ => false) (Raw.headPair p.1) y x)
      (Raw.tailPair p.1) u v) ≠ true

theorem reply {S : Finset Assignment} {N r : Nat} (cov : UniversalOn S N r)
    {A : Finset Nat} (le : A.card ≤ r) (sub : A ⊆ range N) (x : ↥A → Bool) :
    ∃ b ∈ S, ∀ a, put a A b = fill a A x := by
  obtain ⟨b, hb, hit⟩ := cov A (fun _ h => mem_range.mp (sub h)) le
    (fill (fun _ => false) A x)
  refine ⟨b, hb, fun a => ?_⟩
  funext i
  by_cases inside : i ∈ A
  · simpa [put, fill, inside] using hit i inside
  simp [put, fill, inside]

theorem ordinary (A : Finset Nat) (x a : Assignment) :
    fill a A (fun i => x i.val) = put a A x := by
  funext i
  by_cases inside : i ∈ A <;> simp [fill, put, inside]

theorem complete {d : Nat} (wide : 3 ≤ d) {p : Instance} (valid : Raw.legal d p = true) :
    FalseOn (family (depth d p)) p ↔
      ¬ Four p.2 (Raw.headPair p.1) (Raw.tailPair p.1) (fun _ => false) := by
  let S := family (depth d p)
  let a := fun _ : Nat => false
  let l := Raw.headPair p.1
  let r := Raw.tailPair p.1
  let k := Raw.existCount p
  have cap : (l.2 ∪ r.2).card ≤ k := card_union_le ..
  have left : l.2.card ≤ k := Nat.le_add_right ..
  have right : r.2.card ≤ k := Nat.le_add_left ..
  obtain ⟨large, small, mid⟩ := radii_le_universalRadius wide right
  have cov : UniversalOn S p.1.length (universalRadius d k) :=
    rows (depth_spec d p).1 (depth_spec d p).2
  obtain ⟨w, idx⟩ := Raw.well_formed.mp valid
  have eq := two_radii (a := a) w idx cap
    (Y := S) (U := S) (fun I hi h => cov I hi (h.trans large))
    (fun I hi h => cov I hi (h.trans small))
  rw [eq]
  constructor
  · rintro ⟨y, hy, all⟩
    refine ⟨y, hy, fun x => ?_⟩
    obtain ⟨b, hb, first⟩ := reply cov (left.trans mid) (filter_subset _ _) x
    obtain ⟨u, hu, last⟩ := all b hb
    refine ⟨u, hu, fun v => ?_⟩
    obtain ⟨c, hc, final⟩ := reply cov (right.trans mid) (filter_subset _ _) v
    have result : eval p.2 (step (step a l y b) r u c) ≠ true := last c hc
    rw [step, step, first, final] at result
    exact result
  rintro ⟨y, hy, all⟩
  refine ⟨y, hy, fun x _ => ?_⟩
  obtain ⟨u, hu, last⟩ := all (fun i => x i.val)
  refine ⟨u, hu, fun v _ => ?_⟩
  have result := last (fun i => v i.val)
  rw [ordinary, ordinary] at result
  exact result

end B0013.Register
