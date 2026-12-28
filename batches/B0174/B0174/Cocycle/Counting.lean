module

public import B0174.Cocycle.Potential
public import B0174.Cocycle.Boundary

@[expose] public section

namespace B0174

open Finset B0041 Classical

noncomputable section

theorem card_le_of_fiber_bound {X Y : Type*} [DecidableEq Y] (S U : Finset X)
    (f : X → Y) (c : ℝ) (h : S ⊆ U)
    (hf : ∀ y ∈ U.image f, ((S.filter fun x => f x = y).card : ℝ) ≤
      c * (U.filter fun x => f x = y).card) : (S.card : ℝ) ≤ c * U.card := by
  have hm : (S : Set X).MapsTo f (U.image f) := fun x hx => mem_image_of_mem f (h hx)
  rw [card_eq_sum_card_fiberwise hm, card_eq_sum_card_image f U, Nat.cast_sum,
    Nat.cast_sum, mul_sum]
  exact sum_le_sum hf

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} (t : Fin r → Equiv.Perm X)
  (ht : ∀ i j, t i * t j = t j * t i) {θ η' : ℝ} (b : X)
  (T : TilingData r (stabilizerLattice t ht b) θ η') {A : Type*} [CommGroup A]
  (w : Fin r → X → A)

theorem card_noninner (hη : 0 ≤ η') (i : Fin r) :
    (((orbitFiber t ht b).filter fun x =>
      IsRegular t ht b T w x ∧ ¬ IsInner T (tilePoint t ht b T x) i).card : ℝ) ≤
      η' * (orbitFiber t ht b).card := by
  let S := (orbitFiber t ht b).filter (IsRegular t ht b T w)
  let U := S.filter fun x => ¬ IsInner T (tilePoint t ht b T x) i
  have hSU : U ⊆ S := filter_subset _ _
  have hS : S ⊆ orbitFiber t ht b := filter_subset _ _
  rw [← filter_filter]
  refine le_trans (b := η' * S.card) ?_ (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_le_card hS) hη)
  refine card_le_of_fiber_bound U S (tileCorner t ht b T) η' hSU ?_
  intro c hc
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  obtain ⟨hxo, hxr⟩ := mem_filter.mp hx
  let V := T.D.filter fun d => ¬ (T.coefC (d + Pi.single i 1) = 0 ∧
    ∀ k, (T.coefH (d + Pi.single i 1) k).natAbs ≤ T.B)
  have hu : (U.filter fun y => tileCorner t ht b T y = tileCorner t ht b T x).card ≤ V.card := by
    refine card_le_card_of_injOn (tilePoint t ht b T) (fun y hy => ?_) ?_
    · exact mem_filter.mpr ⟨T.red_mem _, (mem_filter.mp (mem_filter.mp hy).1).2⟩
    intro y hy z hz he
    obtain ⟨hyU, hyc⟩ := mem_filter.mp hy
    obtain ⟨hzU, hzc⟩ := mem_filter.mp hz
    have hy' := sameOrbit_of_mem t ht b (hS (hSU hyU))
    have hz' := sameOrbit_of_mem t ht b (hS (hSU hzU))
    exact (latticeAction_tile t ht b T y hy').symm.trans (by
      rw [hyc, he, ← hzc]; exact latticeAction_tile t ht b T z hz')
  have hd : T.D.card ≤
      (S.filter fun y => tileCorner t ht b T y = tileCorner t ht b T x).card := by
    refine card_le_card_of_injOn (fun d => latticeAction t ht
      (tileCorner t ht b T x + d) b) (fun d hd => ?_) ?_
    · obtain ⟨_, hc, hr⟩ := tile_of_regular t ht b T w x hxr d hd
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hr⟩, hc⟩
      rw [mem_orbitFiber, orbitBase_latticeAction]
      exact (orbitBase_eq_of_sameOrbit t ht hxr.1).trans ((mem_orbitFiber t ht b x).mp hxo)
    intro d hd e he h
    have h1 := (tile_of_regular t ht b T w x hxr d hd).1
    have h2 := (tile_of_regular t ht b T w x hxr e he).1
    exact h1.symm.trans ((congrArg (tilePoint t ht b T) h).trans h2)
  exact (Nat.cast_le.mpr hu).trans ((T.inner i).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hη))

def defectNeighborhood (R : ℕ) : Finset X :=
  (box (d := r) R).biUnion fun z => (badSet t w).image (latticeAction t ht z)

theorem card_defectNeighborhood (R : ℕ) :
    (defectNeighborhood t ht w R).card ≤ (2 * R + 1) ^ r * (badSet t w).card := by
  refine card_biUnion_le.trans ?_
  rw [← card_box (d := r), ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => card_image_le

theorem good_of_not_mem {R : ℕ} (hR : T.δ + T.ρ ≤ R) {x : X} (hx : x ∈ orbitFiber t ht b)
    (h : x ∉ defectNeighborhood t ht w R) : IsGood t ht b T w x := by
  intro u hu hb
  apply h
  let d := tilePoint t ht b T x
  have hd : nrm d ≤ T.δ := T.D_nrm d (T.red_mem _)
  refine mem_biUnion.mpr ⟨d - u, mem_box.mpr
    ((nrm_sub_le _ _).trans ((Nat.add_le_add hd hu).trans hR)), mem_image.mpr ⟨_, hb, ?_⟩⟩
  rw [← latticeAction_add_apply, show d - u + (tileCorner t ht b T x + u) =
    tileCorner t ht b T x + d by abel]
  exact latticeAction_tile t ht b T x (sameOrbit_of_mem t ht b hx)

theorem card_changes_on_orbit (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8) (hη : 0 ≤ η')
    {R : ℕ} (hR : T.δ + T.ρ ≤ R) (i : Fin r) :
    (((orbitFiber t ht b).filter fun x => x ∉ defectNeighborhood t ht w R ∧
      (newPerm t ht b T w i x, newWeight t ht b T w i x) ≠ (t i x, w i x)).card : ℝ) ≤
      (r * (24 * θ) + η') * (orbitFiber t ht b).card := by
  let S := orbitFiber t ht b
  let U := S.filter fun x => ¬ IsKept t ht b T x
  let V := S.filter fun x => IsRegular t ht b T w x ∧ ¬ IsInner T (tilePoint t ht b T x) i
  rw [add_mul]
  refine le_trans (b := ((U ∪ V).card : ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro x hx
    obtain ⟨hx, hgood, hne⟩ := mem_filter.mp hx
    by_cases hk : IsKept t ht b T x
    · have hreg : IsRegular t ht b T w x := ⟨sameOrbit_of_mem t ht b hx, hk,
        good_of_not_mem t ht b T w hR hx hgood⟩
      refine mem_union_right _ (mem_filter.mpr ⟨hx, hreg, fun hin => hne ?_⟩)
      rw [newPerm_eq_of_inner t ht b T w i x hreg hin,
        newWeight_eq_of_inner t ht b T w i x hreg hin]
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hk⟩)
  · apply (Nat.cast_le.mpr (card_union_le U V)).trans
    rw [Nat.cast_add]
    exact add_le_add (card_not_kept t ht b T hθ0 hθ) (card_noninner t ht b T w hη i)

end

end B0174
