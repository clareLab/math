module

public import B0206.Base.Lie.IteratedCommutator

@[expose] public section

namespace B0206.Base

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def polygonLength (v : List (σ.layer 1)) : ℝ :=
  (v.map fun w => Real.sqrt (σ.inner w w)).sum

theorem polygonLength_nonneg (v : List (σ.layer 1)) : 0 ≤ σ.polygonLength v :=
  List.sum_nonneg fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact Real.sqrt_nonneg _

theorem polygonLength_append (v w : List (σ.layer 1)) :
    σ.polygonLength (v ++ w) = σ.polygonLength v + σ.polygonLength w := by
  simp [polygonLength]

theorem polygonLength_singleton (w : σ.layer 1) :
    σ.polygonLength [w] = Real.sqrt (σ.inner w w) := by
  simp [polygonLength]

theorem polygonLength_neg_reverse (v : List (σ.layer 1)) :
    σ.polygonLength (v.map Neg.neg).reverse = σ.polygonLength v := by
  simp only [polygonLength, List.map_reverse, List.sum_reverse, List.map_map]
  congr 2
  funext w
  simp

theorem carnotCaratheodoryDist_eq (x y : 𝔤) : carnotCaratheodoryDist σ x y =
    sInf {ℓ | ∃ v : List (σ.layer 1), (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧
      ℓ = σ.polygonLength v} := rfl

theorem bddBelow_polygonLength (x y : 𝔤) : BddBelow {ℓ | ∃ v : List (σ.layer 1),
    (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧ ℓ = σ.polygonLength v} :=
  ⟨0, by rintro ℓ ⟨v, -, rfl⟩; exact σ.polygonLength_nonneg v⟩

theorem carnotCaratheodoryDist_le {x y : 𝔤} (v : List (σ.layer 1))
    (hv : (v.map Subtype.val).foldl (bchProduct σ.step) x = y) :
    carnotCaratheodoryDist σ x y ≤ σ.polygonLength v :=
  csInf_le (σ.bddBelow_polygonLength x y) ⟨v, hv, rfl⟩

theorem carnotCaratheodoryDist_nonneg (x y : 𝔤) : 0 ≤ carnotCaratheodoryDist σ x y := by
  rw [carnotCaratheodoryDist_eq]
  by_cases h : {ℓ | ∃ v : List (σ.layer 1),
      (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧ ℓ = σ.polygonLength v}.Nonempty
  · exact le_csInf h (by rintro ℓ ⟨v, -, rfl⟩; exact σ.polygonLength_nonneg v)
  · rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]

variable (h2 : 2 ≤ σ.step)
include h2

theorem foldl_eq_bchProduct_groupProduct (x : 𝔤) (v : List 𝔤) :
    v.foldl (bchProduct σ.step) x = bchProduct σ.step x (σ.groupProduct v) := by
  have h := σ.foldl_bchProduct_left x 0 v
  rw [σ.bchProduct_zero_right' (by omega)] at h
  exact h

theorem exists_polygon (x y : 𝔤) :
    ∃ v : List (σ.layer 1), (v.map Subtype.val).foldl (bchProduct σ.step) x = y := by
  obtain ⟨w, hw, hwy⟩ := σ.mem_layerOneProducts h2 (bchProduct σ.step (-x) y)
  refine ⟨w.attach.map fun z => ⟨z.1, hw z.1 z.2⟩, ?_⟩
  have hmap : ((w.attach.map fun z => (⟨z.1, hw z.1 z.2⟩ : σ.layer 1)).map Subtype.val) = w := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, σ.foldl_eq_bchProduct_groupProduct h2, hwy, ← σ.bchProduct_assoc,
    σ.bchProduct_neg_right (by omega), σ.bchProduct_zero_left' (by omega)]

theorem le_carnotCaratheodoryDist {x y : 𝔤} {c : ℝ}
    (h : ∀ v : List (σ.layer 1), (v.map Subtype.val).foldl (bchProduct σ.step) x = y →
      c ≤ σ.polygonLength v) : c ≤ carnotCaratheodoryDist σ x y := by
  obtain ⟨v, hv⟩ := σ.exists_polygon h2 x y
  exact le_csInf ⟨_, v, hv, rfl⟩ (by rintro ℓ ⟨w, hw, rfl⟩; exact h w hw)

theorem exists_polygonLength_lt {x y : 𝔤} {ε : ℝ} (hε : 0 < ε) :
    ∃ v : List (σ.layer 1), (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧
      σ.polygonLength v < carnotCaratheodoryDist σ x y + ε := by
  obtain ⟨v, hv⟩ := σ.exists_polygon h2 x y
  have hne : {ℓ | ∃ v : List (σ.layer 1),
      (v.map Subtype.val).foldl (bchProduct σ.step) x = y ∧ ℓ = σ.polygonLength v}.Nonempty :=
    ⟨_, v, hv, rfl⟩
  obtain ⟨ℓ, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (carnotCaratheodoryDist σ x y) hε)
  exact ⟨w, hw, hlt⟩

omit h2 in
theorem carnotCaratheodoryDist_self (x : 𝔤) : carnotCaratheodoryDist σ x x = 0 :=
  le_antisymm (by simpa [polygonLength] using σ.carnotCaratheodoryDist_le (x := x) (y := x) [] rfl)
    (σ.carnotCaratheodoryDist_nonneg x x)

theorem carnotCaratheodoryDist_triangle (x y z : 𝔤) :
    carnotCaratheodoryDist σ x z ≤ carnotCaratheodoryDist σ x y + carnotCaratheodoryDist σ y z := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨v, hv, hvl⟩ := σ.exists_polygonLength_lt h2 (x := x) (y := y) (half_pos hε)
  obtain ⟨w, hw, hwl⟩ := σ.exists_polygonLength_lt h2 (x := y) (y := z) (half_pos hε)
  have h := σ.carnotCaratheodoryDist_le (v ++ w)
    (by rw [List.map_append, List.foldl_append, hv, hw])
  rw [σ.polygonLength_append] at h
  linarith

theorem foldl_neg_reverse {x y : 𝔤} (v : List (σ.layer 1))
    (hv : (v.map Subtype.val).foldl (bchProduct σ.step) x = y) :
    (((v.map Neg.neg).reverse).map Subtype.val).foldl (bchProduct σ.step) y = x := by
  have hmap : (((v.map Neg.neg).reverse).map Subtype.val) =
      ((v.map Subtype.val).map Neg.neg).reverse := by
    rw [List.map_reverse, List.map_map, List.map_map]
    rfl
  rw [hmap, σ.foldl_eq_bchProduct_groupProduct h2, σ.groupProduct_reverse_neg h2, ← hv,
    σ.foldl_eq_bchProduct_groupProduct h2, σ.bchProduct_assoc, σ.bchProduct_neg_right (by omega),
    σ.bchProduct_zero_right' (by omega)]

theorem carnotCaratheodoryDist_comm (x y : 𝔤) :
    carnotCaratheodoryDist σ x y = carnotCaratheodoryDist σ y x := by
  have key : ∀ a b : 𝔤, carnotCaratheodoryDist σ a b ≤ carnotCaratheodoryDist σ b a := by
    intro a b
    refine σ.le_carnotCaratheodoryDist h2 fun v hv => ?_
    rw [← σ.polygonLength_neg_reverse]
    exact σ.carnotCaratheodoryDist_le _ (σ.foldl_neg_reverse h2 v hv)
  exact le_antisymm (key x y) (key y x)

omit h2 in
theorem carnotCaratheodoryDist_bchProduct_le (x : 𝔤) (w : σ.layer 1) :
    carnotCaratheodoryDist σ x (bchProduct σ.step x w) ≤ Real.sqrt (σ.inner w w) := by
  have h := σ.carnotCaratheodoryDist_le (x := x) (y := bchProduct σ.step x w) [w] rfl
  rwa [σ.polygonLength_singleton] at h

end Stratification

end B0206.Base
