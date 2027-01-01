module

public import B0206.Base.Lie.BracketFiltration
public import B0206.Base.Lie.CarnotDilation

@[expose] public section

namespace B0206.Base

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def groupCommutator (u v : 𝔤) : 𝔤 :=
  bchProduct σ.step (bchProduct σ.step (bchProduct σ.step u v) (-u)) (-v)

noncomputable def iteratedGroupCommutator : List 𝔤 → 𝔤
  | [] => 0
  | [a] => a
  | a :: b :: l => σ.groupCommutator a (iteratedGroupCommutator (b :: l))

noncomputable def groupProduct (v : List 𝔤) : 𝔤 :=
  v.foldl (bchProduct σ.step) 0

def layerOneProducts : Set 𝔤 :=
  {y | ∃ v : List 𝔤, (∀ w ∈ v, w ∈ σ.layer 1) ∧ σ.groupProduct v = y}

theorem lowerCentralPiece_eq_sup (j : ℕ) :
    σ.lowerCentralPiece j = σ.gradedPiece j ⊔ σ.lowerCentralPiece (j + 1) := by
  refine le_antisymm (iSup_le fun m => ?_) (sup_le (σ.gradedPiece_le_lowerCentralPiece le_rfl)
    (σ.lowerCentralPiece_antitone (Nat.le_succ j)))
  rcases m with _ | m
  · exact le_sup_of_le_left le_rfl
  · exact le_sup_of_le_right (σ.gradedPiece_le_lowerCentralPiece (by omega))

theorem dilation_sub_smul_mem (r : ℝ) {j : ℕ} {g : 𝔤} (hg : g ∈ σ.lowerCentralPiece j) :
    σ.dilation r g - r ^ j • g ∈ σ.lowerCentralPiece (j + 1) := by
  refine Submodule.iSup_induction (motive := fun g =>
    σ.dilation r g - r ^ j • g ∈ σ.lowerCentralPiece (j + 1)) _ hg (fun m a ha => ?_)
    (by simp) (fun a b ha hb => by rw [map_add, smul_add, add_sub_add_comm]; exact add_mem ha hb)
  rw [σ.dilation_of_mem_gradedPiece r ha, ← sub_smul]
  rcases m with _ | m
  · rw [add_zero, sub_self, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (σ.gradedPiece_le_lowerCentralPiece (by omega) ha)

theorem groupProduct_nil : σ.groupProduct [] = 0 := rfl

theorem zero_mem_layerOneProducts : (0 : 𝔤) ∈ σ.layerOneProducts :=
  ⟨[], by simp, rfl⟩

theorem layer_le_span_rightNormedBracket :
    ∀ j : ℕ, 1 ≤ j → j ≤ σ.step → σ.layer j ≤ Submodule.span ℝ
      (rightNormedBracket '' {l | l.length = j ∧ ∀ x ∈ l, x ∈ σ.layer 1})
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => fun x hx => Submodule.subset_span ⟨[x], ⟨rfl, by simpa using hx⟩, rfl⟩
  | j + 2, _, hj => by
    rw [← σ.span_bracket (j + 1) (by omega) (by omega)]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have ih := layer_le_span_rightNormedBracket (j + 1) (by omega) (by omega) hy
    clear hy
    induction ih using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, ⟨hl, hl1⟩, rfl⟩ := hz
      obtain ⟨b, t, rfl⟩ : ∃ b t, l = b :: t := by
        cases l with
        | nil => simp at hl
        | cons b t => exact ⟨b, t, rfl⟩
      refine Submodule.subset_span ⟨x :: b :: t, ⟨?_, ?_⟩, rfl⟩
      · simp only [List.length_cons] at hl ⊢; omega
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hx
      · exact hl1 w hw
    | zero => rw [lie_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha

variable (h2 : 2 ≤ σ.step)
include h2

theorem iteratedGroupCommutator_sub_mem :
    ∀ l : List 𝔤, l ≠ [] →
      σ.iteratedGroupCommutator l - rightNormedBracket l ∈ σ.lowerCentralPiece (l.length + 1)
  | [], h => absurd rfl h
  | [a], _ => by simp [iteratedGroupCommutator, rightNormedBracket]
  | a :: b :: l, _ => by
    have ih := iteratedGroupCommutator_sub_mem (b :: l) (List.cons_ne_nil _ _)
    have hR := σ.rightNormedBracket_mem_lowerCentralPiece 1 (b :: l)
      (fun z _ => σ.mem_lowerCentralPiece_of_le_one le_rfl z)
    rw [mul_one] at hR
    have hc : σ.iteratedGroupCommutator (b :: l) ∈ σ.lowerCentralPiece (b :: l).length := by
      have := add_mem (σ.lowerCentralPiece_antitone (Nat.le_succ _) ih) hR
      rwa [sub_add_cancel] at this
    have hcomm := σ.groupCommutator_sub_lie_mem h2 (k := (b :: l).length) (by simp) a hc
    show σ.groupCommutator a (σ.iteratedGroupCommutator (b :: l)) -
      ⁅a, rightNormedBracket (b :: l)⁆ ∈ _
    have e : σ.groupCommutator a (σ.iteratedGroupCommutator (b :: l)) -
        ⁅a, rightNormedBracket (b :: l)⁆ =
        (σ.groupCommutator a (σ.iteratedGroupCommutator (b :: l)) -
          ⁅a, σ.iteratedGroupCommutator (b :: l)⁆) +
        ⁅a, σ.iteratedGroupCommutator (b :: l) - rightNormedBracket (b :: l)⁆ := by
      rw [lie_sub]; abel
    rw [e]
    refine add_mem (σ.lowerCentralPiece_antitone (by simp only [List.length_cons]; omega)
      hcomm) ?_
    have := σ.lie_mem_lowerCentralPiece_add (σ.mem_lowerCentralPiece_of_le_one le_rfl a) ih
    exact σ.lowerCentralPiece_antitone (by simp only [List.length_cons]; omega) this

theorem iteratedGroupCommutator_eq {l : List 𝔤} (hl : l.length = σ.step) :
    σ.iteratedGroupCommutator l = rightNormedBracket l := by
  have h := σ.iteratedGroupCommutator_sub_mem h2 l (by rintro rfl; simp at hl; omega)
  rw [hl, σ.lowerCentralPiece_step_succ, Submodule.mem_bot, sub_eq_zero] at h
  exact h

theorem groupProduct_append (v w : List 𝔤) :
    σ.groupProduct (v ++ w) = bchProduct σ.step (σ.groupProduct v) (σ.groupProduct w) := by
  have h := σ.foldl_bchProduct_left (σ.groupProduct v) 0 w
  rw [σ.bchProduct_zero_right' (by omega)] at h
  rw [groupProduct, List.foldl_append]
  exact h

theorem groupProduct_singleton (a : 𝔤) : σ.groupProduct [a] = a :=
  σ.bchProduct_zero_left' (by omega) a

theorem eq_neg_of_bchProduct_eq_zero {x y : 𝔤} (h : bchProduct σ.step x y = 0) : y = -x := by
  refine σ.bchProduct_left_cancel (g := x) (by omega) ?_
  rw [h, σ.bchProduct_neg_right (by omega)]

theorem neg_bchProduct (a b : 𝔤) :
    -bchProduct σ.step a b = bchProduct σ.step (-b) (-a) := by
  refine (σ.eq_neg_of_bchProduct_eq_zero h2 ?_).symm
  rw [σ.bchProduct_assoc, ← σ.bchProduct_assoc b, σ.bchProduct_neg_right (by omega),
    σ.bchProduct_zero_left' (by omega), σ.bchProduct_neg_right (by omega)]

theorem groupProduct_reverse_neg (v : List 𝔤) :
    σ.groupProduct (v.map Neg.neg).reverse = -σ.groupProduct v := by
  induction v with
  | nil => simp [groupProduct]
  | cons a t ih =>
    rw [List.map_cons, List.reverse_cons, σ.groupProduct_append h2, ih,
      σ.groupProduct_singleton h2, show a :: t = [a] ++ t from rfl, σ.groupProduct_append h2,
      σ.groupProduct_singleton h2, σ.neg_bchProduct h2]

theorem mem_layerOneProducts_of_mem {v : 𝔤} (hv : v ∈ σ.layer 1) : v ∈ σ.layerOneProducts :=
  ⟨[v], by simpa using hv, σ.groupProduct_singleton h2 v⟩

theorem bchProduct_mem_layerOneProducts {x y : 𝔤} (hx : x ∈ σ.layerOneProducts)
    (hy : y ∈ σ.layerOneProducts) : bchProduct σ.step x y ∈ σ.layerOneProducts := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  refine ⟨v ++ w, fun z hz => ?_, σ.groupProduct_append h2 v w⟩
  rcases List.mem_append.1 hz with h | h
  · exact hv z h
  · exact hw z h

theorem neg_mem_layerOneProducts {x : 𝔤} (hx : x ∈ σ.layerOneProducts) :
    -x ∈ σ.layerOneProducts := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨(v.map Neg.neg).reverse, fun z hz => ?_, σ.groupProduct_reverse_neg h2 v⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
  exact neg_mem (hv w hw)

theorem dilation_mem_layerOneProducts (r : ℝ) {x : 𝔤} (hx : x ∈ σ.layerOneProducts) :
    σ.dilation r x ∈ σ.layerOneProducts := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨v.map (σ.dilation r), fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    rw [σ.dilation_of_mem_layer_one (by omega) r (hv w hw)]
    exact Submodule.smul_mem _ r (hv w hw)
  · show (v.map (σ.dilation r)).foldl (bchProduct σ.step) 0 =
      σ.dilation r (v.foldl (bchProduct σ.step) 0)
    rw [← σ.foldl_dilation, map_zero]

theorem groupCommutator_mem_layerOneProducts {x y : 𝔤} (hx : x ∈ σ.layerOneProducts)
    (hy : y ∈ σ.layerOneProducts) : σ.groupCommutator x y ∈ σ.layerOneProducts :=
  σ.bchProduct_mem_layerOneProducts h2 (σ.bchProduct_mem_layerOneProducts h2
    (σ.bchProduct_mem_layerOneProducts h2 hx hy) (σ.neg_mem_layerOneProducts h2 hx))
    (σ.neg_mem_layerOneProducts h2 hy)

theorem iteratedGroupCommutator_mem_layerOneProducts :
    ∀ l : List 𝔤, (∀ x ∈ l, x ∈ σ.layer 1) → σ.iteratedGroupCommutator l ∈ σ.layerOneProducts
  | [], _ => σ.zero_mem_layerOneProducts
  | [a], h => σ.mem_layerOneProducts_of_mem h2 (h a (by simp))
  | a :: b :: l, h => σ.groupCommutator_mem_layerOneProducts h2
    (σ.mem_layerOneProducts_of_mem h2 (h a (by simp)))
    (iteratedGroupCommutator_mem_layerOneProducts (b :: l)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem exists_layerOneProducts_sub_mem {j : ℕ} (hj : 1 ≤ j) {x : 𝔤}
    (hx : x ∈ σ.gradedPiece j) : ∃ g ∈ σ.layerOneProducts, g ∈ σ.lowerCentralPiece j ∧
      x - g ∈ σ.lowerCentralPiece (j + 1) := by
  by_cases hjs : j ≤ σ.step
  swap
  · refine ⟨0, σ.zero_mem_layerOneProducts, zero_mem _, ?_⟩
    rw [σ.eq_zero_of_mem_gradedPiece (by omega) hx, sub_zero]
    exact zero_mem _
  rw [σ.gradedPiece_of ⟨hj, hjs⟩] at hx
  have hspan := σ.layer_le_span_rightNormedBracket j hj hjs hx
  clear hx
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, ⟨hl, hl1⟩, rfl⟩ := hz
    have hne : l ≠ [] := by rintro rfl; simp at hl; omega
    have hsub := σ.iteratedGroupCommutator_sub_mem h2 l hne
    have hR := σ.rightNormedBracket_mem_lowerCentralPiece 1 l
      (fun z _ => σ.mem_lowerCentralPiece_of_le_one le_rfl z)
    rw [mul_one, hl] at hR
    rw [hl] at hsub
    refine ⟨σ.iteratedGroupCommutator l, σ.iteratedGroupCommutator_mem_layerOneProducts h2 l hl1,
      ?_, ?_⟩
    · have := add_mem (σ.lowerCentralPiece_antitone (Nat.le_succ _) hsub) hR
      rwa [sub_add_cancel] at this
    · rw [← neg_sub]; exact neg_mem hsub
  | zero => exact ⟨0, σ.zero_mem_layerOneProducts, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, hgj, hag⟩ := ha
    obtain ⟨g', hg', hgj', hbg⟩ := hb
    have hprod := σ.bchProduct_sub_add_mem h2 hgj hgj'
    refine ⟨bchProduct σ.step g g', σ.bchProduct_mem_layerOneProducts h2 hg hg', ?_, ?_⟩
    · have := add_mem (σ.lowerCentralPiece_antitone (by omega) hprod) (add_mem hgj hgj')
      rwa [sub_add_cancel] at this
    · have e : a + b - bchProduct σ.step g g' =
          (a - g) + (b - g') - (bchProduct σ.step g g' - (g + g')) := by abel
      rw [e]
      exact sub_mem (add_mem hag hbg) (σ.lowerCentralPiece_antitone (by omega) hprod)
  | smul c a _ ha =>
    obtain ⟨g, hg, hgj, hag⟩ := ha
    set r : ℝ := |c| ^ ((j : ℝ)⁻¹) with hr
    have hrj : r ^ j = |c| := Real.rpow_inv_natCast_pow (abs_nonneg c) (by omega)
    have hδ := σ.dilation_sub_smul_mem r hgj
    rw [hrj] at hδ
    have hδj : σ.dilation r g ∈ σ.lowerCentralPiece j := by
      have := add_mem (σ.lowerCentralPiece_antitone (Nat.le_succ _) hδ)
        (Submodule.smul_mem _ |c| hgj)
      rwa [sub_add_cancel] at this
    rcases le_or_gt 0 c with hc | hc
    · refine ⟨σ.dilation r g, σ.dilation_mem_layerOneProducts h2 r hg, hδj, ?_⟩
      have e : c • a - σ.dilation r g = c • (a - g) - (σ.dilation r g - |c| • g) := by
        rw [abs_of_nonneg hc, smul_sub]; abel
      rw [e]
      exact sub_mem (Submodule.smul_mem _ c hag) hδ
    · refine ⟨-σ.dilation r g, σ.neg_mem_layerOneProducts h2
        (σ.dilation_mem_layerOneProducts h2 r hg), neg_mem hδj, ?_⟩
      have e : c • a - -σ.dilation r g = c • (a - g) + (σ.dilation r g - |c| • g) := by
        rw [abs_of_neg hc, smul_sub, neg_smul]; abel
      rw [e]
      exact add_mem (Submodule.smul_mem _ c hag) hδ

theorem mem_layerOneProducts_of_mem_lowerCentralPiece :
    ∀ m j : ℕ, σ.step + 1 = j + m → 1 ≤ j → ∀ y ∈ σ.lowerCentralPiece j,
      y ∈ σ.layerOneProducts
  | 0, j, hm, _, y, hy => by
    rw [show j = σ.step + 1 by omega, σ.lowerCentralPiece_step_succ,
      Submodule.mem_bot] at hy
    rw [hy]
    exact σ.zero_mem_layerOneProducts
  | m + 1, j, hm, hj, y, hy => by
    rw [σ.lowerCentralPiece_eq_sup j] at hy
    obtain ⟨x, hx, y', hy', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨g, hg, hgj, hxg⟩ := σ.exists_layerOneProducts_sub_mem h2 hj hx
    have hyj : x + y' ∈ σ.lowerCentralPiece j :=
      add_mem (σ.gradedPiece_le_lowerCentralPiece le_rfl hx)
        (σ.lowerCentralPiece_antitone (Nat.le_succ j) hy')
    have hprod := σ.bchProduct_sub_add_mem h2 (neg_mem hgj) hyj
    have hr : bchProduct σ.step (-g) (x + y') ∈ σ.lowerCentralPiece (j + 1) := by
      have e : bchProduct σ.step (-g) (x + y') =
          (bchProduct σ.step (-g) (x + y') - (-g + (x + y'))) + (x - g) + y' := by abel
      rw [e]
      exact add_mem (add_mem (σ.lowerCentralPiece_antitone (by omega) hprod) hxg) hy'
    have hrp := mem_layerOneProducts_of_mem_lowerCentralPiece m (j + 1) (by omega) (by omega)
      _ hr
    have key : bchProduct σ.step g (bchProduct σ.step (-g) (x + y')) = x + y' := by
      rw [← σ.bchProduct_assoc, σ.bchProduct_neg_right (by omega),
        σ.bchProduct_zero_left' (by omega)]
    rw [← key]
    exact σ.bchProduct_mem_layerOneProducts h2 hg hrp

theorem mem_layerOneProducts (y : 𝔤) : y ∈ σ.layerOneProducts :=
  σ.mem_layerOneProducts_of_mem_lowerCentralPiece h2 σ.step 1 (by omega) le_rfl y
    (σ.mem_lowerCentralPiece_of_le_one le_rfl y)

end Stratification

end B0206.Base
