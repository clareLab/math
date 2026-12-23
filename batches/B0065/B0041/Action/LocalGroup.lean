module

public import B0041.Action.LatticePath
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

namespace B0041

open Finset Module

variable {d : ℕ}

section Red

variable {ι : Type*} [Fintype ι] (v : ι → Fin d → ℤ) (c : (Fin d → ℚ) →ₗ[ℚ] ι → ℚ)

def red (w : Fin d → ℤ) : Fin d → ℤ := w - ∑ j, ⌊c (toQ w) j⌋ • v j

theorem eq_red_add (w : Fin d → ℤ) : w = red v c w + ∑ j, ⌊c (toQ w) j⌋ • v j := by
  rw [red, sub_add_cancel]

theorem c_comb (hself : ∀ j, c (toQ (v j)) j = 1) (hne : ∀ i j, i ≠ j → c (toQ (v j)) i = 0)
    (w : Fin d → ℤ) (m : ι → ℤ) (i : ι) :
    c (toQ (w + ∑ j, m j • v j)) i = c (toQ w) i + m i := by
  rw [map_add, map_add, Pi.add_apply, map_sum, map_sum, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [toQ_zsmul, map_smul, Pi.smul_apply, hself, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [toQ_zsmul, map_smul, Pi.smul_apply, hne i j (Ne.symm hj), smul_zero]
  · intro h
    exact absurd (mem_univ i) h

theorem red_add_comb (hself : ∀ j, c (toQ (v j)) j = 1)
    (hne : ∀ i j, i ≠ j → c (toQ (v j)) i = 0) (w : Fin d → ℤ) (m : ι → ℤ) :
    red v c (w + ∑ j, m j • v j) = red v c w := by
  unfold red
  have : ∀ j, ⌊c (toQ (w + ∑ j, m j • v j)) j⌋ = ⌊c (toQ w) j⌋ + m j := by
    intro j
    rw [c_comb v c hself hne, Int.floor_add_intCast]
  simp only [this, add_smul, Finset.sum_add_distrib]
  abel

theorem toQ_red (w : Fin d → ℤ) (hsum : ∑ j, c (toQ w) j • toQ (v j) = toQ w) :
    toQ (red v c w) = ∑ j, Int.fract (c (toQ w) j) • toQ (v j) := by
  unfold red
  rw [map_sub, map_sum]
  calc toQ w - ∑ j, toQ (⌊c (toQ w) j⌋ • v j)
      = (∑ j, c (toQ w) j • toQ (v j)) - ∑ j, toQ (⌊c (toQ w) j⌋ • v j) := by rw [hsum]
    _ = ∑ j, Int.fract (c (toQ w) j) • toQ (v j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toQ_zsmul, ← sub_smul, Int.self_sub_floor]

theorem nrm_red_le {ρ : ℕ} (hv : ∀ j, nrm (v j) ≤ ρ) (w : Fin d → ℤ)
    (hsum : ∑ j, c (toQ w) j • toQ (v j) = toQ w) :
    nrm (red v c w) ≤ Fintype.card ι * ρ := by
  rw [nrm_le_iff]
  intro t
  apply natAbs_le_of_abs_le
  have e := congrFun (toQ_red v c w hsum) t
  rw [toQ_apply, Finset.sum_apply] at e
  rw [e]
  calc |∑ j, (Int.fract (c (toQ w) j) • toQ (v j)) t|
      ≤ ∑ j, |(Int.fract (c (toQ w) j) • toQ (v j)) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, (ρ : ℚ) := Finset.sum_le_sum fun j _ => by
        rw [Pi.smul_apply, toQ_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (Int.fract_nonneg _)]
        have h1 := (abs_le_nrm (v j) t).trans (by exact_mod_cast hv j : ((nrm (v j) : ℕ) : ℚ) ≤ ρ)
        have h2 := (Int.fract_lt_one (c (toQ w) j)).le
        have h3 := Int.fract_nonneg (c (toQ w) j)
        calc Int.fract (c (toQ w) j) * |(v j t : ℚ)| ≤ 1 * ρ :=
              mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
          _ = ρ := one_mul _
    _ = ((Fintype.card ι * ρ : ℕ) : ℚ) := by simp

end Red

theorem exists_frame (T : Set (Fin d → ℤ)) (hT : T.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin d → ℤ) (c : (Fin d → ℚ) →ₗ[ℚ] ι → ℚ),
      (∀ j, v j ∈ T) ∧ (∀ j, c (toQ (v j)) j = 1) ∧ (∀ i j, i ≠ j → c (toQ (v j)) i = 0) ∧
      (∀ x ∈ Submodule.span ℚ (toQ '' T), ∑ j, c x j • toQ (v j) = x) ∧
      Fintype.card ι ≤ d := by
  classical
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℚ (toQ '' T)
  have hbfin : b.Finite := (hT.image _).subset hbt
  let _ : Fintype b := hbfin.fintype
  have hpre : ∀ j : b, ∃ w ∈ T, toQ w = j.1 := fun j => hbt j.2
  choose v hvT hv using hpre
  let W := Submodule.span ℚ (Set.range ((↑) : b → Fin d → ℚ))
  have hW : W = Submodule.span ℚ (toQ '' T) := by
    show Submodule.span ℚ (Set.range ((↑) : b → Fin d → ℚ)) = _
    rw [Subtype.range_coe, hspan]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have hgx : ∀ (x : Fin d → ℚ) (hx : x ∈ W), g x = ⟨x, hx⟩ := fun x hx =>
    LinearMap.congr_fun hg ⟨x, hx⟩
  have hBj : ∀ j : b, g (toQ (v j)) = Basis.span hli j := by
    intro j
    rw [hv j, Basis.span_apply]
    exact hgx _ _
  refine ⟨b, inferInstance, v, Finsupp.lcoeFun ∘ₗ (Basis.span hli).repr.toLinearMap ∘ₗ g, hvT,
    ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hBj, Basis.repr_self,
      Finsupp.lcoeFun_apply, Finsupp.single_eq_same]
  · intro i j hij
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hBj, Basis.repr_self,
      Finsupp.lcoeFun_apply]
    exact Finsupp.single_eq_of_ne hij
  · intro x hx
    rw [← hW] at hx
    have e := congrArg Subtype.val ((Basis.span hli).sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hgx x hx,
      Finsupp.lcoeFun_apply]
    conv_rhs => rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Basis.span_apply, hv j]
  · have := hli.fintype_card_le_finrank
    rwa [Module.finrank_fin_fun] at this

theorem mem_of_mem_closure_inter_ball (ρ : ℕ) (S : Set (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, nrm (a - b) ≤ (2 * d + 1) * ρ → a - b ∈ S) (w : Fin d → ℤ)
    (hw : w ∈ AddSubgroup.closure (S ∩ {v | nrm v ≤ ρ})) (hn : nrm w ≤ (d + 1) * ρ) : w ∈ S := by
  classical
  set T := S ∩ {v | nrm v ≤ ρ} with hTdef
  have hTfin : T.Finite :=
    (box ρ : Finset (Fin d → ℤ)).finite_toSet.subset fun v hv => mem_coe.2 (mem_box.2 hv.2)
  obtain ⟨ι, _, v, c, hvT, hself, hne, hsum, hcard⟩ := exists_frame T hTfin
  set V := Submodule.span ℚ (toQ '' T) with hVdef
  have hρ : ρ ≤ (2 * d + 1) * ρ := Nat.le_mul_of_pos_left ρ (by omega)
  have hvn : ∀ j, nrm (v j) ≤ ρ := fun j => (hvT j).2
  have hneg : ∀ g ∈ T, -g ∈ S := by
    intro g hg
    have := hS 0 h0 g hg.1 (by rw [zero_sub, nrm_neg]; exact hg.2.trans hρ)
    rwa [zero_sub] at this
  have hTV : ∀ g ∈ T, toQ g ∈ V := fun g hg => Submodule.subset_span ⟨g, hg, rfl⟩
  have hredV : ∀ x, toQ x ∈ V → toQ (red v c x) ∈ V := by
    intro x hx
    unfold red
    rw [map_sub, map_sum]
    exact V.sub_mem hx (V.sum_mem fun j _ => by
      rw [toQ_zsmul]
      exact V.smul_mem _ (hTV _ (hvT j)))
  have hstep : ∀ (n : ι → ℤ) (x : Fin d → ℤ) (j : ι), x ∈ S →
      nrm (x + Int.sign (n j) • v j) ≤ (2 * d + 1) * ρ → x + Int.sign (n j) • v j ∈ S := by
    intro n x j hx hxn
    rcases Int.sign_trichotomy (n j) with h | h | h
    · rw [h, one_smul] at hxn ⊢
      have := hS x hx (-v j) (hneg _ (hvT j)) (by rwa [sub_neg_eq_add])
      rwa [sub_neg_eq_add] at this
    · rw [h, zero_smul, add_zero]
      exact hx
    · rw [h, neg_smul, one_smul, ← sub_eq_add_neg] at hxn ⊢
      exact hS x hx (v j) (hvT j).1 hxn
  have hcardρ : (Fintype.card ι + 1) * ρ + Fintype.card ι * ρ ≤ (2 * d + 1) * ρ := by
    calc (Fintype.card ι + 1) * ρ + Fintype.card ι * ρ = (2 * Fintype.card ι + 1) * ρ := by ring
      _ ≤ (2 * d + 1) * ρ := Nat.mul_le_mul_right _ (by omega)
  have key : ∀ g y, g ∈ S → nrm g ≤ ρ → -g ∈ S → toQ g ∈ V → toQ y ∈ V → red v c y ∈ S →
      toQ (g + y) ∈ V ∧ red v c (g + y) ∈ S := by
    intro g y hgS hgn hgneg hgV hyV hyS
    refine ⟨by rw [map_add]; exact V.add_mem hgV hyV, ?_⟩
    set a := red v c y + g with hadef
    have ha : g + y = a + ∑ j, ⌊c (toQ y) j⌋ • v j := by
      conv_lhs => rw [eq_red_add v c y]
      rw [hadef]
      abel
    have hred : red v c (g + y) = red v c a := by rw [ha, red_add_comb v c hself hne]
    have hyred := nrm_red_le v c hvn y (hsum _ hyV)
    have haV : toQ a ∈ V := by
      rw [hadef, map_add]
      exact V.add_mem (hredV y hyV) hgV
    have han : nrm a ≤ (Fintype.card ι + 1) * ρ := by
      calc nrm a ≤ nrm (red v c y) + nrm g := nrm_add_le _ _
        _ ≤ Fintype.card ι * ρ + ρ := Nat.add_le_add hyred hgn
        _ = (Fintype.card ι + 1) * ρ := by ring
    have haS : a ∈ S := by
      have := hS (red v c y) hyS (-g) hgneg (by
        rw [sub_neg_eq_add]
        exact han.trans (Nat.mul_le_mul_right _ (by omega)))
      rwa [sub_neg_eq_add] at this
    rw [hred]
    have hra : red v c a = a + ∑ j, (-⌊c (toQ a) j⌋) • v j := by
      unfold red
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [neg_smul]
    rw [hra]
    apply mem_of_steps (· ∈ S) a v (fun j => -⌊c (toQ a) j⌋) hvn _ haS (hstep _)
    rw [← hra]
    have hran := nrm_red_le v c hvn a (hsum _ haV)
    calc max (nrm a) (nrm (red v c a)) + Fintype.card ι * ρ
        ≤ (Fintype.card ι + 1) * ρ + Fintype.card ι * ρ := by
          exact Nat.add_le_add_right (max_le han (hran.trans (Nat.mul_le_mul_right _ (by omega)))) _
      _ ≤ (2 * d + 1) * ρ := hcardρ
  have hclos : ∀ x ∈ AddSubgroup.closure T, toQ x ∈ V ∧ red v c x ∈ S := by
    intro x hx
    induction hx using AddSubgroup.closure_induction_left
    · refine ⟨by rw [map_zero]; exact V.zero_mem, ?_⟩
      have : red v c 0 = 0 := by simp [red]
      rw [this]
      exact h0
    next g hg y _ ih =>
      exact key g y hg.1 hg.2 (hneg g hg) (hTV g hg) ih.1 ih.2
    next g hg y _ ih =>
      have hgS : -g ∈ S := hneg g hg
      have hgg : - -g ∈ S := by rw [neg_neg]; exact hg.1
      exact key (-g) y hgS (by rw [nrm_neg]; exact hg.2) hgg
        (by rw [map_neg]; exact V.neg_mem (hTV g hg)) ih.1 ih.2
  obtain ⟨hwV, hwS⟩ := hclos w hw
  have hwred := nrm_red_le v c hvn w (hsum _ hwV)
  rw [eq_red_add v c w]
  apply mem_of_steps (· ∈ S) (red v c w) v (fun j => ⌊c (toQ w) j⌋) hvn _ hwS (hstep _)
  rw [← eq_red_add v c w]
  calc max (nrm (red v c w)) (nrm w) + Fintype.card ι * ρ
      ≤ (d + 1) * ρ + d * ρ := by
        exact Nat.add_le_add (max_le (hwred.trans (Nat.mul_le_mul_right _ (by omega))) hn)
          (Nat.mul_le_mul_right _ hcard)
    _ = (2 * d + 1) * ρ := by ring

end B0041
