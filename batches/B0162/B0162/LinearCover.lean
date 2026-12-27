module

public import B0162.AlgebraicNormalForm
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0162

open Finset

variable {n : ℕ}

noncomputable def sumsetComplement (C : Finset (Fin n → ZMod 2))
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  open Classical in univ.filter fun x => ∀ c ∈ C, x - c ∉ U

theorem mem_sumsetComplement {C : Finset (Fin n → ZMod 2)}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2} :
    x ∈ sumsetComplement C U ↔ ∀ c ∈ C, x - c ∉ U := by
  simp [sumsetComplement]

theorem sumsetComplement_eq_empty_iff {C : Finset (Fin n → ZMod 2)}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    sumsetComplement C U = ∅ ↔ ∀ x, ∃ c ∈ C, x - c ∈ U := by
  simp only [eq_empty_iff_forall_notMem, mem_sumsetComplement]
  push Not
  rfl

theorem card_sumsetComplement_bot (C : Finset (Fin n → ZMod 2)) :
    (sumsetComplement C ⊥).card = 2 ^ n - C.card := by
  have : sumsetComplement C ⊥ = univ \ C := by
    ext x
    simp only [mem_sumsetComplement, Submodule.mem_bot, sub_eq_zero, mem_sdiff, mem_univ,
      true_and]
    exact ⟨fun h hx => h x hx rfl, fun h c hc hxc => h (hxc ▸ hc)⟩
  rw [this, card_sdiff_of_subset (subset_univ C), card_univ_fun]

theorem card_sumsetComplement_sup_le (C : Finset (Fin n → ZMod 2))
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    (sumsetComplement C (U ⊔ Submodule.span (ZMod 2) {v})).card ≤
      ((sumsetComplement C U).filter fun x => x + v ∈ sumsetComplement C U).card := by
  refine card_le_card fun x hx => ?_
  rw [mem_sumsetComplement] at hx
  rw [mem_filter, mem_sumsetComplement, mem_sumsetComplement]
  refine ⟨fun c hc h => hx c hc (Submodule.mem_sup_left h), fun c hc h => hx c hc ?_⟩
  have e : x - c = x + v - c + v := by
    rw [add_sub_right_comm, add_assoc, vec_add_self, add_zero]
  rw [e]
  exact add_mem (Submodule.mem_sup_left h)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))

theorem sum_card_filter_add_mem (D : Finset (Fin n → ZMod 2)) :
    ∑ v, (D.filter fun x => x + v ∈ D).card = D.card * D.card := by
  classical
  simp only [card_filter]
  rw [Finset.sum_comm]
  have hx : ∀ x, ∑ v, (if x + v ∈ D then 1 else 0) = D.card := fun x => by
    rw [Fintype.sum_equiv (Equiv.addLeft x) (fun v => if x + v ∈ D then 1 else 0)
      (fun w => if w ∈ D then 1 else 0) fun v => rfl, ← card_filter]
    congr 1
    ext w
    simp
  rw [Finset.sum_congr rfl fun x _ => hx x, sum_const, smul_eq_mul]

theorem exists_card_filter_add_mem_le (D : Finset (Fin n → ZMod 2)) :
    ∃ v, (D.filter fun x => x + v ∈ D).card * 2 ^ n ≤ D.card * D.card := by
  by_contra h
  push Not at h
  have := Finset.sum_lt_sum_of_nonempty univ_nonempty fun v (_ : v ∈ univ) => h v
  rw [sum_const, ← sum_mul, sum_card_filter_add_mem, card_univ_fun, smul_eq_mul,
    mul_comm] at this
  exact lt_irrefl _ this

theorem exists_submodule_card_sumsetComplement_le (C : Finset (Fin n → ZMod 2)) (t : ℕ) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) U ≤ t ∧
      ((sumsetComplement C U).card : ℝ) / 2 ^ n ≤
        (((sumsetComplement C ⊥).card : ℝ) / 2 ^ n) ^ (2 ^ t) := by
  induction t with
  | zero => exact ⟨⊥, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨U, hU, hq⟩ := ih
    obtain ⟨v, hv⟩ := exists_card_filter_add_mem_le (sumsetComplement C U)
    refine ⟨U ⊔ Submodule.span (ZMod 2) {v}, ?_, ?_⟩
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank U (Submodule.span (ZMod 2) {v})
      have h2 := finrank_span_finset_le_card (R := ZMod 2) ({v} : Finset (Fin n → ZMod 2))
      rw [coe_singleton, card_singleton] at h2
      change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 at h2
      omega
    · have h1 := card_sumsetComplement_sup_le C U v
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have h3 : ((sumsetComplement C (U ⊔ Submodule.span (ZMod 2) {v})).card : ℝ) * 2 ^ n ≤
          (sumsetComplement C U).card * (sumsetComplement C U).card := by
        exact_mod_cast (Nat.mul_le_mul_right _ h1).trans hv
      have h4 : ((sumsetComplement C (U ⊔ Submodule.span (ZMod 2) {v})).card : ℝ) / 2 ^ n ≤
          (((sumsetComplement C U).card : ℝ) / 2 ^ n) ^ 2 := by
        have h5 : ((sumsetComplement C (U ⊔ Submodule.span (ZMod 2) {v})).card : ℝ) ≤
            (sumsetComplement C U).card * (sumsetComplement C U).card / 2 ^ n := by
          rw [le_div_iff₀ hpos]
          exact h3
        calc ((sumsetComplement C (U ⊔ Submodule.span (ZMod 2) {v})).card : ℝ) / 2 ^ n ≤
            (sumsetComplement C U).card * (sumsetComplement C U).card / 2 ^ n / 2 ^ n := by
              gcongr
          _ = (((sumsetComplement C U).card : ℝ) / 2 ^ n) ^ 2 := by ring
      refine h4.trans ?_
      rw [show (2 : ℕ) ^ (t + 1) = 2 ^ t * 2 from pow_succ 2 t, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq 2

theorem translate_mem {J : Type*} [DecidableEq J] {d : ℕ} (w : J → ZMod 2)
    {g : (J → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller J d) :
    (fun x => g (x + w)) ∈ reedMuller J d := by
  refine comp_mem (fun x => x + w) (fun j => ?_) hg
  have : (fun x : J → ZMod 2 => (x + w) j) = (fun x => x j) + fun _ => w j := by
    funext x
    simp
  rw [this]
  exact add_mem (coordinate_mem j) (const_mem 1 (w j))

theorem two_pow_le_mul_card_sumsetComplement {m d k : ℕ}
    (P : Fin m → (Fin n → ZMod 2) → ZMod 2) (hP : ∀ i, P i ∈ reedMuller (Fin n) d)
    (C : Finset (Fin n → ZMod 2)) (hC : ∀ x, x ∈ C ↔ ∀ i, P i x = 0)
    (B : (Fin k → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2) {x₀ : Fin n → ZMod 2}
    (hx₀ : x₀ ∈ sumsetComplement C (LinearMap.range B)) :
    2 ^ n ≤ 2 ^ (d * reedMullerDim k d * reedMullerDim k d) *
      (sumsetComplement C (LinearMap.range B)).card := by
  classical
  set Q : Fin m → (Fin k → ZMod 2) → ZMod 2 := fun i z => P i (x₀ + B z) with hQdef
  have hQ : ∀ i, Q i ∈ reedMuller (Fin k) d := fun i => affine_comp_mem B x₀ (hP i)
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range Q)
  have : Fintype b := (Set.Finite.subset (Set.finite_range Q) hb).fintype
  have hbcard : Fintype.card b ≤ reedMullerDim k d := by
    have e := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan] at e
    rw [← e]
    have hle : Submodule.span (ZMod 2) (Set.range Q) ≤ reedMuller (Fin k) d :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hQ i)
    exact (Submodule.finrank_mono hle).trans (by simpa using finrank_reedMuller_le (J := Fin k) d)
  have hidx : ∀ q : b, ∃ i, Q i = q.1 := fun q => hb q.2
  let a : b → Fin m := fun q => (hidx q).choose
  have ha : ∀ q : b, Q (a q) = q.1 := fun q => (hidx q).choose_spec
  let T := {U : Finset (Fin k) // U.card ≤ d}
  let factor : b × T → (Fin n → ZMod 2) → ZMod 2 := fun p x =>
    1 + P (a p.1) (x + B (indicatorVector p.2.1)) + P (a p.1) (x₀ + B (indicatorVector p.2.1))
  let h : (Fin n → ZMod 2) → ZMod 2 := ∏ p, factor p
  have hfac : ∀ p, factor p ∈ reedMuller (Fin n) d := fun p =>
    add_mem (add_mem (const_mem d 1) (translate_mem (B (indicatorVector p.2.1)) (hP (a p.1))))
      (const_mem d (P (a p.1) (x₀ + B (indicatorVector p.2.1))))
  have hh : h ∈ reedMuller (Fin n) (d * (univ : Finset (b × T)).card) :=
    prod_mem univ fun p _ => hfac p
  have hcard : (univ : Finset (b × T)).card ≤ reedMullerDim k d * reedMullerDim k d := by
    rw [card_univ, Fintype.card_prod]
    have : Fintype.card T = reedMullerDim k d := by
      simpa using card_finset_card_le (J := Fin k) d
    rw [this]
    exact Nat.mul_le_mul_right _ hbcard
  have hval : ∀ x, h x = 1 ↔ ∀ p, factor p x = 1 := fun x => by
    change (∏ p, factor p) x = 1 ↔ _
    rw [Finset.prod_apply]
    exact (monomialFunction_eq_one_iff univ fun p => factor p x).trans (by simp)
  have hx₀1 : h x₀ = 1 := (hval x₀).2 fun p => by
    change 1 + _ + _ = 1
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsub : (univ.filter fun x => h x = 1) ⊆ sumsetComplement C (LinearMap.range B) := by
    intro x hx
    have hx' := (hval x).1 (mem_filter.1 hx).2
    have heq : ∀ q : b, ∀ z, P (a q) (x + B z) = P (a q) (x₀ + B z) := by
      intro q
      have hG : (fun z => P (a q) (x + B z) + P (a q) (x₀ + B z)) = 0 := by
        refine eq_zero_of_mem_reedMuller_of_vanishes
          (add_mem (affine_comp_mem B x (hP _)) (affine_comp_mem B x₀ (hP _))) fun U hU => ?_
        have h1 : factor (q, ⟨U, hU⟩) x = 1 := hx' _
        change 1 + _ + _ = 1 at h1
        rw [add_assoc, add_eq_left] at h1
        exact h1
      intro z
      exact zmod_two_eq_of_add_eq_zero (congrFun hG z)
    rw [mem_sumsetComplement]
    intro c hc hxc
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hxc
    have hcz : c = x + B (-w) := by
      rw [map_neg, hw]
      abel
    have hz : ∀ q : b, q.1 (-w) = 0 := by
      intro q
      rw [← ha q, hQdef]
      change P (a q) (x₀ + B (-w)) = 0
      rw [← heq q, ← hcz]
      exact (hC c).1 hc (a q)
    have hall : ∀ i, Q i (-w) = 0 := by
      intro i
      have hmem : Q i ∈ Submodule.span (ZMod 2) b := by
        rw [hspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hle : Submodule.span (ZMod 2) b ≤
          LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k → ZMod 2 => ZMod 2)
            (-w)) := by
        refine Submodule.span_le.2 fun q hq => ?_
        exact hz ⟨q, hq⟩
      exact hle hmem
    have hmemC : x₀ + B (-w) ∈ C := (hC _).2 hall
    refine (mem_sumsetComplement.1 hx₀) _ hmemC ?_
    rw [sub_add_cancel_left, ← map_neg]
    exact LinearMap.mem_range_self B _
  have hne : h ≠ 0 := fun h0 => by
    have := congrFun h0 x₀
    rw [hx₀1] at this
    exact one_ne_zero this
  calc 2 ^ n ≤ 2 ^ (d * (univ : Finset (b × T)).card) * (univ.filter fun x => h x = 1).card :=
        two_pow_le_mul_card hh hne
    _ ≤ 2 ^ (d * reedMullerDim k d * reedMullerDim k d) *
        (sumsetComplement C (LinearMap.range B)).card := by
      refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ?_) (card_le_card hsub)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hcard

theorem exists_linearMap_range_eq (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ B : (Fin (Module.finrank (ZMod 2) U) → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2,
      LinearMap.range B = U := by
  refine ⟨U.subtype ∘ₗ (Module.finBasis (ZMod 2) U).equivFun.symm.toLinearMap, ?_⟩
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

theorem reedMullerDim_mono {t t' : ℕ} (d : ℕ) (h : t ≤ t') :
    reedMullerDim t d ≤ reedMullerDim t' d := by
  unfold reedMullerDim
  calc ∑ j ∈ range (min t d + 1), t.choose j ≤ ∑ j ∈ range (min t d + 1), t'.choose j :=
        sum_le_sum fun j _ => Nat.choose_le_choose j h
    _ ≤ ∑ j ∈ range (min t' d + 1), t'.choose j :=
        sum_le_sum_of_subset fun j hj => by simp only [mem_range] at hj ⊢; omega

theorem exists_cover_of_lt {m d : ℕ} (P : Fin m → (Fin n → ZMod 2) → ZMod 2)
    (hP : ∀ i, P i ∈ reedMuller (Fin n) d) (C : Finset (Fin n → ZMod 2))
    (hC : ∀ x, x ∈ C ↔ ∀ i, P i x = 0) (t : ℕ)
    (ht : Real.log 2 * d * (reedMullerDim t d : ℝ) ^ 2 <
      (2 : ℝ) ^ t * ((C.card : ℝ) / 2 ^ n)) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) U ≤ t ∧
      ∀ x, ∃ c ∈ C, x - c ∈ U := by
  obtain ⟨U, hU, hq⟩ := exists_submodule_card_sumsetComplement_le C t
  refine ⟨U, hU, sumsetComplement_eq_empty_iff.1 ?_⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨B, hB⟩ := exists_linearMap_range_eq U
  have key := two_pow_le_mul_card_sumsetComplement P hP C hC B (hB ▸ hx₀)
  rw [hB] at key
  set R := reedMullerDim t d
  have hR : reedMullerDim (Module.finrank (ZMod 2) U) d ≤ R := reedMullerDim_mono d hU
  have key' : (2 : ℝ) ^ n ≤ 2 ^ (d * R * R) * (sumsetComplement C U).card := by
    have : 2 ^ n ≤ 2 ^ (d * R * R) * (sumsetComplement C U).card :=
      key.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hR)))
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  set p : ℝ := (C.card : ℝ) / 2 ^ n
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast (card_le_univ C).trans_eq (by simp)
  have hq0 : ((sumsetComplement C ⊥).card : ℝ) / 2 ^ n = 1 - p := by
      rw [card_sumsetComplement_bot, Nat.cast_sub ((card_le_univ C).trans_eq (by simp)),
      Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self hpos.ne']
  rw [hq0] at hq
  have hexp : (1 - p) ^ (2 ^ t) ≤ Real.exp (-(2 ^ t * p)) := by
    rw [show -(2 ^ t * p) = (2 ^ t : ℕ) * (-p) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  have h1 : (1 : ℝ) ≤ 2 ^ (d * R * R) * Real.exp (-(2 ^ t * p)) := by
    have h2 : ((sumsetComplement C U).card : ℝ) ≤ 2 ^ n * Real.exp (-(2 ^ t * p)) := by
      have := hq.trans hexp
      rwa [div_le_iff₀ hpos, mul_comm] at this
    have h3 : (2 : ℝ) ^ n * 1 ≤ 2 ^ n * (2 ^ (d * R * R) * Real.exp (-(2 ^ t * p))) :=
      calc (2 : ℝ) ^ n * 1 = 2 ^ n := mul_one _
        _ ≤ 2 ^ (d * R * R) * (sumsetComplement C U).card := key'
        _ ≤ 2 ^ (d * R * R) * (2 ^ n * Real.exp (-(2 ^ t * p))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ n * (2 ^ (d * R * R) * Real.exp (-(2 ^ t * p))) := by ring
    exact le_of_mul_le_mul_left h3 hpos
  have h4 : (2 : ℝ) ^ (d * R * R) = Real.exp (Real.log 2 * (d * R * R : ℕ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  rw [h4, ← Real.exp_add] at h1
  have h5 := Real.one_le_exp_iff.1 h1
  push_cast at h5
  have : Real.log 2 * d * (R : ℝ) ^ 2 < 2 ^ t * p := ht
  nlinarith

theorem card_le_card_mul_of_cover (C : Finset (Fin n → ZMod 2))
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (hU : ∀ x, ∃ c ∈ C, x - c ∈ U) :
    2 ^ n ≤ C.card * 2 ^ Module.finrank (ZMod 2) U := by
  classical
  have hcardU : (univ.filter fun u => u ∈ U).card = 2 ^ Module.finrank (ZMod 2) U := by
    rw [← Fintype.card_subtype]
    convert Module.card_eq_pow_finrank (K := ZMod 2) (V := U) using 1
    simp [ZMod.card]
  rw [← hcardU, ← card_product, ← card_univ_fun]
  refine card_le_card_of_surjOn (fun p => p.1 + p.2) fun x _ => ?_
  obtain ⟨c, hc, hxc⟩ := hU x
  exact ⟨(c, x - c), mem_product.2 ⟨hc, mem_filter.2 ⟨mem_univ _, hxc⟩⟩, add_sub_cancel c x⟩

end B0162
