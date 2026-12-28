module

public import B0174.Lattice.Scale
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

variable {r q a : ℕ}

theorem repr_toReal_add (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) (z w : Fin r → ℤ) (i) :
    Bv.repr (toReal (z + w)) i = Bv.repr (toReal z) i + Bv.repr (toReal w) i := by
  rw [toReal_add, map_add, Finsupp.add_apply]

theorem repr_toReal_sub (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) (z w : Fin r → ℤ) (i) :
    Bv.repr (toReal (z - w)) i = Bv.repr (toReal z) i - Bv.repr (toReal w) i := by
  rw [toReal_sub, map_sub, Finsupp.sub_apply]

theorem repr_toReal_zsmul (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) (n : ℤ) (z : Fin r → ℤ)
    (i) : Bv.repr (toReal (n • z)) i = n * Bv.repr (toReal z) i := by
  rw [toReal_zsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem repr_toReal_sum (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) {ι : Type*} (s : Finset ι)
    (f : ι → Fin r → ℤ) (i) :
    Bv.repr (toReal (∑ k ∈ s, f k)) i = ∑ k ∈ s, Bv.repr (toReal (f k)) i := by
  rw [toReal_sum, map_sum, Finset.sum_apply']

theorem eq_sum_of_repr_inr_eq_zero (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ))
    (x : Fin r → ℝ) (hx : ∀ m, Bv.repr x (Sum.inr m) = 0) :
    x = ∑ k, Bv.repr x (Sum.inl k) • Bv (Sum.inl k) := by
  conv_lhs => rw [← Bv.sum_repr x]
  rw [Fintype.sum_sum_type]
  simp [hx]

theorem nrm_le_of_repr (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ)) (v : Fin q → Fin r → ℤ)
    (hBv : ∀ k, Bv (Sum.inl k) = toReal (v k)) (R : ℕ) (hvR : ∀ k, nrm (v k) ≤ R)
    (z : Fin r → ℤ) (hz : ∀ m, Bv.repr (toReal z) (Sum.inr m) = 0)
    (hle : ∀ k, |Bv.repr (toReal z) (Sum.inl k)| ≤ 1) : nrm z ≤ q * R := by
  rw [nrm_le_iff]
  intro t
  have h := congrFun (eq_sum_of_repr_inr_eq_zero Bv (toReal z) hz) t
  simp only [toReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBv] at h
  have hb : |(z t : ℝ)| ≤ q * R := by
    rw [h]
    calc |∑ k, Bv.repr (toReal z) (Sum.inl k) * (v k t : ℝ)|
        ≤ ∑ k, |Bv.repr (toReal z) (Sum.inl k) * (v k t : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin q, (R : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have h1 : |(v k t : ℝ)| ≤ R := by
          have := (nrm_le_iff.mp (hvR k)) t
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast this
        calc |Bv.repr (toReal z) (Sum.inl k)| * |(v k t : ℝ)| ≤ 1 * R :=
              mul_le_mul (hle k) h1 (abs_nonneg _) zero_le_one
          _ = R := one_mul _
      _ = q * R := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((z t).natAbs : ℝ) ≤ (q * R : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    exact hb
  exact_mod_cast this

theorem exists_triangular_basis (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ))
    (v : Fin q → Fin r → ℤ) (hBv : ∀ k, Bv (Sum.inl k) = toReal (v k))
    (Λ : AddSubgroup (Fin r → ℤ)) (R : ℕ) (hv : ∀ k, v k ∈ Λ ∧ nrm (v k) ≤ R) :
    ∃ b : Fin q → Fin r → ℤ, (∀ k, b k ∈ Λ) ∧
      (∀ k m, Bv.repr (toReal (b k)) (Sum.inr m) = 0) ∧ (∀ k, nrm (b k) ≤ q * R) ∧
      (∀ k i, k < i → Bv.repr (toReal (b k)) (Sum.inl i) = 0) ∧
      (∀ k, 0 < Bv.repr (toReal (b k)) (Sum.inl k)) ∧
      ∀ l ∈ Λ, (∀ m, Bv.repr (toReal l) (Sum.inr m) = 0) → ∃ n : Fin q → ℤ, l = ∑ k, n k • b k := by
  classical
  let κ : (Fin r → ℤ) → Fin q ⊕ Fin a → ℝ := fun z i => Bv.repr (toReal z) i
  have hκv : ∀ k i, κ (v k) i = if i = Sum.inl k then 1 else 0 := by
    intro k i
    simp only [κ, ← hBv, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  let Hk : Fin q → (Fin r → ℤ) → Prop := fun k z =>
    z ∈ Λ ∧ (∀ m, κ z (Sum.inr m) = 0) ∧ ∀ i, k < i → κ z (Sum.inl i) = 0
  let Sk : Fin q → Finset (Fin r → ℤ) := fun k => (box (q * R)).filter fun z =>
    Hk k z ∧ 0 < κ z (Sum.inl k) ∧ κ z (Sum.inl k) ≤ 1 ∧
      ∀ i, i < k → 0 ≤ κ z (Sum.inl i) ∧ κ z (Sum.inl i) < 1
  have hvHk : ∀ k i, i ≤ k → Hk k (v i) := by
    intro k i hik
    refine ⟨(hv i).1, fun m => by rw [hκv]; simp, fun i' hi' => ?_⟩
    rw [hκv, ite_eq_right]
    intro h
    rw [Sum.inl.injEq] at h
    rw [h] at hi'
    exact absurd hik (not_le.mpr hi')
  have hvS : ∀ k, v k ∈ Sk k := by
    intro k
    refine mem_filter.mpr ⟨mem_box.mpr ((hv k).2.trans ?_), hvHk k k le_rfl, ?_, ?_, ?_⟩
    · exact Nat.le_mul_of_pos_left _ (Fin.pos k)
    · rw [hκv]; simp
    · rw [hκv]; simp
    · intro i hi
      rw [hκv, ite_eq_right fun h => hi.ne (Sum.inl_injective h)]
      norm_num
  have hmin : ∀ k, ∃ b ∈ Sk k, ∀ z ∈ Sk k, κ b (Sum.inl k) ≤ κ z (Sum.inl k) := fun k =>
    Sk k |>.exists_min_image (fun z => κ z (Sum.inl k)) ⟨v k, hvS k⟩
  choose b hbS hbmin using hmin
  have hbH : ∀ k, Hk k (b k) := fun k => (mem_filter.mp (hbS k)).2.1
  have hbpos : ∀ k, 0 < κ (b k) (Sum.inl k) := fun k => (mem_filter.mp (hbS k)).2.2.1
  have hHk_sub : ∀ k z w, Hk k z → Hk k w → Hk k (z - w) := by
    intro k z w hz hw
    refine ⟨Λ.sub_mem hz.1 hw.1, fun m => ?_, fun i hi => ?_⟩
    · have h1 := hz.2.1 m
      have h2 := hw.2.1 m
      simp only [κ, repr_toReal_sub] at h1 h2 ⊢
      rw [h1, h2, sub_zero]
    · have h1 := hz.2.2 i hi
      have h2 := hw.2.2 i hi
      simp only [κ, repr_toReal_sub] at h1 h2 ⊢
      rw [h1, h2, sub_zero]
  have hHk_add : ∀ k z w, Hk k z → Hk k w → Hk k (z + w) := by
    intro k z w hz hw
    refine ⟨Λ.add_mem hz.1 hw.1, fun m => ?_, fun i hi => ?_⟩
    · have h1 := hz.2.1 m
      have h2 := hw.2.1 m
      simp only [κ, repr_toReal_add] at h1 h2 ⊢
      rw [h1, h2, add_zero]
    · have h1 := hz.2.2 i hi
      have h2 := hw.2.2 i hi
      simp only [κ, repr_toReal_add] at h1 h2 ⊢
      rw [h1, h2, add_zero]
  have hHk_zsmul : ∀ k z (n : ℤ), Hk k z → Hk k (n • z) := by
    intro k z n hz
    refine ⟨Λ.zsmul_mem hz.1 n, fun m => ?_, fun i hi => ?_⟩
    · have h1 := hz.2.1 m
      simp only [κ, repr_toReal_zsmul] at h1 ⊢
      rw [h1, mul_zero]
    · have h1 := hz.2.2 i hi
      simp only [κ, repr_toReal_zsmul] at h1 ⊢
      rw [h1, mul_zero]
  have hHk_sum : ∀ k (s : Finset (Fin q)) (f : Fin q → Fin r → ℤ), (∀ i ∈ s, Hk k (f i)) →
      Hk k (∑ i ∈ s, f i) := by
    intro k s f hf
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      refine ⟨Λ.zero_mem, fun m => ?_, fun i _ => ?_⟩ <;> simp [κ, toReal_zero]
    | @insert x s hxs ih =>
      rw [sum_insert hxs]
      exact hHk_add k _ _ (hf x (mem_insert_self x s))
        (ih fun i hi => hf i (mem_insert_of_mem hi))
  have hdiv : ∀ k z, Hk k z → ∃ n : ℤ, κ (z - n • b k) (Sum.inl k) = 0 := by
    intro k z hz
    set c := κ (b k) (Sum.inl k) with hc
    have hc0 := hbpos k
    set n := ⌊κ z (Sum.inl k) / c⌋ with hn
    refine ⟨n, ?_⟩
    set μ := z - n • b k with hμ
    have hμH : Hk k μ := hHk_sub k z _ hz (hHk_zsmul k _ n (hbH k))
    have hμval : κ μ (Sum.inl k) = κ z (Sum.inl k) - n * c := by
      simp only [κ, hμ, repr_toReal_sub, repr_toReal_zsmul, hc]
    have hlo : 0 ≤ κ μ (Sum.inl k) := by
      rw [hμval]
      have := Int.floor_le (κ z (Sum.inl k) / c)
      rw [← hn] at this
      have := mul_le_mul_of_nonneg_right this hc0.le
      rw [div_mul_cancel₀ _ hc0.ne'] at this
      linarith
    have hhi : κ μ (Sum.inl k) < c := by
      rw [hμval]
      have := Int.lt_floor_add_one (κ z (Sum.inl k) / c)
      rw [← hn] at this
      have := mul_lt_mul_of_pos_right this hc0
      rw [div_mul_cancel₀ _ hc0.ne', add_mul, one_mul] at this
      linarith
    by_contra hne
    have hpos : 0 < κ μ (Sum.inl k) := lt_of_le_of_ne hlo (Ne.symm hne)
    set μ' := μ - ∑ i ∈ univ.filter (· < k), ⌊κ μ (Sum.inl i)⌋ • v i with hμ'
    have hμ'H : Hk k μ' := hHk_sub k μ _ hμH (hHk_sum k _ _ fun i hi =>
      hHk_zsmul k _ _ (hvHk k i (mem_filter.mp hi).2.le))
    have hκμ' : ∀ i, κ μ' (Sum.inl i) =
        κ μ (Sum.inl i) - if i < k then (⌊κ μ (Sum.inl i)⌋ : ℝ) else 0 := by
      intro i
      simp only [κ, hμ', repr_toReal_sub, repr_toReal_sum, repr_toReal_zsmul]
      congr 1
      simp only [κ] at hκv
      simp [hκv, mul_ite, Finset.sum_ite_eq, mem_filter]
    have hμ'S : μ' ∈ Sk k := by
      have hlt : κ μ' (Sum.inl k) = κ μ (Sum.inl k) := by rw [hκμ']; simp
      have hcle : c ≤ 1 := (mem_filter.mp (hbS k)).2.2.2.1
      refine mem_filter.mpr ⟨mem_box.mpr ?_, hμ'H, by rw [hlt]; exact hpos,
        by rw [hlt]; linarith, fun i hi => ?_⟩
      · refine nrm_le_of_repr Bv v hBv R (fun k => (hv k).2) μ' hμ'H.2.1 fun i => ?_
        show |κ μ' (Sum.inl i)| ≤ 1
        rcases lt_trichotomy i k with hik | rfl | hik
        · rw [hκμ', ite_eq_left hik, abs_le]
          constructor <;> linarith [Int.floor_le (κ μ (Sum.inl i)),
            Int.lt_floor_add_one (κ μ (Sum.inl i))]
        · rw [hlt, abs_of_pos hpos]; linarith
        · rw [hμ'H.2.2 i hik, abs_zero]; exact zero_le_one
      · rw [hκμ', ite_eq_left hi]
        constructor <;> linarith [Int.floor_le (κ μ (Sum.inl i)),
          Int.lt_floor_add_one (κ μ (Sum.inl i))]
    have := hbmin k μ' hμ'S
    rw [← hc] at this
    have hlt' : κ μ' (Sum.inl k) = κ μ (Sum.inl k) := by rw [hκμ']; simp
    linarith
  have hgen : ∀ m : ℕ, ∀ l ∈ Λ, (∀ i, κ l (Sum.inr i) = 0) →
      (∀ k : Fin q, m ≤ k.val → κ l (Sum.inl k) = 0) → ∃ n : Fin q → ℤ, l = ∑ k, n k • b k := by
    intro m
    induction m with
    | zero =>
      intro l _ hl1 hl2
      refine ⟨0, ?_⟩
      have h0 : toReal l = 0 := by
        rw [← Bv.sum_repr (toReal l), Fintype.sum_sum_type]
        have e1 : ∀ k, Bv.repr (toReal l) (Sum.inl k) = 0 := fun k => hl2 k (Nat.zero_le _)
        have e2 : ∀ m, Bv.repr (toReal l) (Sum.inr m) = 0 := hl1
        simp [e1, e2]
      have : l = 0 := toReal_injective (h0.trans toReal_zero.symm)
      rw [this]
      simp
    | succ m ih =>
      intro l hl hl1 hl2
      by_cases hmq : m < q
      · set k : Fin q := ⟨m, hmq⟩ with hk
        have hlH : Hk k l := ⟨hl, hl1, fun i hi => hl2 i (by rw [Fin.lt_def] at hi; exact hi)⟩
        obtain ⟨n₀, hn₀⟩ := hdiv k l hlH
        have hH' := hHk_sub k l _ hlH (hHk_zsmul k _ n₀ (hbH k))
        obtain ⟨n, hn⟩ := ih (l - n₀ • b k) hH'.1 hH'.2.1 fun i hi => by
          rcases (Nat.lt_or_ge m i.val) with h | h
          · exact hH'.2.2 i (by rw [Fin.lt_def]; exact h)
          · have : i = k := Fin.ext (by simp only [hk]; omega)
            rw [this]
            exact hn₀
        refine ⟨n + Pi.single k n₀, ?_⟩
        have hs : ∑ i, (Pi.single k n₀ : Fin q → ℤ) i • b i = n₀ • b k := by
          rw [Fintype.sum_eq_single k fun i hi => by rw [Pi.single_eq_of_ne hi, zero_smul],
            Pi.single_eq_same]
        rw [sub_eq_iff_eq_add.mp hn]
        simp only [Pi.add_apply, add_smul, sum_add_distrib, hs]
      · exact ih l hl hl1 fun k hk => hl2 k (by omega)
  refine ⟨b, fun k => (hbH k).1, fun k m => (hbH k).2.1 m, fun k => mem_box.mp
    (mem_filter.mp (hbS k)).1, fun k i hki => (hbH k).2.2 i hki, hbpos, fun l hl hl1 =>
    hgen q l hl hl1 fun k hk => absurd k.2 (not_lt.mpr hk)⟩

theorem linearIndependent_triangular (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ))
    (j : Fin a → Fin r) (hBj : ∀ m, Bv (Sum.inr m) = Pi.single (j m) 1)
    (b : Fin q → Fin r → ℤ) (hb1 : ∀ k m, Bv.repr (toReal (b k)) (Sum.inr m) = 0)
    (hb2 : ∀ k i, k < i → Bv.repr (toReal (b k)) (Sum.inl i) = 0)
    (hb3 : ∀ k, 0 < Bv.repr (toReal (b k)) (Sum.inl k)) :
    LinearIndependent ℝ (Sum.elim (fun k => toReal (b k)) fun m =>
      (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrepr : ∀ i, ∑ x, g x * Bv.repr (Sum.elim (fun k => toReal (b k)) (fun m =>
      (Pi.single (j m) (1 : ℝ) : Fin r → ℝ)) x) i = 0 := by
    intro i
    have := congrArg (fun y => Bv.repr y i) hg
    simpa [map_sum, Finset.sum_apply'] using this
  have he : ∀ m, Bv.repr (Pi.single (j m) (1 : ℝ)) = Finsupp.single (Sum.inr m) 1 := by
    intro m
    rw [← hBj, Basis.repr_self]
  have hginr : ∀ m, g (Sum.inr m) = 0 := by
    intro m
    have h := hrepr (Sum.inr m)
    rw [Fintype.sum_sum_type] at h
    simpa [hb1, he, Finsupp.single_apply] using h
  have hginl : ∀ k, g (Sum.inl k) = 0 := by
    by_contra hne
    have hne' : (univ.filter fun k => g (Sum.inl k) ≠ 0).Nonempty := by
      by_contra hem
      apply hne
      intro k
      by_contra hk
      exact hem ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
    set k := (univ.filter fun k => g (Sum.inl k) ≠ 0).max' hne' with hk
    have hkmem := (univ.filter fun k => g (Sum.inl k) ≠ 0).max'_mem hne'
    rw [← hk, mem_filter] at hkmem
    have hgt : ∀ i, k < i → g (Sum.inl i) = 0 := by
      intro i hi
      by_contra hi0
      have := (univ.filter fun k => g (Sum.inl k) ≠ 0).le_max' i (mem_filter.mpr ⟨mem_univ i, hi0⟩)
      rw [← hk] at this
      exact absurd hi (not_lt.mpr this)
    have h := hrepr (Sum.inl k)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, he, Finsupp.single_apply, reduceCtorEq, ite_false,
      mul_zero, sum_const_zero, add_zero] at h
    rw [sum_eq_single k] at h
    · exact hkmem.2 ((mul_eq_zero.mp h).resolve_right (hb3 k).ne')
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with hlt | hgt'
      · rw [hb2 i k hlt, mul_zero]
      · rw [hgt i hgt', zero_mul]
    · intro h'; exact absurd (mem_univ k) h'
  intro x
  rcases x with k | m
  · exact hginl k
  · exact hginr m

end

end B0174
