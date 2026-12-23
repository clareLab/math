module

public import B0060.CommGap.Ring

@[expose] public section

namespace B0060

open Statements

variable {σ : Signature} {X A : Struct σ} {orac : Bool}

theorem idealSq_le {R : Type*} [Ring R] (L : TwoSidedIdeal R) : idealSq L ≤ L := by
  rw [idealSq, TwoSidedIdeal.span_le]
  rintro c ⟨l, hl, l', _, rfl⟩
  exact TwoSidedIdeal.mul_mem_right _ _ _ hl

theorem mul_mem_idealSq {R : Type*} [Ring R] {L : TwoSidedIdeal R} {l l' : R} (hl : l ∈ L)
    (hl' : l' ∈ L) : l * l' ∈ idealSq L :=
  TwoSidedIdeal.subset_span ⟨l, hl, l', hl', rfl⟩

theorem ofFn_prod_two {M : Type*} [Monoid M] {n : ℕ} (hn : n ≤ 2) (f : Fin n → M) {i j : Fin n}
    (hij : i < j) : (List.ofFn f).prod = f i * f j ∧ (List.ofFn f).reverse.prod = f j * f i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hi0 : i = 0 := by simp only [Fin.mk_lt_mk] at hij; omega
  have hj1 : j = 1 := by simp only [Fin.mk_lt_mk] at hij; omega
  subst hi0 hj1
  obtain rfl : n = 2 := by omega
  simp [List.ofFn_succ]

section Square

abbrev QuotLSq (orac : Bool) (X A : Struct σ) := (idealSq (commIdeal orac X A)).ringCon.Quotient

noncomputable def mkLSq (orac : Bool) (X A : Struct σ) : DAlg orac X A →+* QuotLSq orac X A :=
  (idealSq (commIdeal orac X A)).ringCon.mk'

theorem mkLSq_eq_zero_iff (d : DAlg orac X A) :
    mkLSq orac X A d = 0 ↔ d ∈ idealSq (commIdeal orac X A) := by
  rw [TwoSidedIdeal.mem_iff, ← RingCon.eq, ← map_zero (mkLSq orac X A)]
  rfl

noncomputable def blk (α β : X.Dom → A.Dom) (d : DAlg orac X A) : QuotLSq orac X A :=
  mkLSq orac X A (DAlg.prodE orac X A α) * mkLSq orac X A d * mkLSq orac X A (DAlg.prodE orac X A β)

open scoped Classical in
noncomputable def δv (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) : ℤ :=
  (if α x = a then 1 else 0) - (if β x = a then 1 else 0)

open scoped Classical in
theorem mkLSq_eq_sum_blk (y : DAlg orac X A) (hy : y ∈ commIdeal orac X A) :
    mkLSq orac X A y =
      ∑ α : {α : X.Dom → A.Dom // IsHom X A α}, ∑ β : {β : X.Dom → A.Dom // IsHom X A β},
        blk α.1 β.1 y := by
  set e := ∑ α : {α : X.Dom → A.Dom // IsHom X A α}, DAlg.prodE orac X A α.1 with he
  have hl : e - 1 ∈ commIdeal orac X A := quot_prodE_sum
  have h1 : y = e * y * e - (e - 1) * y * e - e * y * (e - 1) + (e - 1) * y * (e - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  have h2 : mkLSq orac X A ((e - 1) * y * e) = 0 :=
    (mkLSq_eq_zero_iff _).mpr (TwoSidedIdeal.mul_mem_right _ _ _ (mul_mem_idealSq hl hy))
  have h3 : mkLSq orac X A (e * y * (e - 1)) = 0 :=
    (mkLSq_eq_zero_iff _).mpr (mul_mem_idealSq (TwoSidedIdeal.mul_mem_left _ _ _ hy) hl)
  have h4 : mkLSq orac X A ((e - 1) * y * (e - 1)) = 0 :=
    (mkLSq_eq_zero_iff _).mpr (TwoSidedIdeal.mul_mem_right _ _ _ (mul_mem_idealSq hl hy))
  calc mkLSq orac X A y = mkLSq orac X A
        (e * y * e - (e - 1) * y * e - e * y * (e - 1) + (e - 1) * y * (e - 1)) := by rw [← h1]
    _ = mkLSq orac X A e * mkLSq orac X A y * mkLSq orac X A e := by
        rw [map_add, map_sub, map_sub, h2, h3, h4, sub_zero, sub_zero, add_zero, map_mul, map_mul]
    _ = _ := by
        rw [he, map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        rfl

open scoped Classical in
theorem blk_gen_mul (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) (y : DAlg orac X A)
    (hy : y ∈ commIdeal orac X A) :
    blk α β (DAlg.gen orac X A x a * y) = if α x = a then blk α β y else 0 := by
  have hy' : y * DAlg.prodE orac X A β ∈ commIdeal orac X A :=
    TwoSidedIdeal.mul_mem_right _ _ _ hy
  have h := (mkLSq_eq_zero_iff _).mpr (mul_mem_idealSq (quot_prodE_gen (orac := orac) α x a) hy')
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at h
  simp only [map_mul, mul_assoc] at h
  simp only [blk, map_mul, mul_assoc]
  rw [h]
  split_ifs <;> simp

open scoped Classical in
theorem blk_mul_gen (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) (y : DAlg orac X A)
    (hy : y ∈ commIdeal orac X A) :
    blk α β (y * DAlg.gen orac X A x a) = if β x = a then blk α β y else 0 := by
  have hy' : DAlg.prodE orac X A α * y ∈ commIdeal orac X A :=
    TwoSidedIdeal.mul_mem_left _ _ _ hy
  have h := (mkLSq_eq_zero_iff _).mpr (mul_mem_idealSq hy' (quot_gen_prodE (orac := orac) β x a))
  rw [map_mul, map_sub, mul_sub, sub_eq_zero] at h
  simp only [map_mul, mul_assoc] at h
  simp only [blk, map_mul, mul_assoc]
  rw [h]
  split_ifs <;> simp

theorem blk_comm_left (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) (y : DAlg orac X A)
    (hy : y ∈ commIdeal orac X A) :
    blk α β (DAlg.gen orac X A x a * y - y * DAlg.gen orac X A x a) =
      (δv α β x a : QuotLSq orac X A) * blk α β y := by
  have hs : blk α β (DAlg.gen orac X A x a * y - y * DAlg.gen orac X A x a) =
      blk α β (DAlg.gen orac X A x a * y) - blk α β (y * DAlg.gen orac X A x a) := by
    simp only [blk, map_sub, mul_sub, sub_mul]
  rw [hs, blk_gen_mul α β x a y hy, blk_mul_gen α β x a y hy, δv]
  split_ifs <;> simp

theorem blk_neg (α β : X.Dom → A.Dom) (d : DAlg orac X A) :
    blk α β (-d) = -blk α β d := by
  simp only [blk, map_neg, mul_neg, neg_mul]

theorem blk_add (α β : X.Dom → A.Dom) (d e : DAlg orac X A) :
    blk α β (d + e) = blk α β d + blk α β e := by
  simp only [blk, map_add, mul_add, add_mul]

theorem blk_zero (α β : X.Dom → A.Dom) : blk (orac := orac) α β 0 = 0 := by
  simp only [blk, map_zero, mul_zero, zero_mul]

def cg (orac : Bool) (X A : Struct σ) (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom) :
    DAlg orac X A :=
  DAlg.gen orac X A x a * DAlg.gen orac X A y b - DAlg.gen orac X A y b * DAlg.gen orac X A x a

theorem cg_mem (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom) :
    cg orac X A x a y b ∈ commIdeal orac X A :=
  gen_mem_commIdeal x a y b

theorem cg_swap (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom) :
    cg orac X A y b x a = -cg orac X A x a y b := by
  simp only [cg, neg_sub]

open scoped Classical in
theorem blk_cg_of_inactive (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom)
    (h : δv α β x a = 0) : blk α β (cg orac X A x a y b) = 0 := by
  have hc : cg orac X A x a y b = DAlg.gen orac X A x a * cg orac X A x a y b +
      cg orac X A x a y b * DAlg.gen orac X A x a := by
    have hp := gen_idem (orac := orac) x a
    simp only [cg]
    calc DAlg.gen orac X A x a * DAlg.gen orac X A y b -
          DAlg.gen orac X A y b * DAlg.gen orac X A x a =
        DAlg.gen orac X A x a * DAlg.gen orac X A x a * DAlg.gen orac X A y b -
          DAlg.gen orac X A y b * (DAlg.gen orac X A x a * DAlg.gen orac X A x a) := by
          rw [hp]
      _ = _ := by
          simp only [mul_sub, sub_mul, mul_assoc]
          abel
  have h1 := blk_gen_mul α β x a _ (cg_mem (orac := orac) x a y b)
  have h2 := blk_mul_gen α β x a _ (cg_mem (orac := orac) x a y b)
  have key : blk α β (cg orac X A x a y b) =
      (if α x = a then blk α β (cg orac X A x a y b) else 0) +
        (if β x = a then blk α β (cg orac X A x a y b) else 0) := by
    conv_lhs => rw [hc]
    rw [blk_add, h1, h2]
  unfold δv at h
  by_cases ha : α x = a <;> by_cases hb : β x = a
  · rw [ite_eq_left ha, ite_eq_left hb] at key
    exact left_eq_add.mp key
  · rw [ite_eq_left ha, ite_eq_right hb] at h
    norm_num at h
  · rw [ite_eq_right ha, ite_eq_left hb] at h
    norm_num at h
  · rw [ite_eq_right ha, ite_eq_right hb, add_zero] at key
    exact key

theorem blk_jacobi (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) (x' : X.Dom) (a' : A.Dom)
    (y : X.Dom) (b : A.Dom) :
    (δv α β x a : QuotLSq orac X A) * blk α β (cg orac X A x' a' y b) -
        (δv α β x' a' : QuotLSq orac X A) * blk α β (cg orac X A x a y b) +
      (δv α β y b : QuotLSq orac X A) * blk α β (cg orac X A x a x' a') = 0 := by
  have hj : DAlg.gen orac X A x a * cg orac X A x' a' y b -
        cg orac X A x' a' y b * DAlg.gen orac X A x a +
      (DAlg.gen orac X A x' a' * cg orac X A y b x a -
        cg orac X A y b x a * DAlg.gen orac X A x' a') +
      (DAlg.gen orac X A y b * cg orac X A x a x' a' -
        cg orac X A x a x' a' * DAlg.gen orac X A y b) = 0 := by
    simp only [cg, mul_sub, sub_mul, mul_assoc]
    abel
  have h := congrArg (blk (orac := orac) α β) hj
  rw [blk_zero, blk_add, blk_add, blk_comm_left α β x a _ (cg_mem x' a' y b),
    blk_comm_left α β x' a' _ (cg_mem y b x a), blk_comm_left α β y b _ (cg_mem x a x' a'),
    cg_swap x a y b, blk_neg] at h
  rw [← h]
  simp only [mul_neg, sub_eq_add_neg]

theorem blk_cg_of_commute (α β : X.Dom → A.Dom) {x : X.Dom} {a : A.Dom} {x' : X.Dom} {a' : A.Dom}
    (y : X.Dom) (b : A.Dom)
    (hc : DAlg.gen orac X A x a * DAlg.gen orac X A x' a' =
      DAlg.gen orac X A x' a' * DAlg.gen orac X A x a) :
    (δv α β x a : QuotLSq orac X A) * blk α β (cg orac X A x' a' y b) =
      (δv α β x' a' : QuotLSq orac X A) * blk α β (cg orac X A x a y b) := by
  have h := blk_jacobi (orac := orac) α β x a x' a' y b
  have h0 : cg orac X A x a x' a' = 0 := by simp only [cg, hc, sub_self]
  rw [h0, blk_zero, mul_zero, add_zero, sub_eq_zero] at h
  exact h

theorem const_of_not_splits {α β : X.Dom → A.Dom} (hns : ¬ Splits orac X A α β) {M : Type*}
    (ψ : X.Dom → M)
    (hj : ∀ x y, α x ≠ β x → α y ≠ β y → Joined orac X A α β x y → ψ x = ψ y) :
    ∀ x y, α x ≠ β x → α y ≠ β y → ψ x = ψ y := by
  intro x₀ y₀ hx₀ hy₀
  by_contra hne
  apply hns
  refine ⟨{x | α x ≠ β x ∧ ψ x = ψ x₀}, ⟨x₀, ⟨hx₀, rfl⟩, hx₀⟩,
    ⟨y₀, fun h => hne h.2.symm, hy₀⟩, fun x hx y hy _ hyΔ => ⟨fun hJ => ?_, fun hJ => ?_⟩⟩
  · exact hy ⟨hyΔ, (hj x y hx.1 hyΔ hJ).symm.trans hx.2⟩
  · exact hy ⟨hyΔ, (hj y x hyΔ hx.1 hJ).trans hx.2⟩

theorem gen_commute_of_joined {α β : X.Dom → A.Dom} (har : orac = false → ∀ R, σ.arity R ≤ 2)
    {x y : X.Dom} (hJ : Joined orac X A α β x y) :
    (orac = true ∧ ∀ a b, DAlg.gen orac X A x a * DAlg.gen orac X A y b =
        DAlg.gen orac X A y b * DAlg.gen orac X A x a) ∨
      (orac = false ∧ DAlg.gen orac X A x (α x) * DAlg.gen orac X A y (β y) = 0 ∧
        DAlg.gen orac X A y (β y) * DAlg.gen orac X A x (α x) = 0) := by
  obtain ⟨R, t, ht, i, j, hi, hj, h⟩ := hJ
  cases orac with
  | false =>
    right
    refine ⟨rfl, ?_⟩
    rcases h with h | ⟨hij, hs⟩
    · exact absurd h Bool.false_ne_true
    · have hn := har rfl R
      have hf := gen_forbid (orac := false) ht hs
      have hr := gen_forbidRev (orac := false) ht hs
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨h1, h2⟩ := ofFn_prod_two hn
          (fun k => DAlg.gen false X A (t k) (if k = i then α (t k) else β (t k))) hlt
        rw [h1] at hf
        rw [h2] at hr
        simp [hi, hj, (ne_of_lt hlt).symm] at hf hr
        exact ⟨hf, hr⟩
      · obtain ⟨h1, h2⟩ := ofFn_prod_two hn
          (fun k => DAlg.gen false X A (t k) (if k = i then α (t k) else β (t k))) hlt
        rw [h1] at hf
        rw [h2] at hr
        simp [hi, hj, ne_of_lt hlt] at hf hr
        exact ⟨hr, hf⟩
  | true =>
    left
    refine ⟨rfl, fun a b => ?_⟩
    rw [← hi, ← hj]
    exact gen_comm rfl ht i j a b

open scoped Classical in
theorem blk_cg_eq_zero {α β : X.Dom → A.Dom} (hns : ¬ Splits orac X A α β)
    (har : orac = false → ∀ R, σ.arity R ≤ 2) (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom) :
    blk α β (cg orac X A x a y b) = 0 := by
  have hδα : ∀ x, α x ≠ β x → (δv α β x (α x) : QuotLSq orac X A) = 1 := fun x hx => by
    simp [δv, Ne.symm hx]
  have hδβ : ∀ x, α x ≠ β x → (δv α β x (β x) : QuotLSq orac X A) = -1 := fun x hx => by
    simp [δv, hx]
  have hpair : ∀ x, α x ≠ β x →
      blk α β (cg orac X A x (β x) y b) = -blk α β (cg orac X A x (α x) y b) := by
    intro x hx
    have h := blk_cg_of_commute (orac := orac) α β (x := x) (a := α x) (x' := x) (a' := β x) y b
      (by rw [gen_orth x hx, gen_orth x (Ne.symm hx)])
    rwa [hδα x hx, hδβ x hx, one_mul, neg_one_mul] at h
  have hconst : ∀ x x', α x ≠ β x → α x' ≠ β x' →
      blk α β (cg orac X A x (α x) y b) = blk α β (cg orac X A x' (α x') y b) := by
    refine const_of_not_splits hns (fun x => blk α β (cg orac X A x (α x) y b))
      fun x x' hx hx' hJ => ?_
    rcases gen_commute_of_joined har hJ with ⟨_, hc⟩ | ⟨_, h1, h2⟩
    · have h := blk_cg_of_commute (orac := orac) α β (x := x) (a := α x) (x' := x')
        (a' := α x') y b (hc _ _)
      rw [hδα x hx, hδα x' hx', one_mul, one_mul] at h
      exact h.symm
    · have h := blk_cg_of_commute (orac := orac) α β (x := x) (a := α x) (x' := x')
        (a' := β x') y b (by rw [h1, h2])
      rw [hδα x hx, hδβ x' hx', one_mul, neg_one_mul, hpair x' hx', neg_inj] at h
      exact h.symm
  by_cases hr : δv α β y b = 0
  · rw [cg_swap, blk_neg, blk_cg_of_inactive α β y b x a hr, neg_zero]
  have hy : α y ≠ β y := by
    intro h
    apply hr
    simp [δv, h]
  have hself : blk α β (cg orac X A y b y b) = 0 := by simp only [cg, sub_self, blk_zero]
  have hB0 : blk α β (cg orac X A y (α y) y b) = 0 := by
    by_cases hb : b = α y
    · rw [← hb]
      exact hself
    · have hb' : b = β y := by
        by_contra hb'
        apply hr
        simp [δv, Ne.symm hb, Ne.symm hb']
      have h := hpair y hy
      rw [← hb', hself] at h
      exact neg_eq_zero.mp h.symm
  by_cases hxa : δv α β x a = 0
  · exact blk_cg_of_inactive α β x a y b hxa
  have hx : α x ≠ β x := by
    intro h
    apply hxa
    simp [δv, h]
  have hzero : blk α β (cg orac X A x (α x) y b) = 0 := (hconst x y hx hy).trans hB0
  by_cases ha : a = α x
  · rw [ha]
    exact hzero
  · have ha' : a = β x := by
      by_contra ha'
      apply hxa
      simp [δv, Ne.symm ha, Ne.symm ha']
    rw [ha', hpair x hx, hzero, neg_zero]

theorem commIdeal_le_sq_of_noSplit
    (hns : ∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β)
    (har : orac = false → ∀ R, σ.arity R ≤ 2) :
    commIdeal orac X A ≤ idealSq (commIdeal orac X A) := by
  classical
  refine TwoSidedIdeal.span_le.mpr ?_
  rintro c ⟨x, a, y, b, rfl⟩
  show cg orac X A x a y b ∈ idealSq (commIdeal orac X A)
  rw [← mkLSq_eq_zero_iff, mkLSq_eq_sum_blk _ (cg_mem x a y b)]
  exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
    blk_cg_eq_zero (hns α.1 β.1 α.2 β.2) har x a y b

end Square

end B0060
