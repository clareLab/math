module

public import B0060.Basic.Defs

@[expose] public section

namespace B0060

open Statements

variable {σ : Signature} {X A : Struct σ} {orac : Bool}

section Generators

theorem gen_idem (x : X.Dom) (a : A.Dom) :
    DAlg.gen orac X A x a * DAlg.gen orac X A x a = DAlg.gen orac X A x a := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.idem (orac := orac) (X := X) (A := A) x a)
  rwa [map_mul] at h

theorem gen_sum (x : X.Dom) : ∑ a, DAlg.gen orac X A x a = 1 := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.sum (orac := orac) (X := X) (A := A) x)
  rwa [map_sum, map_one] at h

theorem gen_orth (x : X.Dom) {a b : A.Dom} (hab : a ≠ b) :
    DAlg.gen orac X A x a * DAlg.gen orac X A x b = 0 := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.orth (orac := orac) (X := X) (A := A) x a b hab)
  rwa [map_mul, map_zero] at h

theorem gen_forbid {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom} (ht : t ∈ X.rel R)
    {s : Fin (σ.arity R) → A.Dom} (hs : s ∉ A.rel R) :
    (List.ofFn fun i => DAlg.gen orac X A (t i) (s i)).prod = 0 := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.forbid (orac := orac) R t s ht hs)
  rw [map_list_prod, List.map_ofFn, map_zero] at h
  exact h

theorem gen_forbidRev {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom} (ht : t ∈ X.rel R)
    {s : Fin (σ.arity R) → A.Dom} (hs : s ∉ A.rel R) :
    (List.ofFn fun i => DAlg.gen orac X A (t i) (s i)).reverse.prod = 0 := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.forbidRev (orac := orac) R t s ht hs)
  rw [map_list_prod, List.map_reverse, List.map_ofFn, map_zero] at h
  exact h

theorem gen_comm (ho : orac = true) {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom}
    (ht : t ∈ X.rel R) (i j : Fin (σ.arity R)) (a b : A.Dom) :
    DAlg.gen orac X A (t i) a * DAlg.gen orac X A (t j) b =
      DAlg.gen orac X A (t j) b * DAlg.gen orac X A (t i) a := by
  have h := RingQuot.mkAlgHom_rel ℤ (DRel.comm (X := X) (A := A) R t i j a b ho ht)
  rwa [map_mul, map_mul] at h

theorem DAlg.induction {motive : DAlg orac X A → Prop}
    (algebraMap : ∀ r : ℤ, motive (algebraMap ℤ (DAlg orac X A) r))
    (gen : ∀ x a, motive (DAlg.gen orac X A x a))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (d : DAlg orac X A) : motive d := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (DRel orac X A) d
  refine FreeAlgebra.induction ℤ _ (fun r => ?_) (fun q => gen q.1 q.2) (fun a b ha hb => ?_)
    (fun a b ha hb => ?_) u
  · rw [AlgHom.commutes]
    exact algebraMap r
  · rw [map_mul]
    exact mul _ _ ha hb
  · rw [map_add]
    exact add _ _ ha hb

theorem gen_mem_commIdeal (x : X.Dom) (a : A.Dom) (y : X.Dom) (b : A.Dom) :
    DAlg.gen orac X A x a * DAlg.gen orac X A y b - DAlg.gen orac X A y b * DAlg.gen orac X A x a ∈
      commIdeal orac X A :=
  TwoSidedIdeal.subset_span ⟨x, a, y, b, rfl⟩

theorem commutator_mem_commIdeal (d e : DAlg orac X A) : d * e - e * d ∈ commIdeal orac X A := by
  induction d using DAlg.induction generalizing e with
  | algebraMap r =>
    rw [Algebra.commutes, sub_self]
    exact (commIdeal orac X A).zero_mem
  | gen x a =>
    induction e using DAlg.induction with
    | algebraMap r =>
      rw [← Algebra.commutes, sub_self]
      exact (commIdeal orac X A).zero_mem
    | gen y b => exact gen_mem_commIdeal x a y b
    | mul e₁ e₂ h₁ h₂ =>
      have : DAlg.gen orac X A x a * (e₁ * e₂) - e₁ * e₂ * DAlg.gen orac X A x a =
          (DAlg.gen orac X A x a * e₁ - e₁ * DAlg.gen orac X A x a) * e₂ +
            e₁ * (DAlg.gen orac X A x a * e₂ - e₂ * DAlg.gen orac X A x a) := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
      rw [this]
      exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ h₁)
        (TwoSidedIdeal.mul_mem_left _ _ _ h₂)
    | add e₁ e₂ h₁ h₂ =>
      have : DAlg.gen orac X A x a * (e₁ + e₂) - (e₁ + e₂) * DAlg.gen orac X A x a =
          (DAlg.gen orac X A x a * e₁ - e₁ * DAlg.gen orac X A x a) +
            (DAlg.gen orac X A x a * e₂ - e₂ * DAlg.gen orac X A x a) := by noncomm_ring
      rw [this]
      exact TwoSidedIdeal.add_mem _ h₁ h₂
  | mul d₁ d₂ h₁ h₂ =>
    have : d₁ * d₂ * e - e * (d₁ * d₂) = d₁ * (d₂ * e - e * d₂) + (d₁ * e - e * d₁) * d₂ := by
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [this]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ (h₂ e))
      (TwoSidedIdeal.mul_mem_right _ _ _ (h₁ e))
  | add d₁ d₂ h₁ h₂ =>
    have : (d₁ + d₂) * e - e * (d₁ + d₂) = (d₁ * e - e * d₁) + (d₂ * e - e * d₂) := by
      noncomm_ring
    rw [this]
    exact TwoSidedIdeal.add_mem _ (h₁ e) (h₂ e)

end Generators

section Rep

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem star_list_prod_of_isSelfAdjoint {R : Type*} [Monoid R] [StarMul R] :
    ∀ l : List R, (∀ x ∈ l, star x = x) → star l.prod = l.reverse.prod
  | [], _ => by simp
  | x :: l, hl => by
    rw [List.prod_cons, star_mul, star_list_prod_of_isSelfAdjoint l fun y hy => hl y (by simp [hy]),
      hl x (by simp), List.reverse_cons, List.prod_append, List.prod_singleton]

theorem rep_respects (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h) :
    ∀ ⦃x y : FreeAlgebra ℤ (X.Dom × A.Dom)⦄, DRel orac X A x y →
      FreeAlgebra.lift ℤ (fun q => h q.1 q.2) x = FreeAlgebra.lift ℤ (fun q => h q.1 q.2) y := by
  intro x y hxy
  induction hxy with
  | idem x a => simp only [map_mul, FreeAlgebra.lift_ι_apply, hh.idem x a]
  | sum x => simp only [map_sum, FreeAlgebra.lift_ι_apply, map_one, hh.sum_eq_one x]
  | orth x a b hab => simp only [map_mul, FreeAlgebra.lift_ι_apply, map_zero, hh.orth x hab]
  | forbid R t s ht hs =>
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, FreeAlgebra.lift_ι_apply,
      map_zero]
    exact hh.forbid ht hs
  | forbidRev R t s ht hs =>
    simp only [map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def,
      FreeAlgebra.lift_ι_apply, map_zero]
    rw [← star_list_prod_of_isSelfAdjoint _ fun z hz => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      exact hh.star_eq (t i) (s i), hh.forbid ht hs, star_zero]
  | comm R t i j a b ho ht =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    exact hh.2.2.2 ho R t ht i j a b

noncomputable def DAlg.rep (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h) :
    DAlg orac X A →+* 𝒜 :=
  (RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ (fun q => h q.1 q.2), rep_respects h hh⟩).toRingHom

theorem DAlg.rep_mk {h : X.Dom → A.Dom → 𝒜} (hh : IsQHom orac X A h)
    (u : FreeAlgebra ℤ (X.Dom × A.Dom)) :
    DAlg.rep h hh (RingQuot.mkAlgHom ℤ (DRel orac X A) u) =
      FreeAlgebra.lift ℤ (fun q => h q.1 q.2) u :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ u

theorem DAlg.rep_gen {h : X.Dom → A.Dom → 𝒜} (hh : IsQHom orac X A h) (x : X.Dom) (a : A.Dom) :
    DAlg.rep h hh (DAlg.gen orac X A x a) = h x a := by
  rw [DAlg.gen, DAlg.rep_mk, FreeAlgebra.lift_ι_apply]

end Rep

section Quotient

abbrev QuotL (orac : Bool) (X A : Struct σ) := (commIdeal orac X A).ringCon.Quotient

noncomputable def qmk (orac : Bool) (X A : Struct σ) : DAlg orac X A →+* QuotL orac X A :=
  (commIdeal orac X A).ringCon.mk'

theorem qmk_eq_iff (d e : DAlg orac X A) :
    qmk orac X A d = qmk orac X A e ↔ d - e ∈ commIdeal orac X A := by
  rw [qmk, ← TwoSidedIdeal.rel_iff, ← RingCon.eq]
  rfl

theorem qmk_surjective : Function.Surjective (qmk orac X A) :=
  (commIdeal orac X A).ringCon.mk'_surjective

instance (orac : Bool) (X A : Struct σ) : CommRing (QuotL orac X A) :=
  { (inferInstance : Ring (QuotL orac X A)) with
    mul_comm := fun u v => by
      obtain ⟨d, rfl⟩ := qmk_surjective (orac := orac) (X := X) (A := A) u
      obtain ⟨e, rfl⟩ := qmk_surjective (orac := orac) (X := X) (A := A) v
      rw [← map_mul, ← map_mul]
      exact (qmk_eq_iff (d * e) (e * d)).mpr (commutator_mem_commIdeal d e) }

noncomputable def DAlg.prodE (orac : Bool) (X A : Struct σ) (α : X.Dom → A.Dom) :
    DAlg orac X A :=
  (List.ofFn fun i : Fin (Fintype.card X.Dom) =>
    DAlg.gen orac X A ((Fintype.equivFin X.Dom).symm i)
      (α ((Fintype.equivFin X.Dom).symm i))).prod

noncomputable def qgen (orac : Bool) (X A : Struct σ) (x : X.Dom) (a : A.Dom) :
    QuotL orac X A :=
  qmk orac X A (DAlg.gen orac X A x a)

theorem qgen_idem (x : X.Dom) (a : A.Dom) :
    qgen orac X A x a * qgen orac X A x a = qgen orac X A x a := by
  rw [qgen, ← map_mul, gen_idem]

theorem qgen_sum (x : X.Dom) : ∑ a, qgen orac X A x a = 1 := by
  simp only [qgen]
  rw [← map_sum, gen_sum, map_one]

theorem qgen_orth (x : X.Dom) {a b : A.Dom} (hab : a ≠ b) :
    qgen orac X A x a * qgen orac X A x b = 0 := by
  rw [qgen, qgen, ← map_mul, gen_orth x hab, map_zero]

noncomputable def qE (orac : Bool) (X A : Struct σ) (f : X.Dom → A.Dom) : QuotL orac X A :=
  ∏ x, qgen orac X A x (f x)

theorem qmk_prodE (α : X.Dom → A.Dom) :
    qmk orac X A (DAlg.prodE orac X A α) = qE orac X A α := by
  rw [DAlg.prodE, map_list_prod, List.map_ofFn, List.prod_ofFn, qE]
  exact Fintype.prod_equiv (Fintype.equivFin X.Dom).symm _ _ fun i => rfl

theorem qE_mul_qgen (f : X.Dom → A.Dom) (x : X.Dom) :
    qE orac X A f * qgen orac X A x (f x) = qE orac X A f := by
  classical
  rw [qE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), mul_comm, ← mul_assoc,
    qgen_idem, mul_comm]

open scoped Classical in
theorem qgen_mul_qE (f : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) :
    qgen orac X A x a * qE orac X A f = (if f x = a then 1 else 0) * qE orac X A f := by
  rw [qE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), ← mul_assoc]
  split_ifs with h
  · rw [h, qgen_idem, one_mul]
  · rw [qgen_orth x (Ne.symm h), zero_mul, zero_mul]

theorem qE_eq_zero (f : X.Dom → A.Dom) (hf : ¬ IsHom X A f) : qE orac X A f = 0 := by
  simp only [IsHom, not_forall] at hf
  obtain ⟨R, t, ht, hs⟩ := hf
  rw [Function.comp_def] at hs
  have h0 : qmk orac X A (List.ofFn fun i => DAlg.gen orac X A (t i) (f (t i))).prod = 0 := by
    rw [gen_forbid ht hs, map_zero]
  rw [map_list_prod, List.map_ofFn, List.ofFn_eq_map] at h0
  have habs : ∀ l : List (Fin (σ.arity R)),
      qE orac X A f * (l.map (⇑(qmk orac X A) ∘ fun i => DAlg.gen orac X A (t i) (f (t i)))).prod =
        qE orac X A f := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, mul_one]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      exact (congrArg (· * _) (qE_mul_qgen f (t i))).trans ih
  have := habs (List.finRange (σ.arity R))
  rw [h0, mul_zero] at this
  exact this.symm

open scoped Classical in
theorem sum_qE_hom : ∑ α : {α : X.Dom → A.Dom // IsHom X A α}, qE orac X A α.1 = 1 := by
  have h1 : ∑ f : X.Dom → A.Dom, qE orac X A f = 1 := by
    simp only [qE]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun x _ => qgen_sum x
  rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => IsHom X A f)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun f => ¬ IsHom X A f)
    (fun f hf => qE_eq_zero f (Finset.mem_filter.mp hf).2), add_zero]
  exact (Finset.sum_subtype _ (fun f => by simp) _).symm

open scoped Classical in
theorem quot_prodE_sum :
    ∑ α : {α : X.Dom → A.Dom // IsHom X A α}, DAlg.prodE orac X A α.1 - 1 ∈
      commIdeal orac X A := by
  rw [← qmk_eq_iff, map_sum, map_one]
  simp only [qmk_prodE]
  exact sum_qE_hom

open scoped Classical in
theorem quot_gen_prodE (α : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) :
    DAlg.gen orac X A x a * DAlg.prodE orac X A α -
      (if α x = a then 1 else 0) * DAlg.prodE orac X A α ∈ commIdeal orac X A := by
  rw [← qmk_eq_iff, map_mul, map_mul, qmk_prodE]
  change qgen orac X A x a * _ = _
  rw [qgen_mul_qE]
  split_ifs <;> simp

open scoped Classical in
theorem quot_prodE_gen (α : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) :
    DAlg.prodE orac X A α * DAlg.gen orac X A x a -
      (if α x = a then 1 else 0) * DAlg.prodE orac X A α ∈ commIdeal orac X A := by
  have h := quot_gen_prodE (orac := orac) α x a
  have hc := commutator_mem_commIdeal (DAlg.prodE orac X A α) (DAlg.gen orac X A x a)
  have : DAlg.prodE orac X A α * DAlg.gen orac X A x a -
      (if α x = a then 1 else 0) * DAlg.prodE orac X A α =
      (DAlg.prodE orac X A α * DAlg.gen orac X A x a -
        DAlg.gen orac X A x a * DAlg.prodE orac X A α) +
      (DAlg.gen orac X A x a * DAlg.prodE orac X A α -
        (if α x = a then 1 else 0) * DAlg.prodE orac X A α) := by abel
  rw [this]
  exact TwoSidedIdeal.add_mem _ hc h

end Quotient

end B0060
