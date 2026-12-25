module

public import B0115.TranslateRecovery
public import B0115.PrimeFieldPolynomial
public import B0057.PrimeSquare

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

theorem isNonclassicalPoly_finset_prod_hom {V A ι : Type*} [AddCommGroup V] [CommRing A]
    (s : Finset ι) (L : ι → V →+ A) : IsNonclassicalPoly s.card (fun x => ∏ i ∈ s, L i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using isNonclassicalPoly_const (V := V) 0 (1 : A)
  | insert a s ha ih =>
    have h := isNonclassicalPoly_mul _ 1 s.card rfl (isNonclassicalPoly_hom (L a)) ih
    rw [card_insert_of_notMem ha, add_comm]
    simpa only [prod_insert ha] using h

theorem prod_ite_mem_eq {R ι : Type*} [CommMonoidWithZero R] [DecidableEq ι] (S T : Finset ι) :
    ∏ j ∈ S, (if j ∈ T then (1 : R) else 0) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    exact prod_eq_one fun j hj => ite_eq_left (h hj)
  · rw [ite_eq_right h]
    obtain ⟨j, hjS, hjT⟩ := not_subset.1 h
    exact prod_eq_zero hjS (ite_eq_right hjT)

theorem smul_single_add_sum_single_apply {q N : ℕ} {σ : Fin N} {T : Finset (Fin N)}
    (hσ : σ ∉ T) (c : ZMod q) (j : Fin N) :
    (c • Pi.single σ 1 + ∑ i ∈ T, Pi.single i 1 : Fin N → ZMod q) j =
      if j = σ then c else if j ∈ T then 1 else 0 := by
  rw [Pi.add_apply, Finset.sum_apply]
  by_cases hj : j = σ
  · subst hj
    rw [ite_eq_left rfl, sum_eq_zero fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hσ hi) 1]
    simp
  · rw [ite_eq_right hj, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, zero_add]
    simp [Pi.single_apply]

theorem prod_insert_smul_single_add_sum {q N : ℕ} {σ : Fin N} {S T : Finset (Fin N)}
    (hσS : σ ∉ S) (hσT : σ ∉ T) (c : ZMod q) :
    ∏ j ∈ insert σ S, (c • Pi.single σ 1 + ∑ i ∈ T, Pi.single i 1 : Fin N → ZMod q) j =
      c * if S ⊆ T then 1 else 0 := by
  rw [prod_insert hσS, smul_single_add_sum_single_apply hσT, ite_eq_left rfl, ← prod_ite_mem_eq S T]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [smul_single_add_sum_single_apply hσT, ite_eq_right (fun e => hσS (by rw [← e]; exact hj))]

theorem sum_single_eq_zero_smul_add {q N : ℕ} (σ : Fin N) (T : Finset (Fin N)) :
    (∑ i ∈ T, Pi.single i 1 : Fin N → ZMod q) = (0 : ZMod q) • Pi.single σ 1 +
      ∑ i ∈ T, Pi.single i 1 := by
  rw [zero_smul, zero_add]

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem reduceVector_self {n : ℕ} (d : Fin n → ZMod p) : reduceVector p (dvd_refl p) d = d := by
  funext j
  simp [reduceVector]

namespace PrimeField

open B0057.PrimeField

theorem exists_smul_reduceVector_ne_zero {n : ℕ} (d : Fin n → ZMod p) (hd : d ≠ 0) :
    ∃ c ∈ ({1} : Set (ZMod p)), ∃ d' : Fin n → ZMod p,
      reduceVector p (dvd_refl p) d' ≠ 0 ∧ d = c • d' :=
  ⟨1, Set.mem_singleton 1, d, by rwa [reduceVector_self], (one_smul _ _).symm⟩

theorem exists_productFunction (k N : ℕ) (σ : Fin N) (S : Finset (Fin N)) (hσS : σ ∉ S)
    (hS : S.card + 1 = k) (c : ZMod p) (hc : c ∈ ({1} : Set (ZMod p))) :
    ∃ G : (Fin N → ZMod p) → ZMod (p ^ 2),
      (fun t => ((0, 0, G t) : ResidueTriple p)) ∈ (polynomialFamily p k).carrier N ∧
      ∀ T : Finset (Fin N), σ ∉ T →
        G (c • Pi.single σ 1 + ∑ j ∈ T, Pi.single j 1) - G (∑ j ∈ T, Pi.single j 1) =
          if S ⊆ T then (p : ZMod (p ^ 2)) else 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [Set.mem_singleton_iff] at hc
  subst hc
  refine ⟨fun t => (p : ZMod (p ^ 2)) * (((∏ j ∈ insert σ S, t j).val : ℕ) : ZMod (p ^ 2)),
    mem_polynomialFamily.2 ⟨(fstSubgroup p N).zero_mem,
      (polynomialSubgroup p (k - p - 1) N).zero_mem, ?_⟩, fun T hσT => ?_⟩
  · show IsNonclassicalPoly k (fun t : Fin N → ZMod p => toCircleHom (p ^ 2)
      ((p : ZMod (p ^ 2)) * (((∏ j ∈ insert σ S, t j).val : ℕ) : ZMod (p ^ 2))))
    have e : (fun t : Fin N → ZMod p => toCircleHom (p ^ 2) ((p : ZMod (p ^ 2)) *
        (((∏ j ∈ insert σ S, t j).val : ℕ) : ZMod (p ^ 2)))) = fun t =>
        toCircleHom p (∏ j ∈ insert σ S, Pi.evalAddMonoidHom (fun _ => ZMod p) j t) := by
      funext t
      rw [toCircleHom_apply, toCircleHom_apply, toCircle_sq_mul, map_natCast,
        ZMod.natCast_zmod_val]
      rfl
    rw [e, ← hS, ← card_insert_of_notMem hσS]
    exact (isNonclassicalPoly_finset_prod_hom (insert σ S) _).comp_hom (toCircleHom p)
  · have h1 := prod_insert_smul_single_add_sum (q := p) hσS hσT 1
    have h0 : ∏ j ∈ insert σ S, (∑ i ∈ T, Pi.single i 1 : Fin N → ZMod p) j = 0 := by
      rw [sum_single_eq_zero_smul_add σ T, prod_insert_smul_single_add_sum hσS hσT, zero_mul]
    simp only [h1, h0, one_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    split_ifs
    · rw [ZMod.val_one, Nat.cast_one, mul_one]
    · rw [ZMod.val_zero, Nat.cast_zero, mul_zero]

end PrimeField

namespace PrimeSquare

open B0057.PrimeSquare

theorem exists_smul_reduceVector_ne_zero {n : ℕ} (d : Fin n → ZMod (p ^ 2)) (hd : d ≠ 0) :
    ∃ c ∈ {c : ZMod (p ^ 2) | c = 1 ∨ c = p}, ∃ d' : Fin n → ZMod (p ^ 2),
      reduceVector p (dvd_pow_self p two_ne_zero) d' ≠ 0 ∧ d = c • d' := by
  by_cases h : reduceVector p (dvd_pow_self p two_ne_zero) d = 0
  · have hj : ∀ j, ∃ y : ZMod (p ^ 2), d j = (p : ZMod (p ^ 2)) * y := fun j =>
      eq_mul_of_castHom_eq_zero (dvd_pow_self p two_ne_zero) (congrFun h j)
    choose y hy using hj
    refine ⟨p, Or.inr rfl, y, fun hy0 => hd ?_, funext fun j => ?_⟩
    · have hz : ∀ j, ∃ z : ZMod (p ^ 2), y j = (p : ZMod (p ^ 2)) * z := fun j =>
        eq_mul_of_castHom_eq_zero (dvd_pow_self p two_ne_zero) (congrFun hy0 j)
      choose z hz using hz
      funext j
      rw [hy j, hz j, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
        Pi.zero_apply]
    · rw [Pi.smul_apply, smul_eq_mul, hy]
  · exact ⟨1, Or.inl rfl, d, h, (one_smul _ _).symm⟩

theorem exists_productFunction (k N : ℕ) (σ : Fin N) (S : Finset (Fin N)) (hσS : σ ∉ S)
    (hS : S.card + 1 = k) (c : ZMod (p ^ 2)) (hc : c ∈ {c : ZMod (p ^ 2) | c = 1 ∨ c = p}) :
    ∃ G : (Fin N → ZMod (p ^ 2)) → ZMod (p ^ 2),
      (fun t => ((0, 0, G t) : ResidueTriple p)) ∈ (family p k).carrier N ∧
      ∀ T : Finset (Fin N), σ ∉ T →
        G (c • Pi.single σ 1 + ∑ j ∈ T, Pi.single j 1) - G (∑ j ∈ T, Pi.single j 1) =
          if S ⊆ T then (p : ZMod (p ^ 2)) else 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ZMod (p ^ 2), u * c = (p : ZMod (p ^ 2)) := by
    rcases hc with hc | hc
    · exact ⟨p, by rw [hc, mul_one]⟩
    · exact ⟨1, by rw [hc, one_mul]⟩
  refine ⟨fun t => u * ∏ j ∈ insert σ S, t j,
    (mem_tripleFamily).2 ⟨(fstSubgroup p N).zero_mem, (sndSubgroup p k N).zero_mem, ?_⟩,
    fun T hσT => ?_⟩
  · show IsNonclassicalPoly k (fun t : Fin N → ZMod (p ^ 2) =>
      toCircleHom (p ^ 2) (u * ∏ j ∈ insert σ S, t j))
    have e : (fun t : Fin N → ZMod (p ^ 2) => toCircleHom (p ^ 2) (u * ∏ j ∈ insert σ S, t j)) =
        fun t => toCircleHom (p ^ 2) (AddMonoidHom.mulLeft u
          (∏ j ∈ insert σ S, Pi.evalAddMonoidHom (fun _ => ZMod (p ^ 2)) j t)) := by
      funext t
      rfl
    rw [e, ← hS, ← card_insert_of_notMem hσS]
    exact ((isNonclassicalPoly_finset_prod_hom (insert σ S) _).comp_hom
      (AddMonoidHom.mulLeft u)).comp_hom (toCircleHom (p ^ 2))
  · have h1 := prod_insert_smul_single_add_sum (q := p ^ 2) hσS hσT c
    have h0 : ∏ j ∈ insert σ S, (∑ i ∈ T, Pi.single i 1 : Fin N → ZMod (p ^ 2)) j = 0 := by
      rw [sum_single_eq_zero_smul_add σ T, prod_insert_smul_single_add_sum hσS hσT, zero_mul]
    simp only [h1, h0, mul_zero, sub_zero, ← mul_assoc, hu]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]

end PrimeSquare

end B0115
