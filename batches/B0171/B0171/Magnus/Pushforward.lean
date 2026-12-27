module

public import B0171.Magnus.Map

@[expose] public section

namespace B0171

open B0096

noncomputable section

namespace LargeMonoidAlgebra

variable {R M M' : Type*} [Ring R] [Monoid M] [Monoid M'] [HasFiniteFactorisations M]
  [HasFiniteFactorisations M'] (e : M →* M')

open Classical in
def pushforward (f : LargeMonoidAlgebra R M) : LargeMonoidAlgebra R M' :=
  ofCoeff fun m' => if h : ∃ m, e m = m' then f.coeff h.choose else 0

variable {e}

omit [HasFiniteFactorisations M] [HasFiniteFactorisations M'] in
theorem coeff_pushforward_apply (he : Function.Injective e) (f : LargeMonoidAlgebra R M)
    (m : M) : (pushforward e f).coeff (e m) = f.coeff m := by
  have h : ∃ m₀, e m₀ = e m := ⟨m, rfl⟩
  rw [pushforward, coeff_ofCoeff, dite_eq_left h, he h.choose_spec]

omit [HasFiniteFactorisations M] [HasFiniteFactorisations M'] in
theorem coeff_pushforward_of_notMem (f : LargeMonoidAlgebra R M) {m' : M'}
    (h : ∀ m, e m ≠ m') : (pushforward e f).coeff m' = 0 := by
  rw [pushforward, coeff_ofCoeff, dite_eq_right (fun ⟨m, hm⟩ => h m hm)]

theorem pushforward_mul (he : Function.Injective e) (f g : LargeMonoidAlgebra R M) :
    pushforward e (f * g) = pushforward e f * pushforward e g := by
  classical
  ext m'
  by_cases hm : ∃ m, e m = m'
  · obtain ⟨m, rfl⟩ := hm
    rw [coeff_pushforward_apply he, coeff_mul, coeff_mul]
    have himg : (factorisations m).image (Prod.map e e) ⊆ factorisations (e m) := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
      rw [mem_factorisations] at hr ⊢
      rw [Prod.map_fst, Prod.map_snd, ← map_mul, hr]
    have hvan : ∀ q ∈ factorisations (e m), q ∉ (factorisations m).image (Prod.map e e) →
        (pushforward e f).coeff q.1 * (pushforward e g).coeff q.2 = 0 := by
      intro q hq hq'
      by_cases h1 : ∃ a, e a = q.1
      · by_cases h2 : ∃ b, e b = q.2
        · obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          refine absurd (Finset.mem_image.2 ⟨(a, b), mem_factorisations.2 (he ?_), ?_⟩) hq'
          · rw [map_mul, ha, hb]
            exact mem_factorisations.1 hq
          · exact Prod.ext ha hb
        · push Not at h2
          rw [coeff_pushforward_of_notMem g h2, mul_zero]
      · push Not at h1
        rw [coeff_pushforward_of_notMem f h1, zero_mul]
    have hinj : Set.InjOn (Prod.map e e) (factorisations m : Set (M × M)) :=
      fun q _ r _ hqr => Prod.ext (he (congrArg Prod.fst hqr)) (he (congrArg Prod.snd hqr))
    rw [← Finset.sum_subset himg hvan, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Prod.map_fst, Prod.map_snd, coeff_pushforward_apply he, coeff_pushforward_apply he]
  · push Not at hm
    rw [coeff_pushforward_of_notMem _ hm, coeff_mul]
    refine (Finset.sum_eq_zero fun q hq => ?_).symm
    by_cases h1 : ∃ a, e a = q.1
    · by_cases h2 : ∃ b, e b = q.2
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        refine absurd ?_ (hm (a * b))
        rw [map_mul, ha, hb]
        exact mem_factorisations.1 hq
      · push Not at h2
        rw [coeff_pushforward_of_notMem g h2, mul_zero]
    · push Not at h1
      rw [coeff_pushforward_of_notMem f h1, zero_mul]

omit [HasFiniteFactorisations M] [HasFiniteFactorisations M'] in
theorem pushforward_single (he : Function.Injective e) (a : M) (r : R) :
    pushforward e (single a r) = single (e a) r := by
  classical
  ext m'
  by_cases hm : ∃ m, e m = m'
  · obtain ⟨m, rfl⟩ := hm
    rw [coeff_pushforward_apply he, coeff_single, coeff_single]
    by_cases h : m = a
    · simp [h]
    · simp [h, he.ne h]
  · push Not at hm
    rw [coeff_pushforward_of_notMem _ hm, coeff_single, ite_eq_right (Ne.symm (hm a))]

omit [HasFiniteFactorisations M] [HasFiniteFactorisations M'] in
theorem pushforward_one (he : Function.Injective e) :
    pushforward e (1 : LargeMonoidAlgebra R M) = 1 := by
  classical
  have h1 : (1 : LargeMonoidAlgebra R M) = single 1 1 := by
    ext m
    rw [coeff_one, coeff_single]
  rw [h1, pushforward_single he, map_one]
  ext m
  rw [coeff_one, coeff_single]

def pushforwardRingHom (he : Function.Injective e) :
    LargeMonoidAlgebra R M →+* LargeMonoidAlgebra R M' where
  toFun := pushforward e
  map_one' := pushforward_one he
  map_mul' := pushforward_mul he
  map_zero' := by
    ext m'
    by_cases hm : ∃ m, e m = m'
    · obtain ⟨m, rfl⟩ := hm
      rw [coeff_pushforward_apply he]
      rfl
    · push Not at hm
      rw [coeff_pushforward_of_notMem _ hm]
      rfl
  map_add' f g := by
    ext m'
    by_cases hm : ∃ m, e m = m'
    · obtain ⟨m, rfl⟩ := hm
      rw [coeff_add, coeff_pushforward_apply he, coeff_pushforward_apply he,
        coeff_pushforward_apply he, coeff_add]
    · push Not at hm
      rw [coeff_add, coeff_pushforward_of_notMem _ hm, coeff_pushforward_of_notMem _ hm,
        coeff_pushforward_of_notMem _ hm, add_zero]

theorem pushforwardRingHom_apply (he : Function.Injective e) (f : LargeMonoidAlgebra R M) :
    pushforwardRingHom he f = pushforward e f := rfl

omit [HasFiniteFactorisations M] [HasFiniteFactorisations M'] in
theorem pushforward_injective (he : Function.Injective e) :
    Function.Injective (pushforward (R := R) e) := by
  intro f g h
  ext m
  rw [← coeff_pushforward_apply he f, ← coeff_pushforward_apply he g, h]

end LargeMonoidAlgebra

end

end B0171
