module

public import B0199.Moment.Means.EndpointData

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {fr : Shape D d m}
  {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}

section BasePoints

variable [NumberField (controlField fr P₀ P₁)] {rec : GridRecord D m}

theorem basePrime_spec {e e₀ : PrimeIdeal D.F} (h : basePrime fr P₀ P₁ rec e = some e₀) :
    IsEndpointPrime fr P₀ P₁ e₀ ∧
      endpointClass (controlField fr P₀ P₁) e₀ = endpointClass (controlField fr P₀ P₁) e ∧
      ∃ a, padding D m fr.H rec a = some e₀ := by
  classical
  unfold basePrime baseIndex at h
  split_ifs at h with hne
  · rw [Option.bind_some] at h
    have hmem := Finset.min'_mem _ hne
    unfold baseCandidates at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨e', he', hE, hc⟩ := hmem.2
    have hee : e' = e₀ := Option.some_injective _ (he'.symm.trans h)
    subst hee
    exact ⟨hE, hc, _, he'⟩
  · simp at h

theorem basePrime_isSome {a : Fin (paddedLength D fr.H rec.1)} {e : PrimeIdeal D.F}
    (ha : padding D m fr.H rec a = some e) (he : IsEndpointPrime fr P₀ P₁ e) :
    ∃ e₀, basePrime fr P₀ P₁ rec e = some e₀ := by
  classical
  have hne : (baseCandidates fr P₀ P₁ rec
      (endpointClass (controlField fr P₀ P₁) e)).Nonempty := by
    refine ⟨a, ?_⟩
    unfold baseCandidates
    exact Finset.mem_filter.mpr ⟨mem_univ _, e, ha, he, rfl⟩
  have hmem := Finset.min'_mem _ hne
  unfold baseCandidates at hmem
  rw [Finset.mem_filter] at hmem
  obtain ⟨e', he', -, -⟩ := hmem.2
  refine ⟨e', ?_⟩
  unfold basePrime baseIndex
  rw [dite_eq_left hne, Option.bind_some]
  exact he'

theorem basePrime_congr {e e' : PrimeIdeal D.F}
    (h : endpointClass (controlField fr P₀ P₁) e = endpointClass (controlField fr P₀ P₁) e') :
    basePrime fr P₀ P₁ rec e = basePrime fr P₀ P₁ rec e' := by
  unfold basePrime baseIndex
  rw [h]

end BasePoints

theorem ord_one_unit {K : Type} [Field K] [NumberField K] (w : PrimeIdeal K) :
    ord w (1 : Kˣ) = 0 := by
  have h := ord_pow_unit w (1 : Kˣ) 0
  rwa [pow_zero, Nat.cast_zero, zero_mul] at h

theorem primeOver_injective (K : IntermediateField D.F D.L) [NumberField K]
    {e e' : PrimeIdeal D.F} (h : primeOver K e = primeOver K e') : e = e' := by
  have h1 : (primeOver K e).asIdeal.LiesOver e.asIdeal := primeBelow_liesOver_base K _ e
  have h2 : (primeOver K e').asIdeal.LiesOver e'.asIdeal := primeBelow_liesOver_base K _ e'
  rw [h] at h1
  exact IsDedekindDomain.HeightOneSpectrum.ext (h1.over.trans h2.over.symm)

open scoped Classical in
theorem ord_pairUnit (K : IntermediateField D.F D.L) [NumberField K] {A A₀ : PrimeIdeal K}
    (hc : powerClass D.p (primeIntegral A) = powerClass D.p (primeIntegral A₀))
    (w : PrimeIdeal K) :
    ((ord w (pairUnit K A A₀) : ℤ) : ZMod D.p) =
      (if w = A then 1 else 0) - (if w = A₀ then 1 else 0) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  by_cases h : powerClass D.p (primeIntegral A) = powerClass D.p (primeIntegral A₀) ∧ A ≠ A₀
  · have hs := Classical.choose_spec (exists_pair_generator D.p D.prime.out.pos A A₀ h.1)
    have e : pairUnit K A A₀ = Units.mk0 (algebraMap (𝓞 K) K
        (Classical.choose (exists_pair_generator D.p D.prime.out.pos A A₀ h.1)))
        (by simpa using hs.1) := by
      unfold pairUnit
      rw [dite_eq_left h]
    rw [e]
    exact ord_pair_cast D.p A A₀ w _ _ hs.1 (Classical.choose_spec hs.2)
  · have hA : A = A₀ := by
      by_contra hne
      exact h ⟨hc, hne⟩
    have e : pairUnit K A A₀ = 1 := by
      unfold pairUnit
      rw [dite_eq_right h]
    subst hA
    rw [e, ord_one_unit, Int.cast_zero, sub_self]

open scoped Classical in
theorem ord_endpointUnit [NumberField (controlField fr P₀ P₁)] {rec : GridRecord D m}
    {e e₀ : PrimeIdeal D.F} (h : basePrime fr P₀ P₁ rec e = some e₀)
    (w : PrimeIdeal (controlField fr P₀ P₁)) :
    ((ord w (endpointUnit fr P₀ P₁ rec e) : ℤ) : ZMod D.p) =
      (if w = primeOver (controlField fr P₀ P₁) e then 1 else 0) -
        (if w = primeOver (controlField fr P₀ P₁) e₀ then 1 else 0) := by
  have hc := (basePrime_spec h).2.1
  unfold endpointUnit
  rw [h]
  exact ord_pairUnit _ hc.symm w

section Transfer

variable {M : Type} [AddCommGroup M] (T : IntermediateField D.F D.L)
  [Fintype (Gal(D.L/D.F) ⧸ T.fixingSubgroup)]
  {r : Gal(D.L/D.F) ⧸ T.fixingSubgroup → Gal(D.L/D.F)} {act : Gal(D.L/D.F) → M → M}

theorem act_sub' (hact : IsDistribAction act) (g : Gal(D.L/D.F)) (X Y : M) :
    act g (X - Y) = act g X - act g Y := by
  have h := hact.2.2 g (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem kummerTransfer_sub (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hact : IsDistribAction act) (hM : ∀ X : M, D.p • X = 0)
    (hr : IsTransversal T.fixingSubgroup r) (u v : Tˣ) (z : M) (g : Gal(D.L/D.F)) :
    kummerTransfer T r act (algebraMap T D.L u.val) z g -
        kummerTransfer T r act (algebraMap T D.L v.val) z g =
      kummerTransfer T r act (algebraMap T D.L (u * v⁻¹).val) z g := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  unfold kummerTransfer corestriction
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← act_sub' hact]
  congr 1
  beta_reduce
  have hh := cosetFactor_mem hr g c
  have hx : ∀ w : Tˣ, algebraMap T D.L w.val ≠ 0 := fun w => (map_ne_zero _).mpr w.ne_zero
  have hfix : ∀ w : Tˣ, (cosetFactor T.fixingSubgroup r g c) (algebraMap T D.L w.val) =
      algebraMap T D.L w.val := fun w => fixing_fixes T hh w.val.2
  have hz : (cosetFactor T.fixingSubgroup r g c) (zetaL D : D.L) = zetaL D :=
    fixing_fixes T hh hζT
  have e1 : algebraMap T D.L (u * v⁻¹).val * algebraMap T D.L v.val = algebraMap T D.L u.val := by
    rw [← map_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have e2 := kummerValue_mul_left hζ (hx (u * v⁻¹)) (hx v) hz (hfix _) (hfix v)
  rw [e1] at e2
  rw [e2]
  have h3 := val_add_nsmul' hM (kummerValue (algebraMap T D.L (u * v⁻¹).val)
    (cosetFactor T.fixingSubgroup r g c)) (kummerValue (algebraMap T D.L v.val)
    (cosetFactor T.fixingSubgroup r g c)) z
  rw [h3, add_sub_cancel_right]

theorem kummerTransfer_one (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hact : IsDistribAction act) (hM : ∀ X : M, D.p • X = 0)
    (hr : IsTransversal T.fixingSubgroup r) (z : M) (g : Gal(D.L/D.F)) :
    kummerTransfer T r act (algebraMap T D.L (1 : Tˣ).val) z g = 0 := by
  have h := kummerTransfer_sub T hζ hζT hact hM hr 1 1 z g
  rw [sub_self, mul_inv_cancel] at h
  exact h.symm

theorem kummerTransfer_inv (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hact : IsDistribAction act) (hM : ∀ X : M, D.p • X = 0)
    (hr : IsTransversal T.fixingSubgroup r) (u : Tˣ) (z : M) (g : Gal(D.L/D.F)) :
    kummerTransfer T r act (algebraMap T D.L (u⁻¹).val) z g =
      -kummerTransfer T r act (algebraMap T D.L u.val) z g := by
  have h := kummerTransfer_sub T hζ hζT hact hM hr 1 u z g
  rw [one_mul, kummerTransfer_one T hζ hζT hact hM hr, zero_sub] at h
  exact h.symm

end Transfer

end B0199.Moment.Means
