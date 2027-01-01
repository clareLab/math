module

public import B0198.Moment.Defs
public import B0198.Arithmetic.PowerClasses

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic NumberField

variable {D : Datum}

theorem outsidePrincipal_of_isEnlargedSet {S' : Finset (PrimeIdeal D.F)}
    (hS : IsEnlargedSet D S') : outsidePrincipal S' := by
  classical
  intro p hp
  let e : D.F ≃+* (⊥ : IntermediateField D.F D.L) :=
    (IntermediateField.botEquiv D.F D.L).symm.toRingEquiv
  let eO : 𝓞 D.F ≃+* 𝓞 (⊥ : IntermediateField D.F D.L) := RingOfIntegers.mapRingEquiv e
  have hcoe : ∀ x : 𝓞 D.F, ((eO x : 𝓞 (⊥ : IntermediateField D.F D.L)) :
      (⊥ : IntermediateField D.F D.L)) =
        algebraMap D.F (⊥ : IntermediateField D.F D.L) (x : D.F) :=
    fun x => IntermediateField.botEquiv_symm (x : D.F)
  have hback : ∀ I : Ideal (𝓞 D.F), (I.map eO).map eO.symm = I := fun I => by
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ eO.bijective]
  have hI : p.asIdeal.map eO ≠ ⊥ := by
    intro h
    apply p.ne_bot
    rw [← hback p.asIdeal, h, Ideal.map_bot]
  obtain ⟨J, hJ0, hJprime, hprinc⟩ := hS.2.1 ⊥ (Or.inl rfl) _ hI
  obtain ⟨y, hy⟩ := hprinc.principal
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Ideal (𝓞 D.F), J₀ = J.map eO.symm := ⟨_, rfl⟩
  have hJ₀0 : J₀ ≠ ⊥ := by
    intro h
    apply hJ0
    have e1 : J₀.map eO = J := by
      rw [hJ₀, Ideal.map_symm, Ideal.map_comap_of_surjective _ eO.surjective]
    rw [← e1, h, Ideal.map_bot]
  have hprod : p.asIdeal * J₀ = Ideal.span {eO.symm y} := by
    have h1 := congrArg (Ideal.map eO.symm) hy
    rw [Ideal.map_mul, hback, ← hJ₀] at h1
    rw [h1, show (Submodule.span (𝓞 (⊥ : IntermediateField D.F D.L)) {y} :
        Ideal (𝓞 (⊥ : IntermediateField D.F D.L))) = Ideal.span {y} from rfl, Ideal.map_span,
      Set.image_singleton]
  have hx0 : eO.symm y ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mul_eq_bot] at hprod
    rcases hprod with h | h
    · exact p.ne_bot h
    · exact hJ₀0 h
  refine ⟨Units.mk0 (algebraMap (𝓞 D.F) D.F (eO.symm y)) (by simpa using hx0), fun q hq => ?_⟩
  have hnd : ¬ q.asIdeal ∣ J₀ := by
    intro hd
    have hle : J ≤ q.asIdeal.map eO := by
      have e1 : J₀.map eO = J := by
        rw [hJ₀, Ideal.map_symm, Ideal.map_comap_of_surjective _ eO.surjective]
      rw [← e1]
      exact Ideal.map_mono (Ideal.le_of_dvd hd)
    have hqp : (q.asIdeal.map eO).IsPrime := by
      have := q.isPrime
      exact Ideal.map_isPrime_of_equiv eO
    obtain ⟨p', hp', hsub⟩ := hJprime (q.asIdeal.map eO) hqp hle
    have hle' : p'.asIdeal ≤ q.asIdeal := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := hsub x hx
      have hz' : z = eO x := by
        apply RingOfIntegers.ext
        rw [hcoe]
        exact hzx
      rw [hz'] at hz
      have h2 := (Ideal.mem_map_of_equiv eO (eO x)).mp hz
      obtain ⟨w, hw, hwx⟩ := h2
      rw [eO.injective hwx] at hw
      exact hw
    have e2 : p' = q := IsDedekindDomain.HeightOneSpectrum.ext
      (p'.isMaximal.eq_of_le q.isPrime.ne_top hle')
    exact hq (e2 ▸ hp')
  rw [ord_integral q _ hx0, ← hprod, multiplicity_mul q.prime
    (FiniteMultiplicity.of_prime_left q.prime (by
      rw [hprod]
      exact fun h => hx0 (Ideal.span_singleton_eq_bot.mp h))),
    multiplicity_eq_zero_of_not_dvd hnd, add_zero, prime_multiplicity]
  split <;> simp

theorem exists_oddSupport_eq {S' : Finset (PrimeIdeal D.F)} (hS : IsEnlargedSet D S')
    (U : Finset (PrimeIdeal D.F)) (hU : ∀ p ∈ U, p ∉ S') :
    ∃ a : SquareClass D.F, oddSupport S' a = ↑U := by
  classical
  obtain ⟨x, hx⟩ := (outsidePrincipal_of_isEnlargedSet hS).exists_ord
    (fun q => if q ∈ U then 1 else 0) ((U.finite_toSet).subset fun q hq => by
      by_contra h
      exact hq (ite_eq_right h))
  refine ⟨QuotientGroup.mk x, ?_⟩
  obtain ⟨z, hz⟩ := (squareClass_eq x (Quotient.out (QuotientGroup.mk x : SquareClass D.F))).mp
    (QuotientGroup.out_eq' _).symm
  ext q
  have hmul : ∀ u v : D.Fˣ, ord q (u * v) = ord q u + ord q v := fun u v => by
    unfold ord
    rw [map_mul, toAdd_mul, neg_add]
  have hord : ord q (Quotient.out (QuotientGroup.mk x : SquareClass D.F)) =
      ord q x + 2 * ord q z := by
    rw [hz, hmul, ← zpow_natCast, ord_zpow, Nat.cast_ofNat]
  change (q ∉ S' ∧ ¬ Even (ord q (Quotient.out (QuotientGroup.mk x : SquareClass D.F)))) ↔ q ∈ U
  rw [hord, Int.even_add, iff_true_intro (even_two_mul (ord q z)), iff_true]
  constructor
  · rintro ⟨hq, hodd⟩
    have hv : ord q x = if q ∈ U then 1 else 0 := hx q hq
    by_contra h
    rw [hv, ite_eq_right h] at hodd
    exact hodd ⟨0, rfl⟩
  · intro hq
    refine ⟨hU q hq, ?_⟩
    have hv : ord q x = if q ∈ U then 1 else 0 := hx q (hU q hq)
    rw [hv, ite_eq_left hq]
    exact Int.not_even_one

end B0198.Moment
