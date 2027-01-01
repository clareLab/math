module

public import B0198.Arithmetic.QuadraticOrder

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem discriminantExponent_mem (a : SquareClass (p.adicCompletion K)) :
    discriminantExponent p a ∈ orderExponents p a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact Nat.sInf_mem (show (orderExponents p (QuotientGroup.mk x)).Nonempty from
    ⟨_, orderExponent_mem p x⟩)

theorem discriminantExponent_one :
    discriminantExponent p 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  change 0 ∈ orderExponents p 1
  refine ⟨1, 0, 1, ?_, rfl, ?_⟩
  · change (1 : p.adicCompletion K) = 1 ^ 2 - 4 * 0
    ring
  · simp

theorem discriminantExponent_le (x : Kˣ) :
    discriminantExponent p (localClass (p.adicCompletion K) (QuotientGroup.mk x)) ≤
      2 * (ord p (Units.mk0 2 (by simp))).toNat + (ord p x % 2).toNat := by
  have he := orderExponent_mem p (localUnit p x)
  rw [localOrd_localUnit] at he
  rw [localClass_mk]
  exact Nat.sInf_le he

theorem discriminantExponent_odd (x : Kˣ) (h : (2 : 𝓞 K) ∉ p.asIdeal) :
    discriminantExponent p (localClass (p.adicCompletion K) (QuotientGroup.mk x)) =
      (ord p x % 2).toNat := by
  have he := discriminantExponent_le p x
  rw [ord_two_at_odd p h, localClass_mk] at he
  rw [localClass_mk]
  have hp := orderExponent_parity p (localUnit p x)
    (discriminantExponent_mem p (QuotientGroup.mk (localUnit p x)))
  rw [localOrd_localUnit] at hp
  change discriminantExponent p (QuotientGroup.mk (localUnit p x)) ≤ _ at he
  change discriminantExponent p (QuotientGroup.mk (localUnit p x)) = _
  omega

theorem discriminantNorm_one (K : Type*) [Field K] [NumberField K] :
    discriminantNorm (1 : SquareClass K) = 1 := by
  have he (v : PrimeIdeal K) :
      localClass (v.adicCompletion K) (1 : SquareClass K) = 1 := by
    change localClass (v.adicCompletion K) (QuotientGroup.mk (1 : Kˣ)) = _
    rw [localClass_mk, map_one]
    rfl
  simp [discriminantNorm, he, discriminantExponent_one]

theorem discriminantExponents : Statements.DiscriminantExponents := by
  intro K _ _
  refine ⟨discriminantNorm_one K, ?_⟩
  intro a
  constructor
  · refine ((ord_support_finite (Units.mk0 (2 : K) (by simp))).union
      (ord_support_finite a)).subset ?_
    intro p hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! h
    have he := discriminantExponent_le p a
    rw [h.1, h.2] at he
    exact hp (Nat.eq_zero_of_le_zero (by simpa using he))
  · intro p
    refine ⟨(discriminantExponent_le p a).trans ?_, discriminantExponent_odd p a⟩
    omega

end B0198.Arithmetic
