module

public import B0198.Statements.Main
public import B0198.Arithmetic.HilbertReciprocity

public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Finset
open scoped Classical

theorem quadraticNorm_mul_sq {k : Type} [Field k] (x c t : k) (ht : t ≠ 0) :
    quadraticNorm (x * t ^ 2) c ↔ quadraticNorm x c := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u, v * t, by rw [h]; ring⟩
  · rintro ⟨u, v, h⟩
    refine ⟨u, v / t, ?_⟩
    rw [h]
    field_simp

theorem quadraticNorm_out {k : Type} [Field k] (x : kˣ) (c : k) :
    quadraticNorm (Quotient.out (QuotientGroup.mk x : SquareClass k)).val c ↔
      quadraticNorm x.val c := by
  obtain ⟨⟨_, y, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul ((powMonoidHom 2 : kˣ →* kˣ).range) x
  rw [hh]
  simp only [Units.val_mul, powMonoidHom_apply, Units.val_pow_eq_pow_val]
  exact quadraticNorm_mul_sq _ _ _ (Units.ne_zero y)

theorem localSign_localClass {K : Type} [Field K] (k : Type) [Field k] [Algebra K k]
    (a : SquareClass K) : localSign (localClass k a) =
      if quadraticNorm (algebraMap K k (Quotient.out a).val) (-1) then 1 else -1 := by
  unfold localSign localClass
  rw [if_congr (quadraticNorm_out _ _) rfl rfl]
  rfl

def binarySign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun z := if z.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨i, rfl⟩ : ∃ i : ZMod 2, Multiplicative.ofAdd i = x := ⟨x.toAdd, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j : ZMod 2, Multiplicative.ofAdd j = y := ⟨y.toAdd, rfl⟩
    fin_cases i <;> fin_cases j <;> rfl

theorem binarySign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    binarySign (Multiplicative.ofAdd (∑ i ∈ s, f i)) =
      ∏ i ∈ s, binarySign (Multiplicative.ofAdd (f i)) := by
  rw [ofAdd_sum, map_prod]

theorem localSign_finite {K : Type} [Field K] [NumberField K] (a : SquareClass K)
    (p : PrimeIdeal K) : localSign (localClass (p.adicCompletion K) a) =
      binarySign (Multiplicative.ofAdd (hilbertSymbol (Quotient.out a) (-1) (.inl p))) := by
  rw [localSign_localClass]
  simp only [hilbertSymbol, localNorm, Units.val_neg, Units.val_one, map_neg, map_one]
  split_ifs <;> rfl

theorem localSign_infinite {K : Type} [Field K] [NumberField K] (a : SquareClass K)
    (w : InfinitePlace K) : localSign (localClass w.Completion a) =
      binarySign (Multiplicative.ofAdd (hilbertSymbol (Quotient.out a) (-1) (.inr w))) := by
  rw [localSign_localClass]
  simp only [hilbertSymbol, localNorm, Units.val_neg, Units.val_one, map_neg, map_one]
  split_ifs <;> rfl

theorem units_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

theorem eq_mul_of_mul_mul_eq_one {a b c : ℤˣ} (h : a * b * c = 1) : a = b * c :=
  calc a = a * (b * c) * (b * c) := by rw [mul_assoc, units_mul_self, mul_one]
    _ = b * c := by rw [← mul_assoc a b c, h, one_mul]

theorem reciprocity_sign {K : Type} [Field K] [NumberField K] (a : SquareClass K)
    (T : Finset (PrimeIdeal K))
    (hT : ∀ p : PrimeIdeal K, p ∉ T → hilbertSymbol (Quotient.out a) (-1) (.inl p) = 0) :
    (∏ p ∈ T, localSign (localClass (p.adicCompletion K) a)) *
      ∏ w : InfinitePlace K, localSign (localClass w.Completion a) = 1 := by
  obtain ⟨-, hsum⟩ := quadraticReciprocity K (Quotient.out a) (-1)
  have hsupp : Function.support (hilbertSymbol (Quotient.out a) (-1)) ⊆
      ↑(T.disjSum (Finset.univ : Finset (InfinitePlace K))) := by
    intro v hv
    rcases v with p | w
    · have : p ∈ T := by
        by_contra h
        exact hv (hT p h)
      simpa using this
    · simp
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_disjSum] at hsum
  have h := congrArg (fun z => binarySign (Multiplicative.ofAdd z)) hsum
  simp only [ofAdd_add, ofAdd_zero, map_mul, map_one, binarySign_sum] at h
  rw [← h]
  congr 1
  · exact prod_congr rfl fun p _ => localSign_finite a p
  · exact prod_congr rfl fun w _ => localSign_infinite a w

theorem global_eq_signAt (w : RootNumbers) (hp : RootProduct w) (hg : RootGood w)
    {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (hS : Covers E S) (a : SquareClass F) :
    w.global F (quadraticTwist E a) = signAt w E S (localize S a) := by
  obtain ⟨hfin, -⟩ := quadraticReciprocity F (Quotient.out a) (-1)
  let B : Finset (PrimeIdeal F) :=
    (hfin.preimage (Sum.inl_injective.injOn)).toFinset
  let T := S ∪ B
  have hT : ∀ p : PrimeIdeal F, p ∉ T →
      hilbertSymbol (Quotient.out a) (-1) (.inl p) = 0 := by
    intro p hp
    by_contra h
    exact hp (mem_union_right _ (by simpa [B] using h))
  have hloc : ∀ p : PrimeIdeal F, p ∉ T →
      localSign (localClass (p.adicCompletion F) a) = 1 := by
    intro p hpT
    rw [localSign_finite, hT p hpT]
    rfl
  have hgood : ∀ p : PrimeIdeal F, p ∉ S →
      w.finite F E p (localClass (p.adicCompletion F) a) =
        localSign (localClass (p.adicCompletion F) a) := by
    intro p hpS
    exact hg F E p (fun h2 => hpS (hS.1 p h2)) (hS.2 p hpS) _
  rw [hp F E a]
  have hprod : (∏ᶠ p : PrimeIdeal F, w.finite F E p (localClass (p.adicCompletion F) a)) =
      ∏ p ∈ T, w.finite F E p (localClass (p.adicCompletion F) a) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro p hpm
    by_contra hpT
    apply hpm
    show w.finite F E p (localClass (p.adicCompletion F) a) = 1
    rw [hgood p (fun h => hpT (mem_union_left _ h)), hloc p hpT]
  rw [hprod]
  have hsplit : ∏ p ∈ T, w.finite F E p (localClass (p.adicCompletion F) a) =
      (∏ p ∈ S, w.finite F E p (localClass (p.adicCompletion F) a)) *
        ∏ p ∈ T \ S, localSign (localClass (p.adicCompletion F) a) := by
    rw [← prod_sdiff (subset_union_left : S ⊆ T), mul_comm]
    congr 1
    exact prod_congr rfl fun p hp => hgood p (mem_sdiff.mp hp).2
  rw [hsplit]
  have hrec := reciprocity_sign a T hT
  rw [← prod_sdiff (subset_union_left : S ⊆ T)] at hrec
  simp only [signAt, localize]
  rw [prod_mul_distrib, prod_mul_distrib, prod_coe_sort S
    (fun p => w.finite F E p (localClass (p.adicCompletion F) a)),
    prod_coe_sort S (fun p => localSign (localClass (p.adicCompletion F) a)),
    eq_mul_of_mul_mul_eq_one hrec]
  ac_rfl

end B0198.Twists
