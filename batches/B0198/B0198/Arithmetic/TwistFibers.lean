module

public import B0198.Arithmetic.IdealParity
public import B0198.Arithmetic.DiscriminantBound

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

private theorem mul_eq_iff {G : Type*} [Group G] (x y z : G) : x * y = z ↔ y = x⁻¹ * z :=
  eq_inv_mul_iff_mul_eq.symm

theorem exists_generatorClass_iff (hS : outsidePrincipal S) (I : IntegralIdeal K)
    (ξ : LocalClasses S) :
    (∃ b : SquareClass K, outsideParity S b = outsideParity S (generatorClass hS I) ∧
      localize S b = ξ) ↔ rayLocalization hS I = cosetHom (localUnits S) ξ := by
  rw [exists_localization_iff S hS]
  change _ ↔ cosetHom (localUnits S) (localize S (generatorClass hS I)) = _
  rw [cosetHom_eq, mem_localUnits hS]
  exact exists_congr fun u =>
    mul_eq_iff (localize S (generatorClass hS I)) (localize S (QuotientGroup.mk u.val)) ξ

noncomputable def idealsWithLocalClass (hS : outsidePrincipal S) (ξ : LocalClasses S) (Y : ℝ) :
    Finset (IntegralIdeal K) :=
  (idealsUpTo K Y).filter fun I => isOutsideSquarefree S I ∧
    rayLocalization hS I = cosetHom (localUnits S) ξ

theorem mem_idealsWithLocalClass (hS : outsidePrincipal S) (ξ : LocalClasses S) {Y : ℝ}
    (hy : 0 ≤ Y) (I : IntegralIdeal K) :
    I ∈ idealsWithLocalClass hS ξ Y ↔ idealNorm I ≤ Y ∧ isOutsideSquarefree S I ∧
      rayLocalization hS I = cosetHom (localUnits S) ξ := by
  rw [idealsWithLocalClass, mem_filter, mem_idealsUpTo hy]

theorem twistCount_eq_card (hS : outsidePrincipal S)
    (ht : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) :
    ∃ c : ℕ, 0 < c ∧ ∀ (ξ : LocalClasses S) (X : ℕ),
      twistCount S {ξ} X =
        (idealsWithLocalClass hS ξ (X * localWeight S ξ)).card * (c : ℝ) := by
  obtain ⟨c, hc, hcard⟩ := support_fiber_card S
  choose I hI he hn using exists_outsideIdeal hS ht
  refine ⟨c, hc, ?_⟩
  intro ξ X
  let s := idealsWithLocalClass hS ξ (X * localWeight S ξ)
  let t := (finiteDiscriminantSublevels K X).toFinset.filter fun x => localize S x = ξ
  have hw := localWeight_pos S ξ
  have hs (J : IntegralIdeal K) := mem_idealsWithLocalClass hS ξ
    (mul_nonneg (Nat.cast_nonneg X) hw.le) J
  have hm (x : SquareClass K) : x ∈ t ↔ discriminantNorm x ≤ X ∧ localize S x = ξ := by
    simp [t]
  have hi (x : SquareClass K) (hx : x ∈ t) : I x ∈ s := by
    obtain ⟨hd, hl⟩ := (hm x).mp hx
    refine (hs _).mpr ⟨?_, hI x, (exists_generatorClass_iff hS _ _).mp ⟨x, (he x).symm, hl⟩⟩
    rw [hn, hl]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hw.le
  have count (J : IntegralIdeal K) (hj : J ∈ s) :
      (t.filter fun x => I x = J).card = c := by
    obtain ⟨hd, hj', hl⟩ := (hs J).mp hj
    have e : (↑(t.filter fun x => I x = J) : Set (SquareClass K)) =
        {x | outsideParity S x = outsideParity S (generatorClass hS J) ∧ localize S x = ξ} := by
      ext x
      rw [mem_coe, mem_filter, hm]
      constructor
      · rintro ⟨⟨_, hx⟩, rfl⟩
        exact ⟨(he x).symm, hx⟩
      · rintro ⟨hx, hx'⟩
        have hij := generatorClass_injective hS (hI x) hj' ((he x).trans hx)
        refine ⟨⟨?_, hx'⟩, hij⟩
        rw [← hij, hn, hx', mul_le_mul_iff_left₀ hw] at hd
        exact Nat.cast_le.mp hd
    have ec := congrArg Set.ncard e
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at ec
    exact ec.trans ((hcard (generatorClass hS J) ξ).trans
      (ite_eq_left ((exists_generatorClass_iff hS J ξ).mpr hl)))
  have eq : t.card = s.card * c := by
    rw [card_eq_sum_card_fiberwise (f := I) (t := s) hi,
      sum_congr rfl count, sum_const, smul_eq_mul]
  rw [twistCount_filter S {ξ} X (finiteDiscriminantSublevels K X)]
  simp only [Set.mem_singleton_iff]
  change (t.card : ℝ) = (s.card : ℝ) * c
  rw [eq, Nat.cast_mul]

end B0198.Arithmetic
