module

public import B0192.Criteria.RelativeDerivative

public section

namespace B0192

open MonoidAlgebra

universe u

variable {P G : Type u} [Group P] [Group G] {A : Subgroup P} {t w : P}
  (h : IsHNN A.subtype t (fun _ _ => False))
  (q : P →* G) (hk : q.ker = Subgroup.normalClosure {w})
  (hp : ∀ z : P, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n)
  (k : Type u) [Field k]

include h hk hp

theorem IsHNN.derivative_of_conjugate {b : Subgroup.zpowers t} (hb : IsConj w b.val) :
    Function.Injective (q.comp A.subtype) ∧
      ∃ d : P → MonoidAlgebra k G, (∀ a b, d (a * b) = d a + of k G (q a) * d b) ∧
        d w ≠ 0 := by
  have hu := nonpower_of_isConj hb hp
  have hn : b.val ≠ 1 := fun he => hu 1 2 le_rfl (he.trans (one_pow _).symm)
  obtain ⟨r, hr, ht⟩ := h.lift P A.subtype 1 (by simp)
  have he : q.ker ≤ r.ker := by
    rw [hk, normalClosure_eq_of_isConj hb]
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr ((Subgroup.zpowers_le.mpr
      (show t ∈ r.ker from ht)) b.2)
  constructor
  · intro a c hac
    have hh : a.val * c.val⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact hac
    have hh' := MonoidHom.mem_ker.mp (he hh)
    change r (A.subtype a * (A.subtype c)⁻¹) = 1 at hh'
    rw [map_mul, map_inv, hr, hr, mul_inv_eq_one] at hh'
    exact Subtype.ext hh'
  obtain ⟨d, hd, _, hd'⟩ := h.exists_derivative q (1 : MonoidAlgebra k G)
  refine ⟨d, hd, fun hz => ?_⟩
  have hw : q w = 1 := by
    rw [← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hb' := derivative_conjugate_zero hd hb hw hz
  rcases TreeAction.generator_of_nonpower hn hu b.2 with he | he
  · exact one_ne_zero (hd'.symm.trans (he ▸ hb' : d t = 0))
  have h1 : d 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
  rw [he] at hb'
  have hh := hd t t⁻¹
  rw [mul_inv_cancel, h1, hd', hb', mul_zero, add_zero] at hh
  exact zero_ne_one hh

theorem IsHNN.derivative_of_mixed (ha : IsLocallyIndicable A)
    (hb : IsLocallyIndicable (Subgroup.zpowers t)) (hs : Function.Surjective q)
    (hg : IsLocallyIndicable G) (hl : ∀ a : A, ¬ IsConj w a.val)
    (hr : ∀ b : Subgroup.zpowers t, ¬ IsConj w b.val) :
    Function.Injective (q.comp A.subtype) ∧
      ∃ d : P → MonoidAlgebra k G, (∀ a b, d (a * b) = d a + of k G (q a) * d b) ∧
        d w ≠ 0 := by
  let B := Subgroup.zpowers t
  have h' := h.isAmalgam_zpowers
  obtain ⟨_, hf⟩ := h'.locallyIndicable_quotient A.subtype_injective B.subtype_injective
    ha hb hl hr hp
  let U := A.subtype.range
  let V := B.subtype.range
  have hA (a : A) (he : q a.val = 1) : a.val = 1 := by
    apply hf _ (hk ▸ (show a.val ∈ q.ker from he))
    refine ⟨leftVertex U V 1, ?_⟩
    change leftVertex U V (a.val * 1) = leftVertex U V 1
    rw [mul_one, leftVertex, leftVertex]
    exact congrArg Sum.inl (QuotientGroup.eq.mpr (by
      rw [mul_one, inv_mem_iff]; exact ⟨a, rfl⟩))
  have hB (b : B) (he : q b.val = 1) : b.val = 1 := by
    apply hf _ (hk ▸ (show b.val ∈ q.ker from he))
    refine ⟨rightVertex U V 1, ?_⟩
    change rightVertex U V (b.val * 1) = rightVertex U V 1
    rw [mul_one, rightVertex, rightVertex]
    exact congrArg Sum.inr (QuotientGroup.eq.mpr (by
      rw [mul_one, inv_mem_iff]; exact ⟨b, rfl⟩))
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff]
    exact (Subgroup.eq_bot_iff_forall _).mpr fun a he => Subtype.ext (hA a he)
  obtain ⟨L, hc, hn, hx, _⟩ := h'.exists_cyclically_reduced hl hr
  have hm (x : A × B) (hL : x ∈ L) :
      q (A.subtype x.1) ≠ 1 ∧ q (B.subtype x.2) ≠ 1 :=
    ⟨fun he => (hx x hL).1 (Subtype.ext (hA x.1 he)),
      fun he => (hx x hL).2 (Subtype.ext (hB x.2 he))⟩
  have he := distinct_prefixes_of_factor_injections
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ => (oneRelatorProduct_locallyIndicable h₁ h₂ h₃ h₄).1)
    h' q hs hg L (hk.trans (normalClosure_eq_of_isConj hc)) hm
  rw [← syllablePrefixes_eq] at he
  obtain ⟨d, hd, hd', ht⟩ := h.exists_derivative q (1 - of k G (q t) : MonoidAlgebra k G)
  have hr' (b : B) : d (B.subtype b) = 1 - of k G (q (B.subtype b)) :=
    derivative_on_zpowers hd ht _ b.2
  have hw : q w = 1 := by
    rw [← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact ⟨d, hd, fun hz => derivative_ne_zero_of_nodup hd hd' hr' L hn he
    (derivative_conjugate_zero hd hc hw hz)⟩

end B0192
