module

public import B0178.Configuration.PrismAvoidance
public import B0178.Valuation.Transversal

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}

abbrev PrismRung (N : ℕ) := {i // ¬ IsMissing N i}

theorem rungParam_ne (N : ℕ) (i : Fin (prismSize N)) : ∃ k : RungParam N, k.val ≠ i := by
  by_cases hi : i.val = 0
  · have hs : 2 < prismSize N := by unfold prismSize; omega
    exact ⟨⟨⟨2, hs⟩, by simp [IsMissing]⟩, fun h => by
      have hh := congrArg Fin.val h
      simp [hi] at hh⟩
  · exact ⟨⟨prismZero N, not_isMissing_prismZero N, by simp [prismZero]⟩,
      fun h => hi (congrArg Fin.val h.symm)⟩

theorem exists_slope_rung (i : PrismRung N) :
    ∃ (q : RungParam N) (a : K),
      HasSlope (prismValue (l := l) (rung i)) (.inl q) a ∧ a ≠ 0 := by
  by_cases h : i.val = prismOne N
  · obtain ⟨k, -⟩ := rungParam_ne N i.val
    exact ⟨k, _, hasSlope_rung_rung i k, by simp [h, prismSign_one_ne_zero]⟩
  · let k : RungParam N := ⟨i.val, i.property, fun hi => h (Fin.ext hi)⟩
    exact ⟨k, _, hasSlope_rung_rung i k, by simp [h, k]⟩

theorem exists_slope_rung_ne {i j : PrismRung N} (h : i ≠ j) :
    ∃ (q : RungParam N) (a b : K), HasSlope (prismValue (l := l) (rung i)) (.inl q) a ∧
      HasSlope (prismValue (l := l) (rung j)) (.inl q) b ∧ a ≠ b := by
  have hn : i.val ≠ j.val := fun he => h (Subtype.ext he)
  by_cases hi : i.val = prismOne N
  · obtain ⟨k, hk⟩ := rungParam_ne N j.val
    have hj : j.val ≠ prismOne N := fun he => hn (hi.trans he.symm)
    refine ⟨k, _, _, hasSlope_rung_rung i k, hasSlope_rung_rung j k, ?_⟩
    simp [hi, hj, hk.symm, prismSign_one_ne_zero]
  by_cases hj : j.val = prismOne N
  · obtain ⟨k, hk⟩ := rungParam_ne N i.val
    refine ⟨k, _, _, hasSlope_rung_rung i k, hasSlope_rung_rung j k, ?_⟩
    simp [hi, hj, hk.symm, Ne.symm (prismSign_one_ne_zero (K := K) k.val)]
  let k : RungParam N := ⟨i.val, i.property, fun he => hi (Fin.ext he)⟩
  exact ⟨k, _, _, hasSlope_rung_rung i k, hasSlope_rung_rung j k,
    by simp [hi, hj, k, hn.symm]⟩

theorem hasSlope_rung (i : PrismRung N) (q : PrismParam N) :
    ∃ a : K, HasSlope (prismValue (l := l) (rung i)) q a := by
  cases q with
  | inl k => exact ⟨_, hasSlope_rung_rung i k⟩
  | inr c => exact ⟨_, hasSlope_rung_base i c⟩

theorem IsPrismAssignment.power_ne (ht : IsPrismAssignment l t)
    (q : PrismParam N) (k : Fin ((chainKinds l).length - 1)) (x : PrismPoint N l)
    {a : K} (hx : HasSlope (prismValue x) q a) :
    prismValue (power q k) t ≠ prismValue x t := by
  have he := ht.power_ne_sub q k A x (hasSlope_A q) hx
  rwa [show prismValue (l := l) A t = 0 from rfl, sub_zero] at he

theorem IsPrismAssignment.power_ne_power (ht : IsPrismAssignment l t)
    (q q' : PrismParam N) (k k' : Fin ((chainKinds l).length - 1))
    (h : power q k ≠ power q' k') :
    prismValue (power q k) t ≠ prismValue (power q' k') t := by
  by_cases hq : q' = q
  · subst q'
    have hne : k ≠ k' := fun he => h (he ▸ rfl)
    have hlt : ∀ a b : Fin ((chainKinds l).length - 1), a < b →
        t q ^ powerExponent a ≠ t q ^ powerExponent b := by
      intro a b hab he
      have hh := powerExponent_strictMono l hab
      have hb := (powerExponent_bounds ht.prime.one_lt.le b).2
      have hn := ne_zero_of_pow_eq_one ht.prime.ne_zero (ht.roots q).1
      apply (ht.roots q).2
      apply eq_one_of_pow_eq_one_of_pow_eq_one (e := powerExponent b - powerExponent a)
        ht.prime (by omega) (by omega) (ht.roots q).1
      apply mul_right_cancel₀ (pow_ne_zero (powerExponent a) hn)
      rw [← pow_add, Nat.sub_add_cancel hh.le, one_mul, he]
    rcases lt_or_gt_of_ne hne with hk | hk
    · exact hlt _ _ hk
    · exact (hlt _ _ hk).symm
  · apply ht.power_ne q k _ (a := 0)
    intro x u v
    simp [prismValue, prismAssignment, hq]

end B0178
