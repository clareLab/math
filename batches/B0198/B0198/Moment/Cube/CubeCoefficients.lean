module

public import B0198.Moment.Cube.CubeDivisibility

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section Generic

variable {k : ℕ} {M : Type} [AddCommGroup M]

theorem sum_characterSign_evaluation (t : (Fin k → ZMod 2) → M) (e : Fin k → ZMod 2) :
    ∑ δ, characterSign δ e • evaluationAtSigns δ t = ((2 : ℤ) ^ k) • t e := by
  unfold evaluationAtSigns
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h : ∀ e' : Fin k → ZMod 2,
      ∑ δ : Fin k → Bool, (characterSign δ e * characterSign δ e') • t e' =
        if e' = e then ((2 : ℤ) ^ k) • t e' else 0 := by
    intro e'
    rw [← Finset.sum_smul]
    simp_rw [← characterSign_add]
    rw [sum_characterSign_left]
    by_cases he : e' = e
    · subst he
      have hz : e' + e' = 0 := by
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod_two_cases (e' i) with h | h <;> rw [h] <;> decide
      simp [hz]
    · have : e + e' ≠ 0 := by
        intro h0
        apply he
        funext i
        have := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        rcases zmod_two_cases (e i) with h1 | h1 <;> rcases zmod_two_cases (e' i) with h2 | h2 <;>
          simp_all
      simp [he, this]
  rw [Finset.sum_congr rfl fun e' _ => h e', Finset.sum_ite_eq']
  simp

theorem monomialCoefficient_sub (I : Finset (Fin k)) (a b : (Fin k → ZMod 2) → M) :
    monomialCoefficient I (fun e => a e - b e) =
      monomialCoefficient I a - monomialCoefficient I b := by
  unfold monomialCoefficient
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem eq_of_monomialCoefficient {a b : (Fin k → ZMod 2) → M}
    (h : ∀ I, monomialCoefficient I a = monomialCoefficient I b) : a = b := by
  have := eq_zero_of_monomialCoefficient (fun e => a e - b e) fun I => by
    rw [monomialCoefficient_sub, h, sub_self]
  funext e
  exact sub_eq_zero.mp (congrFun this e)

theorem expansion_monomialCoefficient (t : (Fin k → ZMod 2) → M) :
    expansion (fun I => monomialCoefficient I t) = t :=
  eq_of_monomialCoefficient fun I => monomialCoefficient_expansion _ I

theorem eq_zero_of_monomialCoefficient_ne {t : (Fin k → ZMod 2) → M}
    (h : ∀ I : Finset (Fin k), I.Nonempty → monomialCoefficient I t = 0) {e : Fin k → ZMod 2}
    (he : e ≠ 0) : t e = 0 := by
  rw [← expansion_monomialCoefficient t]
  unfold expansion
  refine Finset.sum_eq_zero fun I hI => ?_
  have hsub := (Finset.mem_filter.mp hI).2
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact he (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
  have hi1 : e i = 1 := by
    rcases zmod_two_cases (e i) with h0 | h0
    · exact absurd h0 hi
    · exact h0
  change _ • monomialCoefficient I t = 0
  rw [h I ⟨i, hsub (mem_bitSupport.mpr hi1)⟩, smul_zero]

theorem eq_zero_of_crossed_low {G : Type} [Group G] (h2 : ∀ x : M, x + x = 0)
    (ρ : G → M →+ M) (η : G → Fin k → ZMod 2) (δ : G → (Fin k → ZMod 2) → M)
    (hδ : ∀ g h (I : Finset (Fin k)), I.card < k →
      monomialCoefficient I (δ (g * h)) =
        monomialCoefficient I (δ g) + ρ g (monomialCoefficient I fun e => δ h (e + η g)))
    (htop : ∀ g, monomialCoefficient Finset.univ (δ g) = 0) (Q : (G → M) → Prop)
    (hQ : ∀ I : Finset (Fin k), I.card < k → Q fun g => monomialCoefficient I (δ g))
    (hsep : ∀ z : G → M, (∀ g h, z (g * h) = z g + ρ g (z h)) → Q z → ∀ g, z g = 0) :
    ∀ g, δ g = 0 := by
  have main : ∀ n, ∀ I : Finset (Fin k), I.card = n → ∀ g, monomialCoefficient I (δ g) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hI
      by_cases hk : I.card < k
      · refine hsep _ (fun g h => ?_) (hQ I hk)
        have hlow : ∀ J ⊂ I, monomialCoefficient J (δ h) = 0 :=
          fun J hJ => ih J.card (hI ▸ Finset.card_lt_card hJ) J rfl h
        rw [hδ g h I hk, monomialCoefficient_translate_of_lower h2 I _ hlow]
      · have hcard : I.card = Fintype.card (Fin k) := by
          rw [Fintype.card_fin]
          exact le_antisymm (by simpa using Finset.card_le_univ I) (not_lt.mp hk)
        rw [Finset.eq_univ_of_card I hcard]
        exact htop
  intro g
  exact eq_zero_of_monomialCoefficient _ fun I => main _ I rfl g

end Generic

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem divideResidue_neg {r j : ℕ} (hr : r < j) {x : Residue D T j}
    (hx : x ∈ powerMultiples (Residue D T j) r) : divideResidue r j (-x) = divideResidue r j x := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  have e : -toResidue D T j (2 ^ r • u) = toResidue D T j (2 ^ r • (-u)) := by
    rw [smul_neg]
    rfl
  rw [e, divideResidue_mk hr, divideResidue_mk hr]
  have e' : toResidue D T 1 (-u) = -toResidue D T 1 u := rfl
  rw [e']
  exact neg_eq_self_one _

theorem coefficientChoice_mod_two {N n r : ℕ} (hN : N ≤ n) (b : (Fin k → Bool) → Residue D T N)
    (w : Finset (Fin k) → Residue D T n)
    (hb : ∀ I, cornerDifference b I ∈ powerMultiples (Residue D T N) (min (I.card + r) N))
    {I : Finset (Fin k)} (hI : I.card + r < N) :
    residueMap D T n 1 (coefficientChoice N n r b w I) =
      divideResidue (I.card + r) N (cornerDifference b I) := by
  have hs := coefficientChoice_spec hN b w hb I
  set y := coefficientChoice N n r b w I
  have hred : residueMap D T n 1 y = residueMap D T N 1 (residueMap D T n N y) :=
    (residueMap_comp hN (by omega) y).symm
  have hpow : ∀ x : Residue D T N, ((2 : ℤ) ^ (I.card + r)) • x = 2 ^ (I.card + r) • x := by
    intro x
    rw [← natCast_zsmul]
    push_cast
    rfl
  rw [← hs]
  change _ = divideResidue (I.card + r) N (residueMapHom hN _)
  rw [map_zsmul]
  rcases neg_two_pow_mul I.card r with h | h
  · rw [h, hpow, divideResidue_pow_smul hI]
    exact hred
  · rw [h, neg_smul, hpow, divideResidue_neg hI (mem_powerMultiples.mpr ⟨_, rfl⟩),
      divideResidue_pow_smul hI]
    exact hred

end B0198.Moment.Cube
