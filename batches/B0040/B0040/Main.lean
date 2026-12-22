module

public import B0040.Statements.Main
public import B0040.Reduction.Soundness
public import B0040.Reduction.Completeness
public import B0040.Main.BS
public import B0040.Main.IntForm
public import B0040.Main.Size

@[expose] public section

namespace B0040

theorem reduction_mod_p : Statements.ReductionModP := by
  intro p hp h3 P w
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨⟨J_ne_one_of_word h3, fun hJ hw => hJ (J_eq_one_of_word h3 hw)⟩,
    ⟨hasOpSol_of_J_ne_one hp _, J_ne_one_of_hasOpSol hp.two_le _⟩,
    ⟨survivesFin_J_of_word h3, survivesFin_word_of_J h3⟩,
    ⟨rep_of_survivesFin _, survivesFin_of_rep _⟩,
    ⟨hasFinOpSol_of_survivesFin hp _, survivesFin_of_hasFinOpSol hp.two_le _⟩,
    reduce_card_V h3 P w, reduce_card_R h3 P w⟩

theorem reduction_lin_m : Statements.ReductionLinM := by
  intro m hm h3 P w
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨hJ, hop, hfin, -, hfop, -, -⟩ := reduction_mod_p _ hp (minFac_three_le hm h3) P w
  exact ⟨(toLin_hasOpSol_iff h3 P w).trans (hop.symm.trans hJ.symm),
    (toLin_hasFinOpSol_iff h3 P w).trans (hfop.symm.trans hfin.symm),
    toLin_card_V hm h3 P w, toLin_card_cons hm h3 P w⟩

theorem pow_div_ne_one {G : Type*} [Group G] {g : G} {m d : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hd1 : 1 < d) (hg : orderOf g = m) : g ^ (m / d) ≠ 1 := by
  intro h
  have h1 := orderOf_dvd_of_pow_eq_one h
  rw [hg] at h1
  have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)) h1
  have := Nat.div_lt_self hm hd1
  omega

theorem separating_systems : Statements.SeparatingSystems := by
  have main : ∀ m : ℕ, Odd m → 3 ≤ m →
      orderOf (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        orderOf (φ (IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB)) ≠ m := by
    intro m hm h3
    have hB := (reduction_lin_m m hm h3 bs bsWord).1
    refine ⟨lin_orderOf_J (by omega) (toLin m bs bsWord) (hB.mpr bs_word_ne_one),
      fun d φ hφ => ?_⟩
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have : Fact (Nat.minFac m).Prime := ⟨hp⟩
    obtain ⟨f, hf⟩ : ∃ f : (reduce (Nat.minFac m) bs bsWord).Γ →*
        IntSys.Γ m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB,
        f (reduce (Nat.minFac m) bs bsWord).J =
          IntSys.J m (toLin m bs bsWord).denseA (toLin m bs bsWord).denseB ^ (m / Nat.minFac m) :=
      lin_hom (by omega) (Nat.minFac_pos m) (Nat.minFac_dvd m) (reduce (Nat.minFac m) bs bsWord)
    apply bs_not_survives
    refine survivesFin_word_of_J (minFac_three_le hm h3)
      (survivesFin_of_rep _ ⟨d, φ.comp f, ?_⟩)
    rw [MonoidHom.comp_apply, hf, map_pow]
    exact pow_div_ne_one (by omega) (Nat.minFac_dvd m) hp.one_lt hφ
  refine ⟨fun m hm h3 => ⟨_, _, _, _, main m hm h3⟩, main, ?_⟩
  intro p hp h3
  have : Fact p.Prime := ⟨hp⟩
  have hJ : (reduce p bs bsWord).J ≠ 1 := J_ne_one_of_word h3 bs_word_ne_one
  have hJp : (reduce p bs bsWord).J ^ p = 1 := (reduce p bs bsWord).isSol_canonical.pow_j
  have hfin : ∀ (d : ℕ) (φ : (reduce p bs bsWord).Γ →* Matrix.unitaryGroup (Fin d) ℂ),
      φ (reduce p bs bsWord).J = 1 := by
    intro d φ
    by_contra hφ
    exact bs_not_survives (survivesFin_word_of_J h3 (survivesFin_of_rep _ ⟨d, φ, hφ⟩))
  obtain ⟨e, he⟩ := LinSys.equiv_intSys (reduce p bs bsWord)
  refine ⟨orderOf_eq_prime hJp hJ, hfin, ?_, fun d φ => ?_⟩
  · rw [← he, MulEquiv.orderOf_eq, orderOf_eq_prime hJp hJ]
  · have h := hfin d (φ.comp e.toMonoidHom)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he] at h

end B0040
