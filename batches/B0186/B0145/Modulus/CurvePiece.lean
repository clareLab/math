module

public import B0145.Modulus.Finite
public import B0145.Modulus.Factor

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem real_le_of_nat_mul_le {L a n x E : ℕ} (hL : 0 < L) (h : L * x ≤ a * n + L * E) :
    (x : ℝ) ≤ (a : ℝ) / L * n + E := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h' : (L : ℝ) * x ≤ a * n + L * E := by exact_mod_cast h
  rw [div_mul_eq_mul_div, div_add' _ _ _ hL'.ne', le_div_iff₀ hL']
  linarith

def curveConst (Nb L m : ℕ) : ℕ :=
  m * ((m * Nb) * (m * Nb + 1) ^ 4) +
    m * (genBound m L Nb (Nb + Nb) + 2 * (Nb * (Nb * (L + 1) ^ 3)))

theorem coeffDegLE_X : ∀ b, ((X : k[X][X]).coeff b).natDegree ≤ 0 := fun b => by
  rw [coeff_X]
  split_ifs <;> simp

theorem natDegree_resultant_shearX_le (p : k[X][X]) (Nb D : ℕ) (hp : BoxLE Nb p) :
    (p.resultant (C X + X ^ D)).natDegree ≤ (p.natDegree + D) * (Nb + 1) := by
  have h := natDegree_resultant_le p (C X + X ^ D) (Nb + 1) (fun b => (hp.2 b).trans (by omega))
    (fun b => (coeffDegLE_shearX D b).trans (by omega))
  exact h.trans (le_of_eq (by rw [natDegree_shearX]))

theorem natDegree_resultant_X_le (p : k[X][X]) (Nb : ℕ) (hp : BoxLE Nb p) :
    (p.resultant X).natDegree ≤ (p.natDegree + 1) * (Nb + 1) := by
  have h := natDegree_resultant_le p X (Nb + 1) (fun b => (hp.2 b).trans (by omega))
    (fun b => (coeffDegLE_X b).trans (by omega))
  exact h.trans (le_of_eq (by rw [natDegree_X]))

theorem rk_comm_sum_le (T U : Module.End k V) (f : k[X][X]) (L Nb ρ : ℕ) (hf : BoxLE L f)
    (hρ : rk (comm T U) ≤ ρ) (s : ℕ) (hs : s ≤ Nb) :
    ∑ j ∈ Finset.range s, rk (comm (ev2 T U f) (U ^ j)) ≤ Nb * (Nb * ((L + 1) ^ 3 * ρ)) := by
  have h : ∀ j ∈ Finset.range s, rk (comm (ev2 T U f) (U ^ j)) ≤ Nb * ((L + 1) ^ 3 * ρ) := by
    intro j hj
    have hj' : j ≤ Nb := by have := Finset.mem_range.1 hj; omega
    refine (rk_comm_ev2_pow_le T U hf j).trans ?_
    calc j * ((L + 1) * ((L + 1) * ((L + 1) * rk (comm T U)))) ≤
        Nb * ((L + 1) * ((L + 1) * ((L + 1) * ρ))) := by gcongr
      _ = Nb * ((L + 1) ^ 3 * ρ) := by ring
  refine (sum_le_of_le _ _ _ h).trans ?_
  rw [Finset.card_range]
  exact Nat.mul_le_mul_right _ hs

theorem curve_piece (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D) (p : k[X][X]) (hp : p.Monic)
    (hirr : Irreducible p) (Nb : ℕ) (hpN : BoxLE Nb p) (m L D1 : ℕ)
    (hL : (2 * Nb + D + 1) * (Nb + 1) < L) (hD1 : 2 * Nb * L ≤ D1) (α β : Prop)
    (hα : α → p ≠ C X + X ^ D) (hβ : β → p ≠ X) (ρ r κ : ℕ) (hρ : rk (comm A B) ≤ ρ)
    (hr : rk (ev2 (A - B ^ D) B (p ^ m)) ≤ r)
    (hκ : ∀ h : k[X], h ≠ 0 → h.natDegree ≤ D1 →
      finrank k (LinearMap.ker (aeval (A - B ^ D) h)) ≤ κ) :
    ApproxR α β A B ((1 + D * Nb : ℕ) / (L : ℝ) * finrank k V +
      (r + m * κ + curveConst Nb L m * ρ + m * (L * Nb) : ℕ)) := by
  classical
  have hρT : rk (comm (A - B ^ D) B) ≤ ρ := by rw [comm_shear]; exact hρ
  have hd1 : 1 ≤ p.natDegree := one_le_natDegree_of_irreducible hp hirr
  have hdN : p.natDegree ≤ Nb := hpN.1
  have hNbL : Nb + 1 ≤ L := by
    have : Nb + 1 ≤ (2 * Nb + D + 1) * (Nb + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h1ne : α → p.resultant (C X + X ^ D) ≠ 0 := fun ha =>
    resultant_ne_zero_of_irreducible p _ hp hirr
      (not_dvd_of_monic_irreducible hp (monic_shearX D hD) (irreducible_shearX D) hirr (hα ha))
  have h2ne : β → p.resultant X ≠ 0 := fun hb => resultant_ne_zero_of_irreducible p _ hp hirr
    (not_dvd_of_monic_irreducible hp monic_X irreducible_X hirr (hβ hb))
  obtain ⟨u1, hu1, hdeg1, hdvd1⟩ : ∃ u1 : k[X], u1 ≠ 0 ∧
      u1.natDegree ≤ (p.natDegree + D) * (Nb + 1) ∧ (α → p.resultant (C X + X ^ D) ∣ u1) := by
    by_cases ha : α
    · exact ⟨_, h1ne ha, natDegree_resultant_shearX_le p Nb D hpN, fun _ => dvd_rfl⟩
    · exact ⟨1, one_ne_zero, by simp, fun h => absurd h ha⟩
  obtain ⟨u2, hu2, hdeg2, hdvd2⟩ : ∃ u2 : k[X], u2 ≠ 0 ∧
      u2.natDegree ≤ (p.natDegree + 1) * (Nb + 1) ∧ (β → p.resultant X ∣ u2) := by
    by_cases hb : β
    · exact ⟨_, h2ne hb, natDegree_resultant_X_le p Nb hpN, fun _ => dvd_rfl⟩
    · exact ⟨1, one_ne_zero, by simp, fun h => absurd h hb⟩
  have hh0 : u1 * u2 ≠ 0 := mul_ne_zero hu1 hu2
  have hhdeg : (u1 * u2).natDegree < L := by
    refine (natDegree_mul_le).trans_lt (lt_of_le_of_lt (Nat.add_le_add hdeg1 hdeg2) ?_)
    have e : (p.natDegree + D) * (Nb + 1) + (p.natDegree + 1) * (Nb + 1) =
        (2 * p.natDegree + D + 1) * (Nb + 1) := by ring
    rw [e]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hL
  obtain ⟨hGm, hGd⟩ := padMonic_monic_natDegree (u1 * u2) hh0 L hhdeg
  have hα' : α → ∀ j, 1 ≤ j → j ≤ m →
      IsUnit (AdjoinRoot.mk ((p.map (AdjoinRoot.mk (padMonic (u1 * u2) L))) ^ j)
        ((C X + X ^ D : k[X][X]).map (AdjoinRoot.mk (padMonic (u1 * u2) L)))) := fun ha j _ _ =>
    isUnit_adjoinRootPow (u1 * u2) L p _ (by omega) ((hdvd1 ha).trans (dvd_mul_right _ _)) j
  have hβ' : β → ∀ j, 1 ≤ j → j ≤ m →
      IsUnit (AdjoinRoot.mk ((p.map (AdjoinRoot.mk (padMonic (u1 * u2) L))) ^ j)
        ((X : k[X][X]).map (AdjoinRoot.mk (padMonic (u1 * u2) L)))) := fun hb j _ _ =>
    isUnit_adjoinRootPow (u1 * u2) L p _ (by omega) ((hdvd2 hb).trans (dvd_mul_left _ _)) j
  generalize padMonic (u1 * u2) L = G at hGm hGd hα' hβ'
  have hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < p.natDegree →
      (∀ b, (f.coeff b).natDegree < G.natDegree) →
      finrank k ↥(LinearMap.ker (ev2 (A - B ^ D) B f) ⊓ LinearMap.ker (ev2 (A - B ^ D) B p)) ≤
        κ + 2 * (Nb * (Nb * ((L + 1) ^ 3 * ρ))) := by
    intro f hf0 hfd hfc
    rw [hGd] at hfc
    have hfL : BoxLE L f := ⟨by omega, fun b => (hfc b).le⟩
    have hpL : BoxLE L p := hpN.mono (by omega)
    have hres := finrank_ker_inf_le_resultant (A - B ^ D) B p f (Or.inl (by omega))
    rw [inf_comm] at hres
    have hR0 : p.resultant f ≠ 0 := resultant_ne_zero_of_irreducible p f hp hirr
      (not_dvd_of_natDegree_lt p f hp hf0 hfd)
    have hRdeg : (p.resultant f).natDegree ≤ D1 := by
      refine (natDegree_resultant_le p f L (fun b => (hpN.2 b).trans (by omega))
        (fun b => (hfc b).le)).trans ?_
      calc (p.natDegree + f.natDegree) * L ≤ (2 * Nb) * L := by gcongr; omega
        _ ≤ D1 := hD1
    have e1 := hκ _ hR0 hRdeg
    have e2 := rk_comm_sum_le (A - B ^ D) B f L Nb ρ hfL hρT p.natDegree hdN
    have e3 := rk_comm_sum_le (A - B ^ D) B p L Nb ρ hpL hρT f.natDegree (by omega)
    omega
  obtain ⟨A', B', c, uA, uB, hA, hB⟩ := curve_commApprox_level A B D hD p hp (by omega) Nb hpN.2
    m G hGm (by omega) _ hK α β hα' hβ'
  rw [hGd] at hA hB
  have hpow : rk (ev2 (A - B ^ D) B p ^ m) ≤ r + m * ((m * Nb) * (m * Nb + 1) ^ 4 * ρ) := by
    have h1 := rk_le_rk_add_rk_sub (ev2 (A - B ^ D) B p ^ m) (ev2 (A - B ^ D) B (p ^ m))
    have h2 := rk_ev2_pow_sub_le (A - B ^ D) B hpN m
    rw [rk_sub_comm] at h2
    have h3 : m * ((m * Nb) * (m * Nb + 1) ^ 4 * rk (comm (A - B ^ D) B)) ≤
        m * ((m * Nb) * (m * Nb + 1) ^ 4 * ρ) := by gcongr
    omega
  have hgb : genBound m L p.natDegree (Nb + p.natDegree) ≤ genBound m L Nb (Nb + Nb) :=
    genBound_mono hdN (by omega)
  have hE : rk (ev2 (A - B ^ D) B p ^ m) + m * (genBound m L p.natDegree (Nb + p.natDegree) *
      rk (comm A B) + (κ + 2 * (Nb * (Nb * ((L + 1) ^ 3 * ρ)))) + L * p.natDegree) ≤
      r + m * κ + curveConst Nb L m * ρ + m * (L * Nb) := by
    calc rk (ev2 (A - B ^ D) B p ^ m) + m * (genBound m L p.natDegree (Nb + p.natDegree) *
        rk (comm A B) + (κ + 2 * (Nb * (Nb * ((L + 1) ^ 3 * ρ)))) + L * p.natDegree) ≤
        (r + m * ((m * Nb) * (m * Nb + 1) ^ 4 * ρ)) + m * (genBound m L Nb (Nb + Nb) * ρ +
          (κ + 2 * (Nb * (Nb * ((L + 1) ^ 3 * ρ)))) + L * Nb) := by
          gcongr
      _ = r + m * κ + curveConst Nb L m * ρ + m * (L * Nb) := by unfold curveConst; ring
  have hL0 : 0 < L := by omega
  refine ⟨A', B', c, uA, uB, ?_, ?_⟩
  · exact real_le_of_nat_mul_le hL0 (hA.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hE) _))
  · exact real_le_of_nat_mul_le hL0 (hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hE) _))

end

end B0145.Modulus
