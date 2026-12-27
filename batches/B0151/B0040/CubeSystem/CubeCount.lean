module

public import B0040.CubeSystem.Cube
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace B0040

variable {p : ℕ}

theorem mul_xMat_apply (i : Fin p) (A : Matrix (Co p) (Co p) (ZMod p)) (R S : Co p) :
    (A * xMat p i) R S = if i ∈ S then A R (S.erase i) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single (S.erase i)]
    · simp [xMat_apply, hi]
    · intro U _ hU
      simp [xMat_apply, hU]
    · simp
  · simp [xMat_apply, hi]

theorem xMat_mul_apply' (i : Fin p) (A : Matrix (Co p) (Co p) (ZMod p)) (R S : Co p) :
    (xMat p i * A) R S = if i ∉ R then A (insert i R) S else 0 := by
  have h := one_add_xMat_mul_apply i A R S
  rw [add_mul, one_mul, Matrix.add_apply] at h
  exact add_left_cancel h

theorem nMat_pow_apply (j : ℕ) (R S : Co p) :
    (nMat p ^ j) R S = if R ⊆ S ∧ (S \ R).card = j then (j.factorial : ZMod p) else 0 := by
  induction j generalizing S with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : R = S
    · subst h
      simp
    · have h' : ¬ (R ⊆ S ∧ (S \ R).card = 0) := fun ⟨h1, h2⟩ =>
        h (Finset.Subset.antisymm h1
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2)))
      rw [ite_eq_right h, ite_eq_right h']
  | succ j ih =>
    have hN : nMat p ^ j * nMat p = ∑ i, nMat p ^ j * xMat p i := by
      rw [← Finset.mul_sum]
      rfl
    rw [pow_succ, hN, Matrix.sum_apply]
    simp only [mul_xMat_apply, ih]
    by_cases hC : R ⊆ S ∧ (S \ R).card = j + 1
    · rw [ite_eq_left hC]
      have h1 : ∀ i : Fin p, (if i ∈ S then (if R ⊆ S.erase i ∧ (S.erase i \ R).card = j
          then (j.factorial : ZMod p) else 0) else 0) =
          if i ∈ S \ R then (j.factorial : ZMod p) else 0 := by
        intro i
        by_cases hiS : i ∈ S
        · by_cases hiR : i ∈ R
          · have hn : ¬ (R ⊆ S.erase i ∧ (S.erase i \ R).card = j) := fun h =>
              Finset.notMem_erase i S (h.1 hiR)
            have hn' : i ∉ S \ R := fun h => (Finset.mem_sdiff.mp h).2 hiR
            rw [ite_eq_left hiS, ite_eq_right hn, ite_eq_right hn']
          · have hmem : i ∈ S \ R := Finset.mem_sdiff.mpr ⟨hiS, hiR⟩
            have hsub : R ⊆ S.erase i := fun x hx =>
              Finset.mem_erase.mpr ⟨fun e => hiR (e ▸ hx), hC.1 hx⟩
            have hcard : (S.erase i \ R).card = j := by
              rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hmem, hC.2, Nat.add_sub_cancel]
            rw [ite_eq_left hiS, ite_eq_left ⟨hsub, hcard⟩, ite_eq_left hmem]
        · have hn' : i ∉ S \ R := fun h => hiS (Finset.mem_sdiff.mp h).1
          rw [ite_eq_right hiS, ite_eq_right hn']
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hC.2, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    · rw [ite_eq_right hC]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hiS : i ∈ S
      · have hn : ¬ (R ⊆ S.erase i ∧ (S.erase i \ R).card = j) := by
          rintro ⟨h1, h2⟩
          have hiR : i ∉ R := fun hiR => Finset.notMem_erase i S (h1 hiR)
          have hmem : i ∈ S \ R := Finset.mem_sdiff.mpr ⟨hiS, hiR⟩
          rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hmem] at h2
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          exact hC ⟨h1.trans (Finset.erase_subset _ _), by omega⟩
        rw [ite_eq_left hiS, ite_eq_right hn]
      · rw [ite_eq_right hiS]

def sigX (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) := sigL (List.finRange p)

def tMat (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) := Matrix.single ∅ Finset.univ 1

theorem sigX_apply (R S : Co p) : sigX p R S = if R ⊆ S then 1 else 0 := by
  rw [sigX, sigL_apply _ (List.nodup_finRange p)]
  have h : (List.finRange p).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => List.mem_toFinset.mpr (List.mem_finRange x)
  rw [h]
  simp [Finset.subset_univ]

theorem tMat_apply (R S : Co p) : tMat p R S = if ∅ = R ∧ Finset.univ = S then 1 else 0 := by
  rw [tMat, Matrix.single_apply]

theorem card_sdiff_eq_p {R S : Co p} :
    (S \ R).card = p ↔ (∅ = R ∧ Finset.univ = S) := by
  constructor
  · intro h
    have hu : S \ R = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
    have hx : ∀ x, x ∈ S \ R := fun x => by
      rw [hu]
      exact Finset.mem_univ x
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.notMem_empty, false_iff]
      exact fun hxR => (Finset.mem_sdiff.mp (hx x)).2 hxR
    · ext x
      simp only [Finset.mem_univ, true_iff]
      exact (Finset.mem_sdiff.mp (hx x)).1
  · rintro ⟨rfl, rfl⟩
    simp

theorem sigX_sub_tMat [hp : Fact p.Prime] :
    sigX p - tMat p = ∑ j ∈ Finset.range p, ((j.factorial : ZMod p)⁻¹) • nMat p ^ j := by
  ext R S
  rw [Matrix.sub_apply, sigX_apply, tMat_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, nMat_pow_apply, smul_eq_mul]
  have hf : ∀ j ∈ Finset.range p, ((j.factorial : ZMod p)⁻¹) *
      (if R ⊆ S ∧ (S \ R).card = j then (j.factorial : ZMod p) else 0) =
      if R ⊆ S ∧ (S \ R).card = j then 1 else 0 := by
    intro j hj
    have hne : (j.factorial : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.out.dvd_factorial]
      exact not_le.mpr (Finset.mem_range.mp hj)
    by_cases hc : R ⊆ S ∧ (S \ R).card = j
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact inv_mul_cancel₀ hne
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  rw [Finset.sum_congr rfl hf]
  by_cases hRS : R ⊆ S
  · have hle : (S \ R).card ≤ p := by simpa using Finset.card_le_univ (S \ R)
    have hg : ∀ j ∈ Finset.range p, (if R ⊆ S ∧ (S \ R).card = j then (1 : ZMod p) else 0) =
        if (S \ R).card = j then 1 else 0 := by
      intro j _
      by_cases hc : (S \ R).card = j
      · rw [ite_eq_left ⟨hRS, hc⟩, ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]
    rw [Finset.sum_congr rfl hg, Finset.sum_ite_eq, ite_eq_left hRS]
    by_cases hE : ∅ = R ∧ Finset.univ = S
    · have hn : (S \ R).card ∉ Finset.range p := by
        rw [Finset.mem_range, card_sdiff_eq_p.mpr hE]
        exact lt_irrefl p
      rw [ite_eq_left hE, ite_eq_right hn, sub_self]
    · have hlt : (S \ R).card ∈ Finset.range p :=
        Finset.mem_range.mpr (lt_of_le_of_ne hle fun h => hE (card_sdiff_eq_p.mp h))
      rw [ite_eq_right hE, ite_eq_left hlt, sub_zero]
  · have hE : ¬ (∅ = R ∧ Finset.univ = S) := fun h => hRS (h.1 ▸ Finset.empty_subset S)
    rw [ite_eq_right hRS, ite_eq_right hE, sub_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    exact ite_eq_right fun h => hRS h.1

theorem choose_pred_mod [hp : Fact p.Prime] :
    ∀ k, k ≤ p - 1 → (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have h1 := hp.out.dvd_choose_self (k := k + 1) (by omega)
      (by have := hp.out.two_le; omega)
    have h2 : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      have := Nat.choose_succ_succ' (p - 1) k
      rwa [Nat.sub_add_cancel hp.out.one_le] at this
    have h3 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr h1
    rw [h2, Nat.cast_add, choose_pred_mod k (by omega)] at h3
    rw [pow_succ]
    linear_combination h3

theorem card_filter_mem (z : Fin p) {j : ℕ} (hj : 1 ≤ j) :
    ((Finset.univ : Finset (Co p)).filter fun U => U.card = j ∧ z ∈ U).card =
      (p - 1).choose (j - 1) := by
  have e : (Finset.powersetCard (j - 1) (Finset.univ.erase z)).card =
      (p - 1).choose (j - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin]
  rw [← e]
  refine Finset.card_nbij' (fun U => U.erase z) (fun V => insert z V) ?_ ?_ ?_ ?_
  · intro U hU
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter] at hU
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase z (Finset.subset_univ U),
      by rw [Finset.card_erase_of_mem hU.2.2, hU.2.1]⟩
  · intro V hV
    dsimp only
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hV
    have hz : z ∉ V := fun h => Finset.notMem_erase z Finset.univ (hV.1 h)
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [Finset.card_insert_of_notMem hz, hV.2]; omega,
      Finset.mem_insert_self z V⟩
  · intro U hU
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter] at hU
    exact Finset.insert_erase hU.2.2
  · intro V hV
    dsimp only
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hV
    exact Finset.erase_insert fun h => Finset.notMem_erase z Finset.univ (hV.1 h)

theorem mem_zero_iff {z : Fin p} (hz : z.val = 0) (S : Co p) :
    (∃ i ∈ S, i.val = 0) ↔ z ∈ S :=
  ⟨fun ⟨i, hi, hi0⟩ => by
    have : i = z := Fin.ext (hi0.trans hz.symm)
    exact this ▸ hi, fun h => ⟨z, h, hz⟩⟩

theorem pMat_apply {z : Fin p} (hz : z.val = 0) (R S : Co p) :
    pMat p R S = if R.card = S.card ∧ 1 ≤ S.card ∧ z ∈ S then (-1) ^ (S.card - 1) else 0 := by
  simp only [pMat, Matrix.of_apply, mem_zero_iff hz]

theorem exists_zero [hp : Fact p.Prime] : ∃ z : Fin p, z.val = 0 := ⟨⟨0, hp.out.pos⟩, rfl⟩

theorem pMat_idem [Fact p.Prime] : pMat p * pMat p = pMat p := by
  obtain ⟨z, hz⟩ := exists_zero (p := p)
  ext R S
  rw [Matrix.mul_apply]
  simp only [pMat_apply hz]
  by_cases hC : R.card = S.card ∧ 1 ≤ S.card ∧ z ∈ S
  · rw [ite_eq_left hC]
    have hU : ∀ U : Co p, (if R.card = U.card ∧ 1 ≤ U.card ∧ z ∈ U then
        (-1 : ZMod p) ^ (U.card - 1) else 0) *
        (if U.card = S.card ∧ 1 ≤ S.card ∧ z ∈ S then (-1) ^ (S.card - 1) else 0) =
        if U.card = S.card ∧ z ∈ U then 1 else 0 := by
      intro U
      by_cases hU : U.card = S.card ∧ z ∈ U
      · rw [ite_eq_left ⟨hC.1.trans hU.1.symm, hU.1 ▸ hC.2.1, hU.2⟩,
          ite_eq_left ⟨hU.1, hC.2.1, hC.2.2⟩, ite_eq_left hU, hU.1, ← pow_add]
        exact Even.neg_one_pow ⟨_, rfl⟩
      · rw [ite_eq_right hU]
        by_cases h1 : R.card = U.card ∧ 1 ≤ U.card ∧ z ∈ U
        · have hn : ¬ (U.card = S.card ∧ 1 ≤ S.card ∧ z ∈ S) := fun h2 => hU ⟨h2.1, h1.2.2⟩
          rw [ite_eq_right hn, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [Finset.sum_congr rfl fun U _ => hU U, Finset.sum_boole, card_filter_mem z hC.2.1,
      choose_pred_mod _ (by have := card_le_p S; omega)]
  · rw [ite_eq_right hC]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases h2 : U.card = S.card ∧ 1 ≤ S.card ∧ z ∈ S
    · rw [ite_eq_right (fun h1 => hC ⟨h1.1.trans h2.1, h2.2⟩), zero_mul]
    · rw [ite_eq_right h2, mul_zero]

theorem pMat_mul_nMat_apply (R S : Co p) :
    (pMat p * nMat p) R S = ∑ i, if i ∈ S then pMat p R (S.erase i) else 0 := by
  have e : pMat p * nMat p = ∑ i, pMat p * xMat p i := by
    rw [← Finset.mul_sum]
    rfl
  rw [e, Matrix.sum_apply]
  simp only [mul_xMat_apply]

theorem nMat_mul_pMat_apply (R S : Co p) :
    (nMat p * pMat p) R S = ∑ i, if i ∈ Rᶜ then pMat p (insert i R) S else 0 := by
  have e : nMat p * pMat p = ∑ i, xMat p i * pMat p := by
    rw [← Finset.sum_mul]
    rfl
  rw [e, Matrix.sum_apply]
  simp only [xMat_mul_apply', Finset.mem_compl]

theorem pMat_comm_nMat [Fact p.Prime] : pMat p * nMat p = nMat p * pMat p := by
  obtain ⟨z, hz⟩ := exists_zero (p := p)
  ext R S
  rw [pMat_mul_nMat_apply, nMat_mul_pMat_apply]
  simp only [pMat_apply hz]
  by_cases hD : S.card = R.card + 1 ∧ z ∈ S
  · have hRp : R.card + 1 ≤ p := by have := card_le_p S; omega
    have hS1 : 1 ≤ S.card := by rw [hD.1]; omega
    have eR : ∀ i : Fin p, (if i ∈ Rᶜ then (if (insert i R).card = S.card ∧ 1 ≤ S.card ∧
        z ∈ S then (-1 : ZMod p) ^ (S.card - 1) else 0) else 0) =
        if i ∈ Rᶜ then (-1) ^ R.card else 0 := by
      intro i
      by_cases hi : i ∈ Rᶜ
      · have hc : (insert i R).card = S.card := by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), hD.1]
        rw [ite_eq_left hi, ite_eq_left ⟨hc, hS1, hD.2⟩, ite_eq_left hi, hD.1,
          Nat.add_sub_cancel]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hRv : (∑ i : Fin p, if i ∈ Rᶜ then (if (insert i R).card = S.card ∧ 1 ≤ S.card ∧
        z ∈ S then (-1 : ZMod p) ^ (S.card - 1) else 0) else 0) =
        -(R.card : ZMod p) * (-1) ^ R.card := by
      rw [Finset.sum_congr rfl fun i _ => eR i, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : R.card ≤ p), ZMod.natCast_self, zero_sub]
    rw [hRv]
    by_cases h1 : 1 ≤ R.card
    · have eL : ∀ i : Fin p, (if i ∈ S then (if R.card = (S.erase i).card ∧
          1 ≤ (S.erase i).card ∧ z ∈ S.erase i then (-1 : ZMod p) ^ ((S.erase i).card - 1)
          else 0) else 0) = if i ∈ S.erase z then (-1) ^ (R.card - 1) else 0 := by
        intro i
        by_cases hiS : i ∈ S
        · rw [ite_eq_left hiS, Finset.card_erase_of_mem hiS, hD.1, Nat.add_sub_cancel]
          by_cases hiz : i = z
          · have h1' : z ∉ S.erase i := by
              rw [hiz]
              exact Finset.notMem_erase z S
            have h2' : i ∉ S.erase z := by
              rw [hiz]
              exact Finset.notMem_erase z S
            rw [ite_eq_right (fun h => h1' h.2.2), ite_eq_right h2']
          · have hzi : z ∈ S.erase i := Finset.mem_erase.mpr ⟨fun h => hiz h.symm, hD.2⟩
            have hiz' : i ∈ S.erase z := Finset.mem_erase.mpr ⟨hiz, hiS⟩
            rw [ite_eq_left ⟨rfl, h1, hzi⟩, ite_eq_left hiz']
        · have hn : i ∉ S.erase z := fun h => hiS (Finset.mem_of_mem_erase h)
          rw [ite_eq_right hiS, ite_eq_right hn]
      rw [Finset.sum_congr rfl fun i _ => eL i, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_erase_of_mem hD.2, hD.1, Nat.add_sub_cancel, nsmul_eq_mul]
      obtain ⟨m, hm⟩ : ∃ m, R.card = m + 1 := ⟨R.card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
    · have hR0 : R.card = 0 := by omega
      rw [hR0, Nat.cast_zero, neg_zero, zero_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS, Finset.card_erase_of_mem hiS, hD.1, hR0]
        exact ite_eq_right fun h => absurd h.2.1 (by omega)
      · rw [ite_eq_right hiS]
  · have eL : ∀ i : Fin p, (if i ∈ S then (if R.card = (S.erase i).card ∧
        1 ≤ (S.erase i).card ∧ z ∈ S.erase i then (-1 : ZMod p) ^ ((S.erase i).card - 1)
        else 0) else 0) = 0 := by
      intro i
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS]
        refine ite_eq_right fun ⟨h1, h2, h3⟩ => hD ⟨?_, Finset.mem_of_mem_erase h3⟩
        have := Finset.card_erase_of_mem hiS
        omega
      · rw [ite_eq_right hiS]
    have eR : ∀ i : Fin p, (if i ∈ Rᶜ then (if (insert i R).card = S.card ∧ 1 ≤ S.card ∧
        z ∈ S then (-1 : ZMod p) ^ (S.card - 1) else 0) else 0) = 0 := by
      intro i
      by_cases hi : i ∈ Rᶜ
      · rw [ite_eq_left hi]
        refine ite_eq_right fun h => hD ⟨?_, h.2.2⟩
        rw [← h.1, Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      · rw [ite_eq_right hi]
    rw [Finset.sum_congr rfl fun i _ => eL i, Finset.sum_congr rfl fun i _ => eR i]

theorem cMat_sq [Fact p.Prime] : cMat p * cMat p = 1 := by
  have h2 : (2 • pMat p) * (2 • pMat p) = 4 • pMat p := by
    rw [smul_mul_assoc, mul_smul_comm, pMat_idem, smul_smul]
    norm_num
  simp only [cMat, sub_mul, mul_sub, one_mul, mul_one, h2]
  abel

theorem cMat_comm_nMat [Fact p.Prime] : cMat p * nMat p = nMat p * cMat p := by
  simp only [cMat, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    pMat_comm_nMat]

theorem cMat_comm_sigX [Fact p.Prime] :
    cMat p * (sigX p - tMat p) = (sigX p - tMat p) * cMat p := by
  rw [sigX_sub_tMat]
  have h : Commute (cMat p) (nMat p) := cMat_comm_nMat
  exact (Commute.sum_right _ _ _ fun j _ => (h.pow_right j).smul_right _).eq

theorem cMat_apply (R S : Co p) : cMat p R S = (if R = S then 1 else 0) - 2 * pMat p R S := by
  simp [cMat, Matrix.sub_apply, Matrix.one_apply, two_mul]

theorem cMat_layer {R S : Co p} (h : cMat p R S ≠ 0) : R.card = S.card := by
  rw [cMat_apply] at h
  by_contra hc
  apply h
  have h1 : R ≠ S := fun e => hc (congrArg _ e)
  have h2 : pMat p R S = 0 := by
    simp only [pMat, Matrix.of_apply]
    exact ite_eq_right fun h' => hc h'.1
  rw [ite_eq_right h1, h2, mul_zero, sub_zero]

theorem cMat_col_empty (R : Co p) : cMat p R ∅ = if R = ∅ then 1 else 0 := by
  have h : pMat p R ∅ = 0 := by
    simp only [pMat, Matrix.of_apply]
    exact ite_eq_right fun h' => absurd h'.2.1 (by simp)
  rw [cMat_apply, h, mul_zero, sub_zero]

theorem pMat_univ [hp : Fact p.Prime] (h3 : 3 ≤ p) (S : Co p) :
    pMat p Finset.univ S = if S = Finset.univ then 1 else 0 := by
  obtain ⟨z, hz⟩ := exists_zero (p := p)
  rw [pMat_apply hz]
  by_cases hS : S = Finset.univ
  · have hc : (Finset.univ : Co p).card = S.card ∧ 1 ≤ S.card ∧ z ∈ S := by
      rw [hS, Finset.card_univ, Fintype.card_fin]
      exact ⟨rfl, by omega, Finset.mem_univ _⟩
    rw [ite_eq_left hc, ite_eq_left hS, hS, Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
    exact Even.neg_one_pow ⟨k, by omega⟩
  · have hc : ¬ ((Finset.univ : Co p).card = S.card ∧ 1 ≤ S.card ∧ z ∈ S) :=
      fun h => hS (Finset.eq_univ_of_card S (by rw [← h.1, Finset.card_univ]))
    rw [ite_eq_right hc, ite_eq_right hS]

theorem cMat_row_univ [Fact p.Prime] (h3 : 3 ≤ p) (S : Co p) :
    cMat p Finset.univ S = -(if S = Finset.univ then 1 else 0) := by
  rw [cMat_apply, pMat_univ h3]
  by_cases hS : S = Finset.univ
  · rw [ite_eq_left hS.symm, ite_eq_left hS]
    ring
  · rw [ite_eq_right (Ne.symm hS), ite_eq_right hS]
    ring

theorem mul_single_mul_apply {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Ring α]
    (A B : Matrix n n α) (i j : n) (c : α) (R S : n) :
    (A * Matrix.single i j c * B) R S = A R i * c * B j S := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro U _ hU
    rw [Matrix.mul_single_apply_of_ne (hbj := hU), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem cMat_tMat [Fact p.Prime] (h3 : 3 ≤ p) : cMat p * tMat p * cMat p = -tMat p := by
  ext R S
  rw [tMat, mul_single_mul_apply, cMat_col_empty, cMat_row_univ h3, Matrix.neg_apply,
    Matrix.single_apply]
  by_cases hR : R = ∅
  · by_cases hS : S = Finset.univ
    · rw [ite_eq_left hR, ite_eq_left hS, ite_eq_left ⟨hR.symm, hS.symm⟩]
      ring
    · have hn : ¬ (∅ = R ∧ Finset.univ = S) := fun h => hS h.2.symm
      rw [ite_eq_right hS, ite_eq_right hn]
      ring
  · have hn : ¬ (∅ = R ∧ Finset.univ = S) := fun h => hR h.1.symm
    rw [ite_eq_right hR, ite_eq_right hn]
    ring

end B0040
