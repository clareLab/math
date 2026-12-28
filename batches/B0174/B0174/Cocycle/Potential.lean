module

public import B0174.Cocycle.Tile
public import B0174.Cocycle.Box

@[expose] public section

namespace B0174

open Finset B0041

noncomputable section

theorem nrm_zsmul_le {r : ℕ} (n : ℤ) (v : Fin r → ℤ) : nrm (n • v) ≤ n.natAbs * nrm v :=
  nrm_le_iff.2 fun k => by
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (natAbs_le_nrm v k)

theorem mem_Icc_iff_nrm_le {r : ℕ} (ρ : ℕ) (u : Fin r → ℤ) :
    u ∈ Set.Icc (fun _ => -(ρ : ℤ)) (fun _ => (ρ : ℤ)) ↔ nrm u ≤ ρ := by
  rw [nrm_le_iff, Set.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ k
    have a := h1 k
    have c := h2 k
    omega
  · intro h
    exact ⟨fun k => by have := h k; omega, fun k => by have := h k; omega⟩

variable {X : Type*} [Fintype X] {r : ℕ} (t : Fin r → Equiv.Perm X)
  (ht : ∀ i j, t i * t j = t j * t i) {θ η' : ℝ} (b : X)
  (T : TilingData r (stabilizerLattice t ht b) θ η') {A : Type*} [CommGroup A]
  (w : Fin r → X → A)

def boxWeight (c u : Fin r → ℤ) (i : Fin r) : A := w i (latticeAction t ht (c + u) b)

def IsGoodCorner (c : Fin r → ℤ) : Prop :=
  ∀ u : Fin r → ℤ, nrm u ≤ T.ρ → latticeAction t ht (c + u) b ∉ badSet t w

theorem exists_normalized_potential (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) :
    ∃ Ψ : (Fin r → ℤ) → A, Ψ 0 = 1 ∧ ∀ u i, nrm u ≤ T.ρ → nrm (u + Pi.single i 1) ≤ T.ρ →
      Ψ (u + Pi.single i 1) = Ψ u * boxWeight t ht b w c u i := by
  classical
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_potential_of_cocycle (fun _ => -(T.ρ : ℤ)) (fun _ => (T.ρ : ℤ))
    (boxWeight t ht b w c) (by
      intro z i j hz _ _ _
      have hzb := hc z ((mem_Icc_iff_nrm_le _ z).mp hz)
      simp only [badSet, mem_filter, mem_univ, true_and, not_exists, not_not] at hzb
      have h := hzb i j
      simp only [boxWeight]
      rw [← add_assoc, ← add_assoc, latticeAction_add_single_apply,
        latticeAction_add_single_apply]
      exact h)
  refine ⟨fun z => Ψ₀ z / Ψ₀ 0, div_self' _, fun u i hu hui => ?_⟩
  dsimp only
  rw [hΨ₀ u i ((mem_Icc_iff_nrm_le _ u).mpr hu) ((mem_Icc_iff_nrm_le _ _).mpr hui)]
  exact mul_div_right_comm _ _ _

open Classical in
def potential (c : Fin r → ℤ) : (Fin r → ℤ) → A :=
  if h : IsGoodCorner t ht b T w c then
    Classical.choose (exists_normalized_potential t ht b T w c h)
  else fun _ => 1

theorem potential_spec (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) :
    potential t ht b T w c 0 = 1 ∧ ∀ u i, nrm u ≤ T.ρ → nrm (u + Pi.single i 1) ≤ T.ρ →
      potential t ht b T w c (u + Pi.single i 1) =
        potential t ht b T w c u * boxWeight t ht b w c u i := by
  unfold potential
  rw [dite_eq_left hc]
  exact Classical.choose_spec (exists_normalized_potential t ht b T w c hc)

theorem potential_add_mem (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) (l : Fin r → ℤ)
    (hl : l ∈ stabilizerLattice t ht b) (u : Fin r → ℤ) (hu : nrm u ≤ T.ρ)
    (hul : nrm (u + l) ≤ T.ρ) (hlρ : nrm l ≤ T.ρ) :
    potential t ht b T w c (u + l) = potential t ht b T w c u * potential t ht b T w c l := by
  obtain ⟨h0, hstep⟩ := potential_spec t ht b T w c hc
  have h := div_eq_div_of_periodic (fun _ => -(T.ρ : ℤ)) (fun _ => (T.ρ : ℤ))
    (boxWeight t ht b w c) (potential t ht b T w c)
    (fun z i hz hzi => hstep z i ((mem_Icc_iff_nrm_le _ z).mp hz) ((mem_Icc_iff_nrm_le _ _).mp hzi))
    l (fun z i => by
      simp only [boxWeight]
      rw [← add_assoc, latticeAction_add_apply, (mem_stabilizerLattice t ht b l).mp hl])
    u 0 ((mem_Icc_iff_nrm_le _ u).mpr hu) ((mem_Icc_iff_nrm_le _ _).mpr hul)
    ((mem_Icc_iff_nrm_le _ _).mpr (by simp)) ((mem_Icc_iff_nrm_le _ _).mpr (by simpa using hlρ))
  rw [zero_add, h0, div_one] at h
  rw [← h, mul_div_cancel]

theorem potential_nsmul (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) (l : Fin r → ℤ)
    (hl : l ∈ stabilizerLattice t ht b) (β : ℕ) (hlβ : nrm l ≤ β) (hβ : β ≤ T.ρ) (u : Fin r → ℤ) :
    ∀ m : ℕ, nrm u + m * β ≤ T.ρ →
      potential t ht b T w c (u + (m : ℤ) • l) =
        potential t ht b T w c u * potential t ht b T w c l ^ m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm' : nrm u + m * β ≤ T.ρ := le_trans (by nlinarith) hm
    have h1 : nrm (u + (m : ℤ) • l) ≤ nrm u + m * β :=
      (nrm_add_le _ _).trans (Nat.add_le_add_left ((nrm_zsmul_le _ _).trans (by
        rw [Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hlβ)) _)
    have h2 : nrm (u + (m : ℤ) • l + l) ≤ T.ρ := by
      refine (nrm_add_le _ _).trans ?_
      have := Nat.add_le_add h1 hlβ
      nlinarith
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc,
      potential_add_mem t ht b T w c hc l hl _ (h1.trans hm') h2 (hlβ.trans hβ), ih hm', pow_succ,
      mul_assoc]

theorem potential_zsmul (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) (l : Fin r → ℤ)
    (hl : l ∈ stabilizerLattice t ht b) (β : ℕ) (hlβ : nrm l ≤ β) (hβ : β ≤ T.ρ) (u : Fin r → ℤ)
    (n : ℤ) (hn : nrm u + n.natAbs * β ≤ T.ρ) :
    potential t ht b T w c (u + n • l) =
      potential t ht b T w c u * potential t ht b T w c l ^ n := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, zpow_natCast]
    exact potential_nsmul t ht b T w c hc l hl β hlβ hβ u _ hn
  · have hl' : -l ∈ stabilizerLattice t ht b := (stabilizerLattice t ht b).neg_mem hl
    have hinv : potential t ht b T w c (-l) = (potential t ht b T w c l)⁻¹ := by
      have e := potential_add_mem t ht b T w c hc (-l) hl' l (hlβ.trans hβ) (by simp)
        (by rw [nrm_neg]; exact hlβ.trans hβ)
      rw [add_neg_cancel, (potential_spec t ht b T w c hc).1] at e
      exact (eq_inv_of_mul_eq_one_right e.symm)
    have key := potential_nsmul t ht b T w c hc (-l) hl' β (by rw [nrm_neg]; exact hlβ) hβ u
      n.natAbs hn
    rw [h, neg_smul, ← smul_neg, zpow_neg, zpow_natCast, key, hinv, inv_pow]

theorem potential_sum (c : Fin r → ℤ) (hc : IsGoodCorner t ht b T w c) (z : Fin r → ℤ)
    (n : Fin T.q → ℤ) (hn : ∀ k, (n k).natAbs ≤ T.B) (hz : nrm z ≤ T.δ + 1) :
    potential t ht b T w c (z + ∑ k, n k • T.gH k) =
      potential t ht b T w c z * ∏ k, potential t ht b T w c (T.gH k) ^ n k := by
  by_cases h : T.q * T.B = 0
  · have hn0 : n = 0 := by
      funext i
      have hi := i.isLt
      have := hn i
      rcases Nat.mul_eq_zero.mp h with hq | hB <;> simp only [Pi.zero_apply] <;> omega
    simp [hn0]
  have hβρ : T.β ≤ T.ρ :=
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans
      ((Nat.le_add_left _ _).trans T.radius)
  suffices key : ∀ S : Finset (Fin T.q), ∀ z : Fin r → ℤ, nrm z + S.card * (T.B * T.β) ≤ T.ρ →
      potential t ht b T w c (z + ∑ k ∈ S, n k • T.gH k) =
        potential t ht b T w c z * ∏ k ∈ S, potential t ht b T w c (T.gH k) ^ n k by
    refine key univ z ?_
    rw [card_univ, Fintype.card_fin]
    have := T.radius
    nlinarith
  intro S
  induction S using Finset.induction_on with
  | empty => intro z _; simp
  | @insert a S haS ih =>
    intro z hzS
    rw [card_insert_of_notMem haS] at hzS
    have h1 : nrm (z + n a • T.gH a) ≤ nrm z + T.B * T.β :=
      (nrm_add_le _ _).trans (Nat.add_le_add_left ((nrm_zsmul_le _ _).trans
        (Nat.mul_le_mul (hn a) (T.gH_nrm a))) _)
    rw [sum_insert haS, ← add_assoc, ih _ (by nlinarith), prod_insert haS,
      potential_zsmul t ht b T w c hc (T.gH a) (T.gH_mem a) T.β (T.gH_nrm a) hβρ z (n a)
        (by
          rw [add_mul, one_mul] at hzS
          exact (Nat.add_le_add_left (Nat.mul_le_mul_right T.β (hn a)) _).trans
            ((Nat.add_le_add_left (Nat.le_add_left _ _) _).trans hzS)), mul_assoc]

def extPotential (c z : Fin r → ℤ) : A :=
  potential t ht b T w c (T.red z) * ∏ k, potential t ht b T w c (T.gH k) ^ T.coefH z k

theorem extPotential_add (c z : Fin r → ℤ) (n : Fin T.q → ℤ) (m : Fin T.a → ℤ) :
    extPotential t ht b T w c (z + ∑ k, n k • T.gH k + ∑ j, m j • T.gC j) =
      extPotential t ht b T w c z * ∏ k, potential t ht b T w c (T.gH k) ^ n k := by
  obtain ⟨h1, h2, _⟩ := T.red_add_lattice z n m
  simp only [extPotential, h1, h2, Pi.add_apply, zpow_add, prod_mul_distrib, mul_assoc]

theorem extPotential_of_mem (c d : Fin r → ℤ) (hd : d ∈ T.D) :
    extPotential t ht b T w c d = potential t ht b T w c d := by
  obtain ⟨h1, h2⟩ := T.red_of_mem d hd
  simp [extPotential, h1, h2]

theorem extPotential_div_eq (c z : Fin r → ℤ) (v : Fin r → ℤ) :
    extPotential t ht b T w c (T.red z + v) / extPotential t ht b T w c (T.red z) =
      extPotential t ht b T w c (z + v) / extPotential t ht b T w c z := by
  have e1 : z + v = (T.red z + v) + ∑ k, T.coefH z k • T.gH k + ∑ j, T.coefC z j • T.gC j := by
    conv_lhs => rw [T.decomp z]
    abel
  have e2 : z = T.red z + ∑ k, T.coefH z k • T.gH k + ∑ j, T.coefC z j • T.gC j := T.decomp z
  conv_rhs => rw [e1, e2]
  rw [extPotential_add, extPotential_add, ← T.decomp z]
  exact (mul_div_mul_right_eq_div _ _ _).symm

open Classical in
def newWeight (i : Fin r) (x : X) : A :=
  if IsRegular t ht b T w x then
    extPotential t ht b T w (tileCorner t ht b T x) (tilePoint t ht b T x + Pi.single i 1) /
      extPotential t ht b T w (tileCorner t ht b T x) (tilePoint t ht b T x)
  else 1

theorem newWeight_cocycle (i j : Fin r) (x : X) :
    newWeight t ht b T w i x * newWeight t ht b T w j (newPerm t ht b T w i x) =
      newWeight t ht b T w j x * newWeight t ht b T w i (newPerm t ht b T w j x) := by
  by_cases hx : IsRegular t ht b T w x
  · obtain ⟨hi1, hi2, hi3⟩ := newPerm_regular t ht b T w i x hx
    obtain ⟨hj1, hj2, hj3⟩ := newPerm_regular t ht b T w j x hx
    simp only [newWeight, ite_eq_left hx, ite_eq_left hi1, ite_eq_left hj1, hi2, hi3, hj2, hj3]
    rw [extPotential_div_eq, extPotential_div_eq, div_mul_div_cancel', div_mul_div_cancel',
      add_right_comm]
  · rw [newPerm_of_not_regular t ht b T w i x hx,
      newPerm_of_not_regular t ht b T w j x hx]
    exact mul_comm _ _

def IsInner {Λ : AddSubgroup (Fin r → ℤ)} (T : TilingData r Λ θ η')
    (d : Fin r → ℤ) (i : Fin r) : Prop :=
  T.coefC (d + Pi.single i 1) = 0 ∧ ∀ k, (T.coefH (d + Pi.single i 1) k).natAbs ≤ T.B

omit [Fintype X] in
theorem decomp_of_inner (d : Fin r → ℤ) (i : Fin r) (hin : IsInner T d i) :
    d + Pi.single i 1 = T.red (d + Pi.single i 1) +
      ∑ k, T.coefH (d + Pi.single i 1) k • T.gH k := by
  conv_lhs => rw [T.decomp (d + Pi.single i 1)]
  rw [hin.1]
  simp

theorem newPerm_eq_of_inner (i : Fin r) (x : X) (hx : IsRegular t ht b T w x)
    (hin : IsInner T (tilePoint t ht b T x) i) : newPerm t ht b T w i x = t i x := by
  rw [newPerm_of_regular t ht b T w i x hx]
  set d := tilePoint t ht b T x
  set c := tileCorner t ht b T x
  have hmem : ∑ k, T.coefH (d + Pi.single i 1) k • T.gH k ∈ stabilizerLattice t ht b :=
    (stabilizerLattice t ht b).sum_mem fun k _ => (stabilizerLattice t ht b).zsmul_mem
      (T.gH_mem k) _
  have e := decomp_of_inner t ht b T d i hin
  calc latticeAction t ht (c + T.red (d + Pi.single i 1)) b
      = latticeAction t ht (c + T.red (d + Pi.single i 1))
          (latticeAction t ht (∑ k, T.coefH (d + Pi.single i 1) k • T.gH k) b) := by
        rw [(mem_stabilizerLattice t ht b _).mp hmem]
    _ = latticeAction t ht (c + d + Pi.single i 1) b := by
        rw [← latticeAction_add_apply, add_assoc c, add_assoc c, ← e]
    _ = t i x := by
        rw [latticeAction_add_single_apply, latticeAction_tile t ht b T x hx.1]

theorem newWeight_eq_of_inner (i : Fin r) (x : X) (hx : IsRegular t ht b T w x)
    (hin : IsInner T (tilePoint t ht b T x) i) : newWeight t ht b T w i x = w i x := by
  have hc : IsGoodCorner t ht b T w (tileCorner t ht b T x) := hx.2.2
  set d := tilePoint t ht b T x with hd
  set c := tileCorner t ht b T x with hcdef
  have hdD : d ∈ T.D := T.red_mem _
  have hdn : nrm d ≤ T.δ := T.D_nrm d hdD
  have hdi : nrm (d + Pi.single i 1) ≤ T.ρ := by
    have := (nrm_add_le d (Pi.single i 1)).trans (Nat.add_le_add hdn (nrm_single_le i 1))
    have hr := T.radius
    simp only [Int.natAbs_one] at this
    omega
  have hdρ : nrm d ≤ T.ρ := by have hr := T.radius; omega
  have e := decomp_of_inner t ht b T d i hin
  have hE1 : extPotential t ht b T w c (d + Pi.single i 1) =
      potential t ht b T w c (d + Pi.single i 1) := by
    conv_lhs => rw [e]
    have h := extPotential_add t ht b T w c (T.red (d + Pi.single i 1))
      (T.coefH (d + Pi.single i 1)) 0
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at h
    rw [h, extPotential_of_mem t ht b T w c _ (T.red_mem _), ← potential_sum t ht b T w c hc _ _
      hin.2 ((T.D_nrm _ (T.red_mem _)).trans (Nat.le_succ _)), ← e]
  have hE0 : extPotential t ht b T w c d = potential t ht b T w c d :=
    extPotential_of_mem t ht b T w c d hdD
  simp only [newWeight, ite_eq_left hx]
  rw [← hd, ← hcdef, hE1, hE0, ((potential_spec t ht b T w c hc).2 d i hdρ hdi),
    mul_div_cancel_left]
  · simp only [boxWeight, hcdef, hd]
    rw [latticeAction_tile t ht b T x hx.1]

end

end B0174
