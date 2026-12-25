module

public import B0122.Analysis.BranchEstimates
public import B0122.Analysis.PhaseOfSum
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace B0122

open B0077

theorem abs_le_of_sq_add_sq_le {s t δ : ℝ} (hδ : 0 ≤ δ) (h : s ^ 2 + t ^ 2 ≤ δ ^ 2) :
    |s| ≤ δ := by
  have : s ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg t]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem one_sub_projective (a b : ℝ) (hd : 0 < 1 + a + b) :
    1 - a / (1 + a + b) - b / (1 + a + b) = 1 / (1 + a + b) := by
  field_simp
  ring

theorem two_rpow_le_two_rpow {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

noncomputable def normalizedDistSq (x g : ℝ × ℝ) : ℝ :=
  (x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
    (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2

theorem branchTotal_le_half {κ : ℝ} (hκ : 0 ≤ κ) {L : ℕ} {G : Finset (ℝ × ℝ)}
    (hG : (G.card : ℝ) ≤ L) (hL : (1 + L * 1) * (2 : ℝ) ^ (-(κ / 10 * L)) ≤ 1 / 2) :
    branchTotal κ L G ≤ 1 / 2 := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hle : ∀ g ∈ G, (2 : ℝ) ^ (-(L * weightExponent κ g)) ≤ (2 : ℝ) ^ (-(κ / 10 * L)) :=
    fun g _ => two_rpow_le_two_rpow (by
      have := mul_le_mul_of_nonneg_left (weightExponent_ge hκ g) hL0
      linarith)
  have h1 : branchTotal κ L G ≤ G.card * (2 : ℝ) ^ (-(κ / 10 * L)) := by
    unfold branchTotal
    exact (Finset.sum_le_card_nsmul _ _ _ hle).trans (by rw [nsmul_eq_mul])
  have h3 : 0 ≤ (2 : ℝ) ^ (-(κ / 10 * L)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h4 : (G.card : ℝ) * (2 : ℝ) ^ (-(κ / 10 * L)) ≤ L * (2 : ℝ) ^ (-(κ / 10 * L)) :=
    mul_le_mul_of_nonneg_right hG h3
  linarith

theorem normalizedDistSq_le {x g : ℝ × ℝ} {δ : ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2)
    (hg1 : 0 ≤ g.1) (hg2 : 0 ≤ g.2) (h1 : |x.1 - g.1| ≤ δ / 4) (h2 : |x.2 - g.2| ≤ δ / 4) :
    normalizedDistSq x g ≤ δ ^ 2 / 2 := by
  have e1 := abs_div_sub_div_le hx1 hx2 hg1 hg2
  have e2 := abs_div_sub_div_le' hx1 hx2 hg1 hg2
  have k1 : |x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)| ≤ δ / 2 := by linarith
  have k2 : |x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)| ≤ δ / 2 := by linarith
  have s1 := pow_le_pow_left₀ (abs_nonneg _) k1 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) k2 2
  rw [sq_abs] at s1 s2
  unfold normalizedDistSq
  linarith

theorem abs_sub_le_of_normalizedDistSq_le {x g : ℝ × ℝ} {D δ ρ : ℝ} (hx1 : 0 ≤ x.1)
    (hx2 : 0 ≤ x.2) (hg1 : 0 ≤ g.1) (hg2 : 0 ≤ g.2) (hD : x.1 + x.2 ≤ D) (hδ0 : 0 ≤ δ)
    (hδs : 4 * δ * (1 + D) ≤ 1) (hδρ : 4 * δ * (1 + D) ^ 2 ≤ ρ)
    (h : normalizedDistSq x g ≤ δ ^ 2) :
    |x.1 - g.1| ≤ ρ ∧ |x.2 - g.2| ≤ ρ := by
  unfold normalizedDistSq at h
  have hd : 0 < 1 + x.1 + x.2 := by linarith
  have hdg : 0 < 1 + g.1 + g.2 := by linarith
  have hD1 : 0 < 1 + D := by linarith
  have h1 : |x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)| ≤ δ := abs_le_of_sq_add_sq_le hδ0 h
  have h2 : |x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)| ≤ δ :=
    abs_le_of_sq_add_sq_le (t := x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) hδ0
      (by linarith)
  have e1 := one_sub_projective x.1 x.2 hd
  have e2 := one_sub_projective g.1 g.2 hdg
  have hs : 1 ≤ (1 + D) * (1 / (1 + x.1 + x.2)) := by
    rw [mul_one_div, one_le_div hd]
    linarith
  have hlow : 1 / (1 + x.1 + x.2) - 2 * δ ≤ 1 / (1 + g.1 + g.2) := by
    have := (abs_le.mp h1).1
    have := (abs_le.mp h2).1
    linarith
  have hm := mul_le_mul_of_nonneg_left hlow hD1.le
  have key : 1 ≤ 2 * (1 + D) / (1 + g.1 + g.2) := by
    have : 1 ≤ 2 * ((1 + D) * (1 / (1 + g.1 + g.2))) := by linarith
    rwa [mul_one_div, ← mul_div_assoc] at this
  rw [le_div_iff₀ hdg, one_mul] at key
  have hprod : 2 * δ * ((1 + x.1 + x.2) * (1 + g.1 + g.2)) ≤ ρ := by
    have h6 : (1 + x.1 + x.2) * (1 + g.1 + g.2) ≤ (1 + D) * (2 * (1 + D)) :=
      mul_le_mul (by linarith) key hdg.le hD1.le
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ 2 * δ)
    linarith
  refine ⟨(abs_sub_le_of_projective hx1 hx2 hg1 hg2 h1 h2).trans hprod, ?_⟩
  have h1' : |x.2 / (1 + x.2 + x.1) - g.2 / (1 + g.2 + g.1)| ≤ δ := by
    rw [show 1 + x.2 + x.1 = 1 + x.1 + x.2 by ring, show 1 + g.2 + g.1 = 1 + g.1 + g.2 by ring]
    exact h2
  have h2' : |x.1 / (1 + x.2 + x.1) - g.1 / (1 + g.2 + g.1)| ≤ δ := by
    rw [show 1 + x.2 + x.1 = 1 + x.1 + x.2 by ring, show 1 + g.2 + g.1 = 1 + g.1 + g.2 by ring]
    exact h1
  have := abs_sub_le_of_projective hx2 hx1 hg2 hg1 h1' h2'
  rw [show 1 + x.2 + x.1 = 1 + x.1 + x.2 by ring,
    show 1 + g.2 + g.1 = 1 + g.1 + g.2 by ring] at this
  exact this.trans hprod

theorem branchCoefficient_ge {κ δ : ℝ} (hκ : 0 ≤ κ) (L : ℕ) {g x : ℝ × ℝ} (hg1 : 0 ≤ g.1)
    (hg2 : 0 ≤ g.2) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) (h : normalizedDistSq x g ≤ δ ^ 2 / 2) :
    (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) * (exponentProfile κ (x.1 / (1 + x.1 + x.2))
      (x.2 / (1 + x.1 + x.2)) + κ * δ ^ 2 / 40))) ≤ branchCoefficient κ L g x := by
  rw [branchCoefficient_eq]
  apply two_rpow_le_two_rpow
  have h1 := (exponent_le hκ L hg1 hg2 hx1 hx2).1
  unfold normalizedDistSq at h
  have h3 : κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
      (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20 ≤ κ * δ ^ 2 / 40 := by
    have := mul_le_mul_of_nonneg_left h hκ
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Nat.cast_nonneg L) (by linarith) : (0 : ℝ) ≤ L * (1 + x.1 + x.2))
  linarith

theorem branchCoefficient_le {κ δ D : ℝ} (hκ : 0 ≤ κ) (L : ℕ) {g x : ℝ × ℝ} (hg1 : 0 ≤ g.1)
    (hg2 : 0 ≤ g.2) (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) (hD : x.1 + x.2 ≤ D)
    (h : δ ^ 2 < normalizedDistSq x g) :
    branchCoefficient κ L g x ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) + κ * δ ^ 2 / 20))) := by
  rw [branchCoefficient_eq, ← Real.rpow_add (by norm_num)]
  apply two_rpow_le_two_rpow
  have h2 := (exponent_le hκ L hg1 hg2 hx1 hx2).2
  unfold normalizedDistSq at h
  have h3 : κ * δ ^ 2 / 20 ≤ κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
      (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20 := by
    have := mul_le_mul_of_nonneg_left h.le hκ
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Nat.cast_nonneg L) (by linarith) : (0 : ℝ) ≤ L * (1 + x.1 + x.2))
  linarith

theorem referenceCoefficient_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (L : ℕ)
    (G : Finset (ℝ × ℝ)) {x : ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2)
    (hκx : κ ≤ (x.1 + x.2) / (1 + x.1 + x.2)) (hQ0 : 0 ≤ branchTotal κ L G)
    (hQ : branchTotal κ L G ≤ 1) :
    |referenceCoefficient κ L G x| ≤ (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) *
      (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) + 7 * κ / 10))) := by
  have hd : 0 < 1 + x.1 + x.2 := by linarith
  unfold referenceCoefficient
  have hq1 : 0 ≤ 1 - branchTotal κ L G := by linarith
  have hq2 : (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) ≤ 1 :=
    Real.rpow_le_one hq1 (by linarith) (by linarith)
  have hq3 : 0 ≤ (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) := Real.rpow_nonneg hq1 _
  have h2pos : 0 < (2 : ℝ) ^ (-((x.1 + x.2) * L)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [abs_of_nonneg (mul_nonneg hq3 h2pos.le)]
  refine (mul_le_of_le_one_left h2pos.le hq2).trans (two_rpow_le_two_rpow ?_)
  have hp : (1 + x.1 + x.2) * (x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2)) = x.1 + x.2 := by
    rw [← add_div, mul_div_assoc', mul_comm, mul_div_assoc, div_self hd.ne', mul_one]
  have hk : κ ≤ x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2) := by rwa [← add_div]
  have hp1 : 0 ≤ x.1 / (1 + x.1 + x.2) := div_nonneg hx1 hd.le
  have hp2 : 0 ≤ x.2 / (1 + x.1 + x.2) := div_nonneg hx2 hd.le
  have hgap : exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) + 7 * κ / 10 ≤
      x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2) := by
    unfold exponentProfile
    nlinarith [sq_nonneg (x.1 / (1 + x.1 + x.2)), sq_nonneg (x.2 / (1 + x.1 + x.2)),
      mul_nonneg hκ0 (add_nonneg hp1 hp2), mul_nonneg (sub_nonneg.mpr hκ1) (add_nonneg hp1 hp2)]
  have h5 := mul_le_mul_of_nonneg_left hgap
    (mul_nonneg (Nat.cast_nonneg L) hd.le : (0 : ℝ) ≤ L * (1 + x.1 + x.2))
  have hp' : (L : ℝ) * (1 + x.1 + x.2) * (x.1 / (1 + x.1 + x.2) + x.2 / (1 + x.1 + x.2)) =
      (x.1 + x.2) * L := by
    rw [mul_assoc, hp, mul_comm]
  linarith

theorem two_rpow_le_mul_two_rpow {L d F u v c : ℝ} (hL : 0 ≤ L) (hd : 1 ≤ d) (hc : 0 ≤ c)
    (huv : u + c ≤ v) :
    (2 : ℝ) ^ (-(L * d * (F + v))) ≤ (2 : ℝ) ^ (-(L * d * (F + u))) * (2 : ℝ) ^ (-(c * L)) := by
  rw [← Real.rpow_add (by norm_num)]
  apply two_rpow_le_two_rpow
  have h1 : c * L ≤ c * L * d := le_mul_of_one_le_right (mul_nonneg hc hL) hd
  have h2 : L * d * (u + c) ≤ L * d * v :=
    mul_le_mul_of_nonneg_left huv (mul_nonneg hL (by linarith))
  linarith

theorem phase_branchSum_near_at {κ D δ ρ μ ε : ℝ} {L : ℕ} {G : Finset (ℝ × ℝ)}
    {W : ℝ × ℝ → ℝ × ℝ → ℂ} {u : ℂ} {x : ℝ × ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκx : κ ≤ (x.1 + x.2) / (1 + x.1 + x.2))
    (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) (hD : x.1 + x.2 ≤ D)
    (hG0 : ∀ g ∈ G, 0 ≤ g.1 ∧ 0 ≤ g.2) (hGcard : (G.card : ℝ) ≤ L)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδs : 4 * δ * (1 + D) ≤ 1) (hδρ : 4 * δ * (1 + D) ^ 2 ≤ ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 0 < μ) (hQ : branchTotal κ L G ≤ 1 / 2)
    (hsmall : (1 + L * (2 : ℝ) ^ D) * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L)) ≤
      μ * (3 * ε ^ 2 / 16))
    (hgrid : ∃ g ∈ G, normalizedDistSq x g ≤ δ ^ 2 / 2)
    (hW1 : ∀ g ∈ G, ‖W g x‖ ≤ 1) (hW2 : ∀ g ∈ G, μ ≤ ‖W g x‖)
    (hW3 : ∀ g ∈ G, |x.1 - g.1| ≤ ρ → |x.2 - g.2| ≤ ρ → ‖phase (W g x) - u‖ ≤ ε / 2)
    (hu : ‖u‖ = 1) :
    branchSum κ L G W x ≠ 0 ∧ ‖phase (branchSum κ L G W x) - u‖ ≤ ε := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ → ℂ, z = fun g => (branchCoefficient κ L g x : ℂ) * W g x :=
    ⟨_, rfl⟩
  have hzg : ∀ g, z g = (branchCoefficient κ L g x : ℂ) * W g x := fun g => by rw [hz]
  have hsplit : branchSum κ L G W x =
      ∑ g ∈ G.filter (fun g => normalizedDistSq x g ≤ δ ^ 2), z g +
        ((referenceCoefficient κ L G x : ℂ) +
          ∑ g ∈ G.filter (fun g => ¬ normalizedDistSq x g ≤ δ ^ 2), z g) := by
    rw [← add_assoc, add_comm _ (referenceCoefficient κ L G x : ℂ), add_assoc,
      Finset.sum_filter_add_sum_filter_not, hz]
    rfl
  have hcoef : ∀ g, 0 < branchCoefficient κ L g x := fun g => by
    rw [branchCoefficient_eq]
    exact Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨gs, hgs, hgsd⟩ := hgrid
  have hgsS : gs ∈ G.filter (fun g => normalizedDistSq x g ≤ δ ^ 2) :=
    Finset.mem_filter.mpr ⟨hgs, hgsd.trans (half_le_self (sq_nonneg δ))⟩
  obtain ⟨F, hF⟩ : ∃ F, F = exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + x.1 + x.2 := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hnear : ∀ g ∈ G.filter (fun g => normalizedDistSq x g ≤ δ ^ 2),
      ‖z g / (‖z g‖ : ℂ) - u‖ ≤ ε / 2 := by
    intro g hg
    obtain ⟨hgG, hgd⟩ := Finset.mem_filter.mp hg
    obtain ⟨h1, h2⟩ := abs_sub_le_of_normalizedDistSq_le hx1 hx2 (hG0 g hgG).1 (hG0 g hgG).2
      hD hδ0.le hδs hδρ hgd
    have e : z g / (‖z g‖ : ℂ) = phase (W g x) := by
      rw [hzg]
      exact phase_ofReal_mul (hcoef g) (W g x)
    rw [e]
    exact hW3 g hgG h1 h2
  have hzs : μ * (2 : ℝ) ^ (-(L * d * (F + κ * δ ^ 2 / 40))) ≤ ‖z gs‖ := by
    have hb := branchCoefficient_ge hκ0.le L (hG0 gs hgs).1 (hG0 gs hgs).2 hx1 hx2 hgsd
    rw [← hF, ← hd] at hb
    rw [hzg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcoef gs).le]
    exact (mul_comm _ _).trans_le (mul_le_mul hb (hW2 gs hgs) hμ.le (hcoef gs).le)
  have hfar : ∀ g ∈ G.filter (fun g => ¬ normalizedDistSq x g ≤ δ ^ 2),
      ‖z g‖ ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ (-(L * d * (F + κ * δ ^ 2 / 20))) := by
    intro g hg
    obtain ⟨hgG, hgd⟩ := Finset.mem_filter.mp hg
    have hb := branchCoefficient_le (δ := δ) hκ0.le L (hG0 g hgG).1 (hG0 g hgG).2 hx1 hx2 hD
      (not_le.mp hgd)
    rw [← hF, ← hd] at hb
    rw [hzg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcoef g).le]
    exact (mul_le_of_le_one_right (hcoef g).le (hW1 g hgG)).trans hb
  have href : ‖(referenceCoefficient κ L G x : ℂ)‖ ≤
      (2 : ℝ) ^ (-(L * d * (F + 7 * κ / 10))) := by
    have hb := referenceCoefficient_le hκ0.le hκ1.le L G hx1 hx2 hκx
      (Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos (by norm_num) _).le) (by linarith)
    rw [← hF, ← hd] at hb
    rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨E, hE⟩ : ∃ E, E = (2 : ℝ) ^ (-(L * d * (F + κ * δ ^ 2 / 40))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 ≤ κ * δ ^ 2 / 40 := by positivity
  have hx1' : (2 : ℝ) ^ (-(L * d * (F + 7 * κ / 10))) ≤ E * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L)) := by
    rw [hE]
    refine two_rpow_le_mul_two_rpow hL0 hd1 hc ?_
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0.le hδ1 : δ ^ 2 ≤ 1) hκ0.le
    linarith
  have hx2' : (2 : ℝ) ^ (-(L * d * (F + κ * δ ^ 2 / 20))) ≤
      E * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L)) := by
    rw [hE]
    exact two_rpow_le_mul_two_rpow hL0 hd1 hc (by linarith)
  have hSsum : μ * E ≤ ∑ g ∈ G.filter (fun g => normalizedDistSq x g ≤ δ ^ 2), ‖z g‖ :=
    (hE ▸ hzs).trans (Finset.single_le_sum (fun g _ => norm_nonneg (z g)) hgsS)
  have hfarsum : ‖∑ g ∈ G.filter (fun g => ¬ normalizedDistSq x g ≤ δ ^ 2), z g‖ ≤
      L * ((2 : ℝ) ^ D * (2 : ℝ) ^ (-(L * d * (F + κ * δ ^ 2 / 20)))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hfar).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hGcard)
      (by positivity)
  have h2D : 0 < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
  have hRle : ‖(referenceCoefficient κ L G x : ℂ) +
      ∑ g ∈ G.filter (fun g => ¬ normalizedDistSq x g ≤ δ ^ 2), z g‖ ≤
      3 * ε ^ 2 / 16 * ∑ g ∈ G.filter (fun g => normalizedDistSq x g ≤ δ ^ 2), ‖z g‖ := by
    calc _ ≤ ‖(referenceCoefficient κ L G x : ℂ)‖ +
          ‖∑ g ∈ G.filter (fun g => ¬ normalizedDistSq x g ≤ δ ^ 2), z g‖ := norm_add_le _ _
      _ ≤ E * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L)) +
          L * ((2 : ℝ) ^ D * (E * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L)))) := by
          refine add_le_add (href.trans hx1') (hfarsum.trans ?_)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2' h2D.le) hL0
      _ = E * ((1 + L * (2 : ℝ) ^ D) * (2 : ℝ) ^ (-(κ * δ ^ 2 / 40 * L))) := by ring
      _ ≤ E * (μ * (3 * ε ^ 2 / 16)) := mul_le_mul_of_nonneg_left hsmall hE0.le
      _ = 3 * ε ^ 2 / 16 * (μ * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSsum (by positivity)
  have hpos : 0 < 1 - (ε / 2) ^ 2 / 2 - 3 * ε ^ 2 / 16 := by nlinarith
  obtain ⟨hne, hbd⟩ := phase_sum_add_near _ z u _ (ε / 2) (3 * ε ^ 2 / 16) ⟨gs, hgsS⟩ hu
    (fun g hg => by
      rw [hzg]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hcoef g).ne') (fun h => by
        have := hW2 g (Finset.mem_filter.mp hg).1
        rw [h, norm_zero] at this
        linarith)) hnear hRle hpos
  have hsqrt : Real.sqrt ((ε / 2) ^ 2 + 4 * (3 * ε ^ 2 / 16)) = ε := by
    rw [show (ε / 2) ^ 2 + 4 * (3 * ε ^ 2 / 16) = ε ^ 2 by ring]
    exact Real.sqrt_sq hε.le
  rw [hsqrt] at hbd
  rw [hsplit]
  exact ⟨hne, hbd⟩

theorem phase_branchSum_near {η κ : ℝ} (hη : 0 < η) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκ : ∀ x : ℝ × ℝ, η ≤ x.1 → η ≤ x.2 → κ ≤ (x.1 + x.2) / (1 + x.1 + x.2))
    (G : ℕ → Finset (ℝ × ℝ)) (hGη : ∀ L, ∀ g ∈ G L, η ≤ g.1 ∧ η ≤ g.2)
    (hGcard : ∀ L, ((G L).card : ℝ) ≤ L)
    (hGdense : ∀ B ε₀ : ℝ, 0 < ε₀ → ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∃ g ∈ G L, |x.1 - g.1| ≤ ε₀ ∧ |x.2 - g.2| ≤ ε₀)
    (W : ℕ → ℝ × ℝ → ℝ × ℝ → ℂ)
    (hW1 : ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖W L g x‖ ≤ 1)
    (hW2 : ∀ B, ∃ μ > 0, ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B, μ ≤ ‖W L g x‖)
    (hW3 : ∀ B ε', 0 < ε' → ∃ ρ > 0, ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∀ x' ∈ Set.Icc η B ×ˢ Set.Icc η B, |x.1 - x'.1| ≤ ρ → |x.2 - x'.2| ≤ ρ →
        ‖phase (W L g x) - phase (W L g x')‖ ≤ ε')
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1)
    (hW4 : ∀ L, ∀ g ∈ G L, phase (W L g g) = f g)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKsub : K ⊆ Set.Ici η ×ˢ Set.Ici η)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K, branchSum κ L (G L) (W L) x ≠ 0 ∧
      ‖phase (branchSum κ L (G L) (W L) x) - f x‖ ≤ ε := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨B, hB⟩ : ∃ B, B = max r η := ⟨_, rfl⟩
  have hBη : η ≤ B := by rw [hB]; exact le_max_right _ _
  have hKB : ∀ x ∈ K, x ∈ Set.Icc η B ×ˢ Set.Icc η B := by
    intro x hx
    have hx0 := hKsub hx
    have hn : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hr hx)
    have h1 : x.1 ≤ r := (le_abs_self _).trans ((norm_fst_le x).trans hn)
    have h2 : x.2 ≤ r := (le_abs_self _).trans ((norm_snd_le x).trans hn)
    have hrB : r ≤ B := by rw [hB]; exact le_max_left _ _
    exact ⟨⟨hx0.1, h1.trans hrB⟩, ⟨hx0.2, h2.trans hrB⟩⟩
  have hboxsub : Set.Icc η (B + 1) ×ˢ Set.Icc η (B + 1) ⊆ Set.Ici η ×ˢ Set.Ici η :=
    Set.prod_mono (fun y hy => hy.1) (fun y hy => hy.1)
  obtain ⟨μ, hμ, hμW⟩ := hW2 (B + 1)
  have hfu : UniformContinuousOn f (Set.Icc η (B + 1) ×ˢ Set.Icc η (B + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono hboxsub)
  obtain ⟨δf, hδf, hfδ⟩ := Metric.uniformContinuousOn_iff.mp hfu (ε / 4) (by positivity)
  obtain ⟨ρW, hρW, hWρ⟩ := hW3 (B + 1) (ε / 4) (by positivity)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (min (δf / 2) ρW) 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (lt_min (by positivity) hρW) one_pos
  have hρf : ρ ≤ δf / 2 := by rw [hρ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρW' : ρ ≤ ρW := by rw [hρ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_right _ _
  have hD0 : 0 < 1 + 2 * B := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ρ / (4 * (1 + 2 * B) ^ 2)) (1 / (4 * (1 + 2 * B))) :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by positivity)
  have hδs : 4 * δ * (1 + 2 * B) ≤ 1 := by
    have h : δ ≤ 1 / (4 * (1 + 2 * B)) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hδρ : 4 * δ * (1 + 2 * B) ^ 2 ≤ ρ := by
    have h : δ ≤ ρ / (4 * (1 + 2 * B) ^ 2) := by rw [hδ]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hδ1 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 2 * B by linarith)
      (show 0 ≤ 4 * δ by linarith)
    linarith
  obtain ⟨L₁, hL₁⟩ := hGdense B (δ / 4) (by positivity)
  obtain ⟨L₂, hL₂⟩ := eventually_mul_two_rpow_le (c := κ * δ ^ 2 / 40) (by positivity)
    ((2 : ℝ) ^ (2 * B)) (μ * (3 * ε ^ 2 / 16)) (by positivity)
  obtain ⟨L₃, hL₃⟩ := eventually_mul_two_rpow_le (c := κ / 10) (by positivity) 1 (1 / 2)
    (by norm_num)
  refine ⟨max (max L₁ L₂) L₃, fun L hL x hx => ?_⟩
  have hLL₁ : L ≥ L₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLL₂ : L ≥ L₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLL₃ : L ≥ L₃ := (le_max_right _ _).trans hL
  have hxB := hKB x hx
  have hx0 := hKsub hx
  have hx1 : 0 ≤ x.1 := hη.le.trans hx0.1
  have hx2 : 0 ≤ x.2 := hη.le.trans hx0.2
  have hxB' : x ∈ Set.Icc η (B + 1) ×ˢ Set.Icc η (B + 1) :=
    ⟨⟨hxB.1.1, hxB.1.2.trans (by linarith)⟩, ⟨hxB.2.1, hxB.2.2.trans (by linarith)⟩⟩
  have hG0 : ∀ g ∈ G L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun g hg =>
    ⟨hη.le.trans (hGη L g hg).1, hη.le.trans (hGη L g hg).2⟩
  have hgrid : ∃ g ∈ G L, normalizedDistSq x g ≤ δ ^ 2 / 2 := by
    obtain ⟨g, hg, h1, h2⟩ := hL₁ L hLL₁ x hxB
    exact ⟨g, hg, normalizedDistSq_le hx1 hx2 (hG0 g hg).1 (hG0 g hg).2 h1 h2⟩
  have hW3' : ∀ g ∈ G L, |x.1 - g.1| ≤ ρ → |x.2 - g.2| ≤ ρ →
      ‖phase (W L g x) - f x‖ ≤ ε / 2 := by
    intro g hg h1 h2
    have hgB : g ∈ Set.Icc η (B + 1) ×ˢ Set.Icc η (B + 1) := by
      refine ⟨⟨(hGη L g hg).1, ?_⟩, ⟨(hGη L g hg).2, ?_⟩⟩
      · have := (abs_le.mp h1).1
        linarith [hxB.1.2]
      · have := (abs_le.mp h2).1
        linarith [hxB.2.2]
    have k1 : ‖phase (W L g x) - phase (W L g g)‖ ≤ ε / 4 :=
      hWρ L g hg x hxB' g hgB (h1.trans hρW') (h2.trans hρW')
    rw [hW4 L g hg] at k1
    have k2 : ‖f g - f x‖ ≤ ε / 4 := by
      have hdist : dist g x < δf := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm g.1, abs_sub_comm g.2]
        exact lt_of_le_of_lt (max_le (h1.trans hρf) (h2.trans hρf)) (by linarith)
      have := hfδ g hgB x hxB' hdist
      rw [dist_eq_norm] at this
      exact this.le
    calc ‖phase (W L g x) - f x‖ = ‖(phase (W L g x) - f g) + (f g - f x)‖ := by ring_nf
      _ ≤ ‖phase (W L g x) - f g‖ + ‖f g - f x‖ := norm_add_le _ _
      _ ≤ ε / 2 := by linarith
  exact phase_branchSum_near_at hκ0 hκ1 (hκ x hx0.1 hx0.2) hx1 hx2
    (by linarith [hxB.1.2, hxB.2.2]) hG0 (hGcard L) hδ0 hδ1 hδs hδρ hε hε1 hμ
    (branchTotal_le_half hκ0.le (hGcard L) (hL₃ L hLL₃)) (hL₂ L hLL₂) hgrid
    (fun g hg => hW1 L g hg x hx0) (fun g hg => hμW L g hg x hxB') hW3' (hf1 x hx0)

end B0122
