module

public import B0145.Modulus.CurveFamily
public import B0145.Modulus.Greedy
public import B0145.Modulus.Dyadic

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

def torsionDegree (D m₂ : ℕ) : ℕ := m₂ * curveDegree D

def torsionGrowth (D m₂ : ℕ) : ℕ :=
  2 ^ m₂ * ((torsionDegree D m₂ + 1) * (torsionDegree D m₂ + 1))

def shearConst (D : ℕ) : ℕ := D * (D * (D * (D * (D + 1) * (D * (D + 1) + 1) ^ 4)))

def kernelConst (D : ℕ) : ℕ :=
  8 * (curveDegree D + 1) ^ 3 * (D + 1) + 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) + 1

def finiteRank (D m₂ : ℕ) : ℕ := torsionDegree D m₂ * 2 ^ m₂ * ((2 * D ^ 2) * 2)

def finiteAlg (D m₂ : ℕ) : ℕ := finAlgBound (torsionDegree D m₂ * 2 ^ m₂) ((2 * D ^ 2) * 2) 2

def finiteCoef (D m₂ : ℕ) : ℕ :=
  D * torsionGrowth D m₂ + (finiteRank D m₂ ^ 2 * (finiteAlg D m₂ *
    ((1 + torsionGrowth D m₂ + D * torsionGrowth D m₂) + 2 * (D * torsionGrowth D m₂)) +
    ((1 + shearConst D + 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) *
      (torsionGrowth D m₂ + D * torsionGrowth D m₂)) +
      ((2 * D ^ 2) + 1) ^ 3 * (D * torsionGrowth D m₂))) +
    finiteRank D m₂ * ((1 + D * torsionGrowth D m₂) + D * torsionGrowth D m₂ +
      (1 + torsionGrowth D m₂)))

def torsionInput (D m₂ : ℕ) : ℕ :=
  2 + shearConst D + kernelConst D * ((D + 1) * torsionGrowth D m₂)

def kernelInput (D : ℕ) : ℕ := 1 + kernelConst D * (D + 2)

def torsionConst (D m₂ : ℕ) : ℕ :=
  (D + 1) * torsionGrowth D m₂ + finiteCoef D m₂ + (D + 1) * torsionGrowth D m₂ +
    familyConst D * torsionInput D m₂

def kernelTotalConst (D : ℕ) : ℕ := (D + 2) + familyConst D * kernelInput D + 1

theorem one_le_torsionGrowth (D m₂ : ℕ) : 1 ≤ torsionGrowth D m₂ :=
  Nat.one_le_iff_ne_zero.2 (by unfold torsionGrowth; positivity)

theorem one_le_torsionConst (D m₂ : ℕ) : 1 ≤ torsionConst D m₂ := by
  have h := one_le_torsionGrowth D m₂
  have : 1 ≤ (D + 1) * torsionGrowth D m₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold torsionConst
  omega

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem finrank_le_rk_ev2_const (A B : Module.End k V) {c : k} (hc : c ≠ 0) :
    finrank k V ≤ rk (ev2 A B (C (C c))) := by
  have e : ev2 A B (C (C c)) = c • (1 : Module.End k V) := by
    rw [ev2_C, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [e]
  have h1 := rk_add_finrank_ker (c • (1 : Module.End k V))
  have h2 : LinearMap.ker (c • (1 : Module.End k V)) = ⊥ := by
    rw [LinearMap.ker_smul _ _ hc, Module.End.one_eq_id, LinearMap.ker_id]
  rw [h2, finrank_bot] at h1
  omega

theorem rk_shear_monic_le (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D) (q : k[X][X])
    (hq : BoxLE (D - 1) q) (c : k) (x : ℕ) (hρ : rk (comm A B) ≤ x) :
    rk (ev2 (A - B ^ D) B (C (C c) * shear D q)) ≤ rk (ev2 A B q) + shearConst D * x := by
  rw [ev2_C_mul]
  refine (rk_mul_le_right _ _).trans ?_
  have h1 := rk_le_rk_add_rk_sub (ev2 (A - B ^ D) B (shear D q)) (ev2 A B q)
  have h2 := rk_ev2_shear_sub_le A B D (D - 1) q hq
  rw [rk_sub_comm] at h2
  have e : D - 1 + 1 = D := Nat.sub_add_cancel hD
  rw [e] at h2
  have h3 : D * (D * ((D - 1) * ((D - 1) * (D + 1) * ((D - 1) * (D + 1) + 1) ^ 4 *
      rk (comm A B)))) ≤ shearConst D * x := by
    have h4 : D * (D * ((D - 1) * ((D - 1) * (D + 1) * ((D - 1) * (D + 1) + 1) ^ 4 *
        rk (comm A B)))) ≤ D * (D * (D * (D * (D + 1) * (D * (D + 1) + 1) ^ 4 * x))) := by
      have : D - 1 ≤ D := Nat.sub_le D 1
      gcongr
    have e2 : shearConst D * x = D * (D * (D * (D * (D + 1) * (D * (D + 1) + 1) ^ 4 * x))) := by
      unfold shearConst
      ring
    omega
  omega

theorem torsion_approx (A B : Module.End k V) (D m₂ : ℕ) (hD : 1 ≤ D) (hm₂ : 1 ≤ m₂)
    (q : k[X][X]) (hq0 : q ≠ 0) (hq : BoxLE (D - 1) q) (α β : Prop) (x₀ : ℕ) (hx₀ : 1 ≤ x₀)
    (hρ : rk (comm A B) ≤ x₀) (hrq : rk (ev2 A B q) ≤ x₀)
    (hkA : α → finrank k (LinearMap.ker A) ≤ x₀) (hkB : β → finrank k (LinearMap.ker B) ≤ x₀) :
    ApproxR α β A B (finrank k V / D +
      (torsionConst D m₂ * x₀ + kernelTotalConst D * (finrank k V / m₂) : ℕ)) := by
  classical
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  by_cases hconst : ∃ c : k, q = C (C c)
  · obtain ⟨c, rfl⟩ := hconst
    have hc : c ≠ 0 := by
      rintro rfl
      exact hq0 (by simp)
    have hdim := (finrank_le_rk_ev2_const A B hc).trans hrq
    refine (approxR_one A B).mono ?_
    have h0 : (0 : ℝ) ≤ finrank k V / D := by positivity
    have h1 : finrank k V ≤ torsionConst D m₂ * x₀ + kernelTotalConst D * (finrank k V / m₂) := by
      have : x₀ ≤ torsionConst D m₂ * x₀ :=
        Nat.le_mul_of_pos_left _ (one_le_torsionConst D m₂)
      omega
    have h2 : (finrank k V : ℝ) ≤
        (torsionConst D m₂ * x₀ + kernelTotalConst D * (finrank k V / m₂) : ℕ) := by
      exact_mod_cast h1
    linarith
  push Not at hconst
  obtain ⟨c, hc0, hPm, hdeg1, hdegle, hcoef⟩ :=
    shear_lead D (D - 1) (by omega) q hq hq0 hconst
  have hrP : rk (ev2 (A - B ^ D) B (C (C c) * shear D q)) ≤ (1 + shearConst D) * x₀ := by
    have h := rk_shear_monic_le A B D hD q hq c x₀ hρ
    have e : (1 + shearConst D) * x₀ = x₀ + shearConst D * x₀ := by ring
    omega
  have hPdeg : (C (C c) * shear D q).natDegree = (shear D q).natDegree :=
    natDegree_C_mul (Polynomial.C_ne_zero.2 hc0)
  have hPcoef : ∀ b, ((C (C c) * shear D q).coeff b).natDegree ≤ D - 1 := fun b => by
    rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans (hcoef b)
  set P := C (C c) * shear D q with hPdef
  have hdiv : ∀ u, u ∣ P → BoxLE (2 * D ^ 2) u := fun u hu => by
    refine (boxLE_of_dvd hPm hPcoef hu).mono ?_
    rw [hPdeg]
    have h1 : (shear D q).natDegree ≤ D * (D - 1) + (D - 1) := hdegle
    have e2 : D * (D - 1) + D = D * D := by
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    have h4 : D ≤ D * D := Nat.le_mul_self D
    have e : 2 * D ^ 2 = D * D + D * D := by ring
    omega
  have hPbox : BoxLE (2 * D ^ 2) P := hdiv P dvd_rfl
  have hρT : rk (comm (A - B ^ D) B) ≤ x₀ := by rw [comm_shear]; exact hρ
  obtain ⟨l, hlG, hlen, hgreedy⟩ := exists_greedy
    (fun h : k[X] => h ≠ 0 ∧ h.natDegree ≤ curveDegree D)
    (fun h => finrank k (LinearMap.ker (aeval (A - B ^ D) h))) (finrank k V)
    (finrank k V / m₂) (fun _ => Submodule.finrank_le _)
  set g := l.prod with hgdef
  have hg0 : g ≠ 0 := list_prod_ne_zero l fun h hh => (hlG h hh).1
  have hlenlt : l.length < m₂ := by
    have h1 := Nat.div_add_mod (finrank k V) m₂
    have h2 := Nat.mod_lt (finrank k V) (by omega : 0 < m₂)
    have h3 : l.length * (finrank k V / m₂ + 1) < m₂ * (finrank k V / m₂ + 1) := by
      have : m₂ * (finrank k V / m₂ + 1) = m₂ * (finrank k V / m₂) + m₂ := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hgdeg : g.natDegree ≤ torsionDegree D m₂ := by
    refine (natDegree_list_prod_le' l fun h hh => (hlG h hh).2).trans ?_
    unfold torsionDegree
    exact Nat.mul_le_mul_right _ hlenlt.le
  obtain ⟨j, hj1, hj2, C₂, hdisj, hC₂, hdimC₂, hkerdisj, hdefV, hdefY⟩ :=
    dyadic_split (aeval (A - B ^ D) g) m₂ hm₂
  set Y := LinearMap.ker (aeval (A - B ^ D) g ^ j) with hYdef
  set V' := fittingCompl (aeval (A - B ^ D) g) j with hV'def
  set s := finrank k V / m₂ with hsdef
  set G := torsionGrowth D m₂ with hGdef
  have hC₂s : finrank k C₂ ≤ s := by
    rw [hsdef, Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact hdimC₂
  have hcommT : rk (comm (aeval (A - B ^ D) g) (A - B ^ D)) = 0 := by
    rw [comm_aeval_self, rk_zero]
  have hcommB : j * rk (comm (aeval (A - B ^ D) g) B) ≤ G * x₀ := by
    have h1 := rk_comm_aeval_le (F := A - B ^ D) (G := B) g
      (Nat.lt_succ_of_le hgdeg)
    have h2 : j ≤ 2 ^ m₂ := hj2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    calc j * rk (comm (aeval (A - B ^ D) g) B) ≤
        2 ^ m₂ * ((torsionDegree D m₂ + 1) * ((torsionDegree D m₂ + 1) * x₀)) := by
          refine Nat.mul_le_mul h2 (h1.trans ?_)
          gcongr
      _ = G * x₀ := by rw [hGdef]; unfold torsionGrowth; ring
  have hdTY : defect (A - B ^ D) Y = 0 := by
    have := hdefY (A - B ^ D)
    rw [hcommT, mul_zero] at this
    omega
  have hdBY : defect B Y ≤ G * x₀ := (hdefY B).trans hcommB
  have hdAY : defect A Y ≤ D * G * x₀ := by
    have h := defect_shear_add_le A B D Y
    have h2 : D * defect B Y ≤ D * (G * x₀) := Nat.mul_le_mul_left _ hdBY
    have e : D * G * x₀ = D * (G * x₀) := by ring
    omega
  have hdTV : defect (A - B ^ D) V' ≤ s := by
    have := hdefV (A - B ^ D)
    rw [hcommT, mul_zero] at this
    omega
  have hdBV : defect B V' ≤ G * x₀ + s := by
    have := hdefV B
    omega
  have hdAV : defect A V' ≤ s + D * (G * x₀ + s) := by
    have h := defect_shear_add_le A B D V'
    have h2 : D * defect B V' ≤ D * (G * x₀ + s) := Nat.mul_le_mul_left _ hdBV
    omega
  have h12 : Disjoint Y V' := hdisj.symm
  have hC : IsCompl (Y ⊔ V') C₂ := by rw [sup_comm]; exact hC₂
  obtain ⟨g₁, g₂, -⟩ := isCompl_three h12 hC
  have hgm : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg0
  have hgd : (g * C g.leadingCoeff⁻¹).natDegree = g.natDegree :=
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))
  have hTY : aeval (compress g₁ (A - B ^ D)) ((g * C g.leadingCoeff⁻¹) ^ j) = 0 := by
    rw [← compress_aeval_of_defect_eq_zero g₁ _ hdTY]
    refine compress_eq_zero_of_le g₁ _ fun y hy => ?_
    have e : (g * C g.leadingCoeff⁻¹) ^ j = C (g.leadingCoeff⁻¹ ^ j) * g ^ j := by
      rw [mul_pow, ← C_pow, mul_comm]
    rw [LinearMap.mem_ker, e, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hYdef, LinearMap.mem_ker, ← map_pow] at hy
    rw [hy, map_zero]
  have HY := finite_approx (compress g₁ A) (compress g₁ B) (compress g₁ (A - B ^ D)) D
    (g * C g.leadingCoeff⁻¹) hgm j hj1 P hPm (by rw [hPdeg]; exact hdeg1) (2 * D ^ 2) hPbox hTY α β
    (D * G * x₀) ((1 + G + D * G) * x₀)
    ((1 + shearConst D + 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (G + D * G)) * x₀)
    ((1 + D * G) * x₀) ((1 + G) * x₀)
    (by
      have h := rk_shear_compress_le g₁ A B D
      have h2 : D * defect B Y ≤ D * (G * x₀) := Nat.mul_le_mul_left _ hdBY
      have e : D * G * x₀ = D * (G * x₀) := by ring
      omega)
    (by
      have h := rk_comm_compress_le g₁ A B
      have e : (1 + G + D * G) * x₀ = x₀ + G * x₀ + D * G * x₀ := by ring
      omega)
    (by
      have h := rk_ev2_compress_le g₁ A B D (2 * D ^ 2) hPbox
      have h2 := rk_compress_le g₁ (ev2 (A - B ^ D) B P)
      have h3 : 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (defect A Y + defect B Y) ≤
          4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (D * G * x₀ + G * x₀) :=
        Nat.mul_le_mul_left _ (by omega)
      have e : (1 + shearConst D + 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (G + D * G)) * x₀ =
          (1 + shearConst D) * x₀ +
            4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (D * G * x₀ + G * x₀) := by
        ring
      omega)
    (fun ha => by
      have h := finrank_ker_compress_le g₁ A
      have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker A ⊓ Y ≤ _)
      have h3 := hkA ha
      have e : (1 + D * G) * x₀ = x₀ + D * G * x₀ := by ring
      omega)
    (fun hb => by
      have h := finrank_ker_compress_le g₁ B
      have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker B ⊓ Y ≤ _)
      have h3 := hkB hb
      have e : (1 + G) * x₀ = x₀ + G * x₀ := by ring
      omega)
  have hfin : (g * C g.leadingCoeff⁻¹).natDegree * j * (P.natDegree * 2) ≤ finiteRank D m₂ := by
    rw [hgd]
    unfold finiteRank
    have h2 : j ≤ 2 ^ m₂ := hj2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    gcongr
    exact hPbox.1
  have hfinA : finAlgBound ((g * C g.leadingCoeff⁻¹).natDegree * j) (P.natDegree * 2) 2 ≤
      finiteAlg D m₂ := by
    unfold finiteAlg
    have h2 : j ≤ 2 ^ m₂ := hj2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    refine finAlgBound_mono ?_ ?_
    · rw [hgd]
      gcongr
    · exact Nat.mul_le_mul_right _ hPbox.1
  have HY' : ApproxR α β (compress g₁ A) (compress g₁ B) (finiteCoef D m₂ * x₀ : ℕ) := by
    refine HY.mono ?_
    rw [← Nat.cast_add]
    apply Nat.cast_le.2
    calc _ ≤ D * G * x₀ + (finiteRank D m₂ ^ 2 * (finiteAlg D m₂ *
          ((1 + G + D * G) * x₀ + 2 * (D * G * x₀)) +
          ((1 + shearConst D + 4 * (2 * D ^ 2 + 1) ^ 3 * (D + 1) * (G + D * G)) * x₀ +
            (2 * D ^ 2 + 1) ^ 3 * (D * G * x₀))) +
          finiteRank D m₂ * ((1 + D * G) * x₀ + D * G * x₀ + (1 + G) * x₀)) := by
          gcongr
      _ = finiteCoef D m₂ * x₀ := by
          rw [hGdef]
          unfold finiteCoef
          ring
  set xV := torsionInput D m₂ * x₀ + kernelInput D * s with hxVdef
  set K := kernelConst D with hKdef
  have hK : K = 8 * (curveDegree D + 1) ^ 3 * (D + 1) + 4 * (2 * D ^ 2 + 1) ^ 3 * (D + 1) + 1 :=
    rfl
  set w := (D + 1) * G * x₀ + (D + 2) * s with hwdef
  have hu : defect A V' + defect B V' ≤ w := by
    have e : (D + 1) * G * x₀ + (D + 2) * s = s + D * (G * x₀ + s) + (G * x₀ + s) := by ring
    omega
  have hxV : xV = (2 + shearConst D) * x₀ + s + K * w := by
    rw [hxVdef, hwdef, hKdef]
    unfold torsionInput kernelInput
    ring
  have hKw : K * w = 8 * (curveDegree D + 1) ^ 3 * (D + 1) * w +
      4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * w + w := by
    rw [hK]
    ring
  have hxV1 : 1 ≤ xV := by
    have : (2 + shearConst D) * x₀ ≥ x₀ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have k8 : 8 * (curveDegree D + 1) ^ 3 * (D + 1) * (defect A V' + defect B V') ≤
      8 * (curveDegree D + 1) ^ 3 * (D + 1) * w := Nat.mul_le_mul_left _ hu
  have k4 : 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (defect A V' + defect B V') ≤
      4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * w := Nat.mul_le_mul_left _ hu
  have hsx : (2 + shearConst D) * x₀ = 2 * x₀ + shearConst D * x₀ := by ring
  have hshx : (1 + shearConst D) * x₀ = x₀ + shearConst D * x₀ := by ring
  have HV := curves_approx (compress g₂ A) (compress g₂ B) D hD P hPm hdiv α β xV hxV1
    (by
      have h := rk_comm_compress_le g₂ A B
      omega)
    (by
      have h := rk_ev2_compress_le g₂ A B D (2 * D ^ 2) hPbox
      have h2 := rk_compress_le g₂ (ev2 (A - B ^ D) B P)
      omega)
    (fun h hh0 hhd => by
      have e := finrank_ker_aeval_compress_le' g₂ A B D (curveDegree D) hhd
      have hUL := finrank_ker_add_inf_le (aeval (A - B ^ D) g) (aeval (A - B ^ D) h)
        (aeval (A - B ^ D) (g * h)) V' hkerdisj
      have z1 : aeval (A - B ^ D) h * aeval (A - B ^ D) g - aeval (A - B ^ D) (g * h) = 0 := by
        rw [← map_mul, mul_comm h g, sub_self]
      have z2 : aeval (A - B ^ D) g * aeval (A - B ^ D) h - aeval (A - B ^ D) (g * h) = 0 := by
        rw [map_mul, sub_self]
      rw [z1, z2, rk_zero, add_zero, add_zero] at hUL
      have hgr := hgreedy h ⟨hh0, hhd⟩
      beta_reduce at hgr
      omega)
    (fun ha => by
      have h := finrank_ker_compress_le g₂ A
      have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker A ⊓ V' ≤ _)
      have h3 := hkA ha
      omega)
    (fun hb => by
      have h := finrank_ker_compress_le g₂ B
      have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker B ⊓ V' ≤ _)
      have h3 := hkB hb
      omega)
  have T2 := approxR_two h12 hC g₁ g₂ (A := A) (B := B)
    (δ₁ := ((D + 1) * G * x₀ : ℕ)) (δ₂ := (w : ℕ))
    (by
      have : D * G * x₀ ≤ (D + 1) * G * x₀ := by gcongr; omega
      exact_mod_cast hdAY.trans this)
    (by
      have : G * x₀ ≤ (D + 1) * G * x₀ := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast hdBY.trans this)
    (by exact_mod_cast (show defect A V' ≤ w by omega))
    (by exact_mod_cast (show defect B V' ≤ w by omega)) HY' HV
  refine T2.mono ?_
  have hV' : (finrank k V' : ℝ) / D ≤ finrank k V / D := by
    gcongr
    exact_mod_cast Submodule.finrank_le V'
  have htot : (D + 1) * G * x₀ + finiteCoef D m₂ * x₀ + (w + familyConst D * xV) +
      finrank k C₂ ≤ torsionConst D m₂ * x₀ + kernelTotalConst D * s := by
    have e1 : torsionConst D m₂ * x₀ + kernelTotalConst D * s = (D + 1) * G * x₀ +
        finiteCoef D m₂ * x₀ + ((D + 1) * G * x₀ + (D + 2) * s + familyConst D * xV) + s := by
      rw [hxVdef, hGdef]
      unfold torsionConst kernelTotalConst
      ring
    omega
  have htotR : (((D + 1) * G * x₀ : ℕ) : ℝ) + (finiteCoef D m₂ * x₀ : ℕ) +
      ((w : ℕ) + (familyConst D * xV : ℕ)) + (finrank k C₂ : ℝ) ≤
      (torsionConst D m₂ * x₀ + kernelTotalConst D * s : ℕ) := by
    exact_mod_cast htot
  linarith

end

end B0145.Modulus
