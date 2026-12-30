module

public import B0192.Hughes.CentralTwist
public import B0192.Hughes.Uniqueness

public section

namespace B0192

open SkewLaurentSeries

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {H : Subgroup G} {α β : H →* Multiplicative ℤ}

theorem exists_twist_coefficient {t : U} (ht : deg t ∈ H)
    (hb : β ⟨deg t, ht⟩ = Multiplicative.ofAdd 1) {m : ℕ} (hm : 0 < m)
    (he : ∀ x : H, (α x).toAdd = m * (β x).toAdd)
    (j : unitClosure deg φ H →+* SkewLaurentSeries (unitClosure deg φ (kernelSubgroup β))
      (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β ht)))
    (hj : ∀ e : unitClosure deg φ (kernelSubgroup β),
      j ⟨e, unitClosure_mono deg φ (kernelSubgroup_le β) e.2⟩ = C _ e)
    (hjt : j ⟨φ t, unit_mem_unitClosure deg φ ht⟩ = single 1 1)
    (k : unitClosure deg φ H →+* CentralLaurentSeries D)
    (hk : ∀ u (hu : deg u ∈ H), k ⟨φ u, unit_mem_unitClosure deg φ hu⟩ =
      single (φ u : D) (characterExponent α (deg u)))
    (x : unitClosure deg φ H) {d : ℤ} (hx : k x = single x.val d) (hn : x ≠ 0) :
    ∃ n : ℤ, (j x).coeff n ≠ 0 ∧ x.val = ((j x).coeff n : D) * (φ (t ^ n) : D) := by
  let hs := mem_kernelSubgroup_iff_conj β ht
  let E := unitClosure deg φ (kernelSubgroup β)
  let σ := conjugationAut deg φ hs
  let c (n : ℤ) := (φ (t ^ n) : D)
  have hc : c 0 = 1 := by simp [c]
  have hc' (a b : ℤ) (e : E) :
      E.subtype ((σ ^ a) e) * c (a + b) =
        c a * ((1 : RingAut D) ^ ((m : ℤ) * a)) (E.subtype e * c b) := by
    have h := conjugationAut_commute deg φ hs e a
    rw [zpowOfHom_apply] at h
    have hmul : c (a + b) = c a * c b := by
      unfold c
      rw [zpow_add, map_mul, Units.val_mul]
    rw [hmul, ← mul_assoc, one_zpow]
    change E.subtype ((σ ^ a) e) * (φ (t ^ a) : D) * c b = c a * (E.subtype e * c b)
    rw [h, mul_assoc]
  let q := transportHom (τ := 1) E.subtype c hm hc hc'
  have hunit (u : U) (hu : deg u ∈ H) :
      q (j ⟨φ u, unit_mem_unitClosure deg φ hu⟩) =
        k ⟨φ u, unit_mem_unitClosure deg φ hu⟩ := by
    let n := (β ⟨deg u, hu⟩).toAdd
    have hmem : deg (u * t ^ (-n)) ∈ kernelSubgroup β := by
      rw [map_mul, map_zpow]
      refine mem_kernelSubgroup.mpr ⟨H.mul_mem hu (H.zpow_mem ht _), ?_⟩
      change β ((⟨deg u, hu⟩ : H) * (⟨deg t, ht⟩ : H) ^ (-n)) = 1
      rw [map_mul, map_zpow, hb, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg]
      unfold n
      rw [ofAdd_toAdd, mul_inv_cancel]
    rw [hk u hu, characterExponent_eq _ hu, he,
      laurentExpansion_unit deg φ hs (kernelSubgroup_le β) ht j hj hjt n hmem]
    change transport (τ := 1) E.subtype c hm
      (single ⟨_, unit_mem_unitClosure deg φ hmem⟩ n : SkewLaurentSeries E σ) = _
    rw [transport_single]
    have h : (φ (u * t ^ (-n)) : D) * c n = (φ u : D) := by
      unfold c
      rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right]
    exact congrArg (fun a : D => (single a (m * n) : CentralLaurentSeries D)) h
  have hall (z : D) (hz : z ∈ unitClosure deg φ H) : q (j ⟨z, hz⟩) = k ⟨z, hz⟩ := by
    induction hz using Subfield.closure_induction with
    | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact hunit u hu
    | one => exact (map_one (q.comp j)).trans (map_one k).symm
    | add a b ha hb' ia ib =>
      change q (j (⟨a, ha⟩ + ⟨b, hb'⟩)) = k (⟨a, ha⟩ + ⟨b, hb'⟩)
      rw [map_add, map_add, ia, ib, map_add]
    | mul a b ha hb' ia ib =>
      change q (j (⟨a, ha⟩ * ⟨b, hb'⟩)) = k (⟨a, ha⟩ * ⟨b, hb'⟩)
      rw [map_mul, map_mul, ia, ib, map_mul]
    | neg a ha ia =>
      change q (j (-⟨a, ha⟩)) = k (-⟨a, ha⟩)
      rw [map_neg, map_neg, ia, map_neg]
    | inv a ha ia =>
      change q (j (⟨a, ha⟩⁻¹)) = k (⟨a, ha⟩⁻¹)
      rw [map_inv₀, map_inv₀, ia, map_inv₀]
  obtain ⟨n, hn', -⟩ := exists_order ((map_ne_zero_iff j j.injective).mpr hn)
  have heq : transport (τ := 1) E.subtype c hm (j x) = single x.val d :=
    (hall x.val x.2).trans hx
  have hcoeff := congrArg (fun p : CentralLaurentSeries D => p.coeff (m * n)) heq
  change (transport (τ := 1) E.subtype c hm (j x)).coeff (m * n) =
    (single x.val d : CentralLaurentSeries D).coeff (m * n) at hcoeff
  rw [coeff_transport, transportCoeff_mul_left _ _ hm, coeff_single] at hcoeff
  have hne : E.subtype ((j x).coeff n) * c n ≠ 0 :=
    mul_ne_zero (fun h => hn' (Subtype.ext h)) (Units.ne_zero _)
  split at hcoeff
  · exact ⟨n, hn', hcoeff.symm⟩
  · exact (hne hcoeff).elim

end B0192
