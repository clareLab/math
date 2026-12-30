module

public import B0192.Hughes.RankTwist
public import B0192.Hughes.Expansion

public section

namespace B0192

open SkewLaurentSeries

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {H : Subgroup G} {α : H →* Multiplicative ℤ}

theorem IsPowerIndependent.exists_central_twist (hi : IsPowerIndependent deg φ α)
    (hd : Function.Surjective deg) (ha : Function.Surjective α) :
    ∃ j : unitClosure deg φ H →+* CentralLaurentSeries D,
      ∀ u (hu : deg u ∈ H), j ⟨φ u, unit_mem_unitClosure deg φ hu⟩ =
        single (φ u : D) (characterExponent α (deg u)) := by
  obtain ⟨⟨x, hx⟩, hb⟩ := ha (Multiplicative.ofAdd 1)
  obtain ⟨t, rfl⟩ := hd x
  let hs := mem_kernelSubgroup_iff_conj α hx
  let E := unitClosure deg φ (kernelSubgroup α)
  let σ := conjugationAut deg φ hs
  obtain ⟨j, hj, hjt⟩ := exists_laurentExpansion deg φ hs (kernelSubgroup_le α) hx
    (exists_mul_zpow_mem_kernelSubgroup α hx hb) (hi t hx hb)
  let c (n : ℤ) := (φ (t ^ n) : D)
  have hc : c 0 = 1 := by simp [c]
  have ht (a b : ℤ) (e : E) :
      E.subtype ((σ ^ a) e) * c (a + b) =
        c a * ((1 : RingAut D) ^ ((1 : ℕ) * a)) (E.subtype e * c b) := by
    have h := conjugationAut_commute deg φ hs e a
    rw [zpowOfHom_apply] at h
    have he : c (a + b) = c a * c b := by
      unfold c
      rw [zpow_add, map_mul, Units.val_mul]
    rw [he, ← mul_assoc, one_zpow]
    change E.subtype ((σ ^ a) e) * (φ (t ^ a) : D) * c b = c a * (E.subtype e * c b)
    rw [h, mul_assoc]
  let k := transportHom (τ := 1) E.subtype c (m := 1) one_pos hc ht
  refine ⟨k.comp j, fun u hu => ?_⟩
  let n := characterExponent α (deg u)
  have hn : deg (u * t ^ (-n)) ∈ kernelSubgroup α := by
    rw [map_mul, map_zpow]
    refine mem_kernelSubgroup.mpr ⟨H.mul_mem hu (H.zpow_mem hx _), ?_⟩
    change α ((⟨deg u, hu⟩ : H) * (⟨deg t, hx⟩ : H) ^ (-n)) = 1
    rw [map_mul, map_zpow, hb, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg]
    unfold n
    rw [characterExponent_eq _ hu, ofAdd_toAdd, mul_inv_cancel]
  rw [RingHom.comp_apply, laurentExpansion_unit deg φ hs (kernelSubgroup_le α) hx j hj hjt n hn]
  change transport (τ := 1) E.subtype c (m := 1) one_pos
    (single ⟨_, unit_mem_unitClosure deg φ hn⟩ n : SkewLaurentSeries E σ) = _
  rw [transport_single, Nat.cast_one, one_mul]
  have h : (φ (u * t ^ (-n)) : D) * c n = (φ u : D) := by
    unfold c
    rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right]
  exact congrArg (fun d : D => (single d n : CentralLaurentSeries D)) h

end B0192
