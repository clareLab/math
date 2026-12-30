module

public import B0192.Hughes.Independence
public import B0192.SkewLaurent.Denominator

@[expose] public section

namespace B0192

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D] (deg : U →* G)
  (φ : U →* Dˣ)

def IsCosetIndependent (H M : Subgroup G) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (u : ι → U), (∀ i, deg (u i) ∈ H) →
    (∀ i ∈ s, ∀ j ∈ s, deg (u i * (u j)⁻¹) ∈ M → i = j) →
    ∀ c : ι → D, (∀ i, c i ∈ unitClosure deg φ M) →
      ∑ i ∈ s, c i * (φ (u i) : D) = 0 → ∀ i ∈ s, c i = 0

variable {deg φ} {H L : Subgroup G} {β : L →* Multiplicative ℤ} {t : U}

theorem IsCosetIndependent.powers (hi : IsCosetIndependent deg φ H (kernelSubgroup β))
    (hl : L ≤ H) : IsPowerIndependent deg φ β := by
  intro t ht hb s
  apply hi s (fun j => t ^ j) (fun j => by rw [map_zpow]; exact hl (L.zpow_mem ht j))
  intro a _ b _ hab
  rw [← zpow_sub, map_zpow] at hab
  exact sub_eq_zero.mp ((zpow_mem_kernelSubgroup_iff β ht hb _).mp hab)

open SkewLaurentPolynomial in
theorem IsPowerIndependent.exists_laurentPolynomial (hi : IsPowerIndependent deg φ β)
    (ht : deg t ∈ L) (hb : β ⟨deg t, ht⟩ = Multiplicative.ofAdd 1) :
    ∃ (σ : RingAut (unitClosure deg φ (kernelSubgroup β)))
      (f : SkewLaurentPolynomial _ σ →+* D), Function.Injective f ∧
      (∀ a j, f (single a j) = a.val * (φ (t ^ j) : D)) ∧
      unitClosure deg φ L ≤ Subfield.closure (Set.range f) := by
  let hs := mem_kernelSubgroup_iff_conj β ht
  let f := lift (unitClosure deg φ (kernelSubgroup β)).subtype (zpowOfHom φ t)
    (conjugationAut_commute deg φ hs)
  have he : ∀ a j, f (single a j) = a.val * (φ (t ^ j) : D) := by
    intro a j
    unfold f
    rw [lift_single, zpowOfHom_apply, Subfield.subtype_apply]
  refine ⟨_, f, (injective_iff_map_eq_zero f).mpr ?_, he, Subfield.closure_le.mpr ?_⟩
  · intro p hp
    obtain ⟨s, h⟩ := eq_sum_single p
    rw [h, map_sum] at hp
    simp only [he] at hp
    have hz := hi t ht hb s (fun j => (p.coeff j : D)) (fun j => (p.coeff j).2) hp
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hc : p.coeff j = 0 := Subtype.ext (hz j hj)
    rw [hc]
    exact SkewLaurentPolynomial.ext fun n => by rw [coeff_single, coeff_zero, ite_self]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ := exists_mul_zpow_mem_kernelSubgroup β ht hb _ hu
    have hx : deg (u * t ^ (-j)) ∈ kernelSubgroup β := by
      rw [map_mul, map_zpow]
      exact hj
    refine Subfield.subset_closure ⟨single ⟨_, unit_mem_unitClosure deg φ hx⟩ j, ?_⟩
    rw [he]
    change (φ (u * t ^ (-j)) : D) * (φ (t ^ j) : D) = (φ u : D)
    rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right]

theorem IsCosetIndependent.of_cyclic_quotient
    (hi : IsCosetIndependent deg φ H (kernelSubgroup β)) (hl : L ≤ H)
    (ht : deg t ∈ L) (hb : β ⟨deg t, ht⟩ = Multiplicative.ofAdd 1) :
    IsCosetIndependent deg φ H L := by
  classical
  obtain ⟨σ, f, hf, he, hc⟩ := (hi.powers hl).exists_laurentPolynomial ht hb
  intro ι s u hu hsep c hmem hzero
  obtain ⟨a, ha, h⟩ := SkewLaurentPolynomial.exists_common_left_denominator f hf s c
    (fun i => hc (hmem i))
  have hr (i : ι) : ∃ b, i ∈ s → f a * c i = f b := by
    by_cases h' : i ∈ s
    · obtain ⟨b, hb'⟩ := h i h'
      exact ⟨b, fun _ => hb'⟩
    exact ⟨0, fun h'' => (h' h'').elim⟩
  choose b hbc using hr
  choose S hS using fun i => SkewLaurentPolynomial.eq_sum_single (b i)
  let v (k : Σ _ : ι, ℤ) := t ^ k.2 * u k.1
  let d (k : Σ _ : ι, ℤ) := ((b k.1).coeff k.2 : D)
  have hv (k) : deg (v k) ∈ H := by
    unfold v
    rw [map_mul, map_zpow]
    exact H.mul_mem (hl (L.zpow_mem ht _)) (hu _)
  have hs : ∀ i ∈ s.sigma S, ∀ j ∈ s.sigma S,
      deg (v i * (v j)⁻¹) ∈ kernelSubgroup β → i = j := by
    rintro ⟨i, m⟩ hi' ⟨j, n⟩ hj' hij
    change deg (t ^ m * u i * (t ^ n * u j)⁻¹) ∈ kernelSubgroup β at hij
    have ht' (k : ℤ) : deg (t ^ k) ∈ L := by rw [map_zpow]; exact L.zpow_mem ht k
    have h' := L.mul_mem (L.mul_mem (L.inv_mem (ht' m)) (kernelSubgroup_le β hij)) (ht' n)
    rw [← map_inv, ← map_mul, ← map_mul,
      show (t ^ m)⁻¹ * (t ^ m * u i * (t ^ n * u j)⁻¹) * t ^ n = u i * (u j)⁻¹ by
        group] at h'
    have hij' := hsep i (Finset.mem_sigma.mp hi').1 j (Finset.mem_sigma.mp hj').1 h'
    subst j
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ← zpow_sub, map_zpow] at hij
    obtain rfl := sub_eq_zero.mp ((zpow_mem_kernelSubgroup_iff β ht hb _).mp hij)
    rfl
  have hex (i : ι) (hi' : i ∈ s) :
      f a * c i = ∑ n ∈ S i, d ⟨i, n⟩ * (φ (t ^ n) : D) := by
    rw [hbc i hi', hS i, map_sum]
    exact Finset.sum_congr rfl fun n _ => he _ _
  have hz : ∑ k ∈ s.sigma S, d k * (φ (v k) : D) = 0 := by
    rw [Finset.sum_sigma, ← mul_zero (f a), ← hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [← mul_assoc, hex i hi', Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [v, map_mul, Units.val_mul, mul_assoc]
  have hd := hi _ v hv hs d (fun k => ((b k.1).coeff k.2).2) hz
  intro i hi'
  apply (mul_eq_zero.mp (show f a * c i = 0 from ?_)).resolve_left ha
  rw [hex i hi']
  exact Finset.sum_eq_zero fun n hn => by
    rw [hd ⟨i, n⟩ (Finset.mem_sigma.mpr ⟨hi', hn⟩), zero_mul]

end B0192
