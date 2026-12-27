module

public import B0038.Blocks.Torsion
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

namespace B0145.Modulus

open Polynomial B0038

universe u

noncomputable section

variable {k : Type u} [Field k]

theorem exists_monic_factor {P q : k[X][X]} (hP : P.Monic) (hq : Irreducible q) (hqP : q ∣ P) :
    ∃ q' v : k[X][X], q'.Monic ∧ Irreducible q' ∧ v.Monic ∧ P = q' * v := by
  obtain ⟨v, rfl⟩ := hqP
  have hlc : q.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul]
    exact hP
  obtain ⟨w, hw⟩ : IsUnit q.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
  have h1 : C (↑w⁻¹ : k[X]) * C (↑w : k[X]) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
  have e : q * v = C (↑w⁻¹ : k[X]) * q * (C (↑w : k[X]) * v) := by
    calc q * v = (C (↑w⁻¹ : k[X]) * C (↑w : k[X])) * (q * v) := by rw [h1, one_mul]
      _ = _ := by ring
  have hm : (C (↑w⁻¹ : k[X]) * q).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hw, Units.inv_mul]
  refine ⟨C (↑w⁻¹ : k[X]) * q, C (↑w : k[X]) * v, hm,
    (irreducible_isUnit_mul (isUnit_C.2 (Units.isUnit _))).2 hq, ?_, e⟩
  rw [e] at hP
  exact hm.of_mul_monic_left hP

theorem one_le_natDegree_of_irreducible {p : k[X][X]} (hm : p.Monic) (hi : Irreducible p) :
    1 ≤ p.natDegree := by
  by_contra h0
  have h1 : p = 1 := hm.natDegree_eq_zero.1 (by omega)
  exact hi.not_isUnit (h1 ▸ isUnit_one)

theorem exists_irreducible_list (P : k[X][X]) (hP : P.Monic) :
    ∃ l : List k[X][X], (∀ p ∈ l, p.Monic ∧ Irreducible p) ∧ l.prod = P := by
  suffices h : ∀ d, ∀ P : k[X][X], P.Monic → P.natDegree ≤ d →
      ∃ l : List k[X][X], (∀ p ∈ l, p.Monic ∧ Irreducible p) ∧ l.prod = P from
    h _ P hP le_rfl
  intro d
  induction d with
  | zero =>
    intro P hP hd
    exact ⟨[], by simp, by rw [List.prod_nil, hP.natDegree_eq_zero.1 (by omega)]⟩
  | succ d ih =>
    intro P hP hd
    by_cases hu : IsUnit P
    · exact ⟨[], by simp, by rw [List.prod_nil, hP.isUnit_iff.1 hu]⟩
    · obtain ⟨q, hq, hqP⟩ := WfDvdMonoid.exists_irreducible_factor hu hP.ne_zero
      obtain ⟨q', v, hq'm, hq'i, hvm, rfl⟩ := exists_monic_factor hP hq hqP
      have h1 := one_le_natDegree_of_irreducible hq'm hq'i
      have hdeg : v.natDegree ≤ d := by
        rw [hq'm.natDegree_mul hvm] at hd
        omega
      obtain ⟨l, hl, hprod⟩ := ih v hvm hdeg
      refine ⟨q' :: l, fun p hp => ?_, by rw [List.prod_cons, hprod]⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hq'm, hq'i⟩
      · exact hl p hp

theorem exists_factorization (P : k[X][X]) (hP : P.Monic) :
    ∃ (s : ℕ) (p : Fin s → k[X][X]) (m : Fin s → ℕ), Function.Injective p ∧
      (∀ i, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ m i) ∧ P = ∏ i, p i ^ m i := by
  classical
  obtain ⟨l, hl, rfl⟩ := exists_irreducible_list P hP
  set F := l.toFinset
  set e := F.equivFin
  refine ⟨F.card, fun i => (e.symm i : k[X][X]), fun i => l.count (e.symm i : k[X][X]),
    fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_, ?_⟩
  · have hmem : (e.symm i : k[X][X]) ∈ l := List.mem_toFinset.1 (e.symm i).2
    exact ⟨(hl _ hmem).1, (hl _ hmem).2, List.count_pos_iff.2 hmem⟩
  · rw [Finset.prod_list_count, ← Finset.prod_coe_sort F (fun x => x ^ l.count x)]
    exact (Equiv.prod_comp e.symm (fun x : F => (x : k[X][X]) ^ l.count (x : k[X][X]))).symm

theorem natDegree_prod_pow {s : ℕ} (p : Fin s → k[X][X]) (m : Fin s → ℕ)
    (hp : ∀ i, (p i).Monic) : (∏ i, p i ^ m i).natDegree = ∑ i, m i * (p i).natDegree := by
  rw [natDegree_prod_of_monic _ _ fun i _ => (hp i).pow (m i)]
  exact Finset.sum_congr rfl fun i _ => (hp i).natDegree_pow (m i)

theorem boxLE_of_dvd {P u : k[X][X]} (hP : P.Monic) {H : ℕ}
    (hH : ∀ b, (P.coeff b).natDegree ≤ H) (hu : u ∣ P) : BoxLE (P.natDegree + H) u := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hs0 : Bivariate.swap P ≠ 0 := by simpa using hP0
  have h1 : u.natDegree ≤ P.natDegree := natDegree_le_of_dvd hu hP0
  have h2 : (Bivariate.swap u).natDegree ≤ H :=
    (natDegree_le_of_dvd (_root_.map_dvd (Bivariate.swap (R := k)) hu) hs0).trans
      (natDegree_swap_le hH)
  exact ⟨by omega, fun b => (natDegree_coeff_le_swap u b).trans (by omega)⟩

theorem resultant_pow_ne_zero (P F : k[X][X]) (hP : P.Monic) (hirr : Irreducible P)
    (hF : ¬ P ∣ F) (m : ℕ) : (P ^ m).resultant F ≠ 0 := by
  classical
  set K := FractionRing k[X]
  set φ := algebraMap k[X] K
  have hφ : Function.Injective φ := IsFractionRing.injective k[X] K
  have hirrK : Irreducible (P.map φ) :=
    (hP.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hirr
  have hndvd : ¬ P.map φ ∣ F.map φ := by
    intro h
    apply hF
    rw [← modByMonic_eq_zero_iff_dvd hP]
    have h1 : (F %ₘ P).map φ = 0 := by
      rw [map_modByMonic φ hP]
      exact (modByMonic_eq_zero_iff_dvd (hP.map φ)).2 h
    exact (Polynomial.map_eq_zero_iff hφ).1 h1
  have hcop : IsCoprime ((P ^ m).map φ) (F.map φ) := by
    rw [Polynomial.map_pow]
    exact ((hirrK.coprime_iff_not_dvd).2 hndvd).pow_left
  have hres : resultant ((P ^ m).map φ) (F.map φ) ≠ 0 := by
    intro h0
    rw [resultant_eq_zero_iff] at h0
    exact h0.2 hcop
  intro h0
  apply hres
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map, h0,
    map_zero]

theorem not_dvd_of_monic_irreducible {p q : k[X][X]} (hp : p.Monic) (hq : q.Monic)
    (hqi : Irreducible q) (hpi : Irreducible p) (hne : p ≠ q) : ¬ p ∣ q := fun h =>
  hne (eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi h))

theorem not_dvd_prod_erase {s : ℕ} (p : Fin s → k[X][X]) (m : Fin s → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Monic ∧ Irreducible (p i)) (l : Fin s) :
    ¬ p l ∣ ∏ i ∈ Finset.univ.erase l, p i ^ m i := by
  intro h
  have hpr : Prime (p l) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (hp l).2
  obtain ⟨i, hi, hdvd⟩ := (hpr.dvd_finsetProd_iff _).1 h
  have h2 := hpr.dvd_of_dvd_pow hdvd
  have hne : p l ≠ p i := fun e => (Finset.mem_erase.1 hi).1 (hinj e).symm
  exact not_dvd_of_monic_irreducible (hp l).1 (hp i).1 (hp i).2 (hp l).2 hne h2

theorem shearX_eq (D : ℕ) : (C X + X ^ D : k[X][X]) = shear D (C X) := (shear_CX D).symm

theorem irreducible_shearX (D : ℕ) : Irreducible (C X + X ^ D : k[X][X]) := by
  rw [shearX_eq]
  exact irreducible_shear D irreducible_CX

end

end B0145.Modulus
