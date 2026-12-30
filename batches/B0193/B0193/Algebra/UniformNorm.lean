module

public import B0193.Algebra.TruncatedNorm
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Ideal

public section

namespace B0193

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem power_le_multiples (p : ℕ) [Fact p.Prime] [IsNoetherianRing R]
    [Module.Finite R M] (t : R) (ht : t ∈ Ring.jacobson R) (d : ℕ)
    [Finite (M ⧸ multiples p R M)] (hd : quotientRank p (⊥ : Submodule R M) ≤ d) :
    Ideal.span {t ^ d} • (⊤ : Submodule R M) ≤ multiples p R M := by
  let J (i : ℕ) := Ideal.span {t ^ i} • (⊤ : Submodule R M)
  let Z := multiples p R M
  have hj (i : ℕ) : J (i + 1) = Ideal.span {t} • J i := by
    unfold J
    rw [← Submodule.mul_smul, Ideal.span_singleton_mul_span_singleton, pow_succ']
  have hi : Ideal.span {t} ≤ Ring.jacobson R := by rwa [Ideal.span_singleton_le_iff_mem]
  have : Finite (M ⧸ (J d ⊔ Z)) := finite_quotient_of_le le_sup_right
  let B : Submodule R M := ⊥
  have hB : Finite (M ⧸ (B ⊔ Z)) := finite_quotient_of_le le_sup_right
  have hle : B ⊔ Z ≤ J d ⊔ Z := sup_le_sup bot_le le_rfl
  have hr := rank_filtration p _ hi J hj (quotientRank p B) (Or.inr le_rfl) d
  rw [min_eq_right hd] at hr
  have he := le_antisymm (quotientRank_mono (U := B) (V := J d) p hle) hr
  have hc : Nat.card (M ⧸ (B ⊔ Z)) = Nat.card (M ⧸ (J d ⊔ Z)) := by
    unfold Z
    rw [card_reduction, card_reduction, he]
  have h := eq_of_index_eq hle hc
  change J d ≤ Z
  exact le_sup_left.trans (h.ge.trans (sup_le bot_le le_rfl))

theorem image_eq_of_sub_mem_square [IsNoetherianRing R] [Module.Finite R M]
    (x y : R) (L : Ideal R) (hy : y ∈ Ring.jacobson R)
    (hl : L • (⊤ : Submodule R M) = Ideal.span {y} • (⊤ : Submodule R M))
    (h : x - y ∈ L ^ 2) :
    Ideal.span {x} • (⊤ : Submodule R M) = Ideal.span {y} • (⊤ : Submodule R M) := by
  let A := (⊤ : Submodule R M)
  let I := Ideal.span {y}
  let J := Ideal.span {x}
  have he : L ^ 2 • A = I • I • A := by
    rw [sq, Submodule.mul_smul, hl, ← Submodule.mul_smul, mul_comm, Submodule.mul_smul, hl]
  have hu : J ≤ I ⊔ L ^ 2 := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨y, Ideal.mem_span_singleton_self _, x - y, h,
      add_sub_cancel _ _⟩
  have hv : I ≤ J ⊔ L ^ 2 := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨x, Ideal.mem_span_singleton_self _, y - x,
      by rw [← neg_sub]; exact (L ^ 2).neg_mem h, add_sub_cancel _ _⟩
  apply le_antisymm
  · have hm : J • A ≤ (I ⊔ L ^ 2) • A := Submodule.smul_mono hu le_rfl
    rw [Submodule.sup_smul, he] at hm
    exact hm.trans (sup_le le_rfl Submodule.smul_le_right)
  · apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      ((Ring.jacobson R).span_singleton_le_iff_mem.mpr hy)
    have hm : I • A ≤ (J ⊔ L ^ 2) • A := Submodule.smul_mono hv le_rfl
    rw [Submodule.sup_smul, he] at hm
    exact hm

open MvPowerSeries in
theorem generator_sub_power_mem (p n : ℕ) [Fact p.Prime] :
    ((1 : Series p 1) + X 0) ^ (p ^ n) - 1 - X 0 ^ (p ^ n) ∈
      Ideal.span {(p : Series p 1)} := by
  let S := MvPowerSeries (Fin 1) (ZMod p)
  have : CharP S p :=
    charP_of_injective_ringHom (f := (C : ZMod p →+* S)) C_injective p
  let f := (PadicInt.toZMod : PadicInt p →+* ZMod p)
  have hker : RingHom.ker (map (σ := Fin 1) f) = Ideal.span {(p : Series p 1)} := by
    rw [ker_map_of_fg f (IsNoetherian.noetherian _)]
    unfold f
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
      Set.image_singleton, map_natCast]
  rw [← hker, RingHom.mem_ker]
  simp only [map_sub, map_pow, map_add, map_one, map_X, add_pow_char_pow (1 : S) _ p n,
    one_pow, add_sub_cancel_left, sub_self]

theorem norm_congruent (p n : ℕ) [Fact p.Prime] (L : Ideal (Series p 1))
    (h : ((1 : Series p 1) + MvPowerSeries.X 0) ^ (p ^ n) - 1 ∈ L)
    (hn : normElement p n ∈ L) :
    normElement p (n + 1) - (p : Series p 1) ∈ L ^ 2 := by
  let c : Series p 1 := 1 + MvPowerSeries.X 0
  have he : normElement p n * (c ^ p ^ n - 1) = c ^ p ^ (n + 1) - 1 := by
    unfold normElement
    rw [pow_succ p, pow_mul c]
    simp only [pow_mul]
    exact geom_sum_mul _ _
  have hx : c ^ p ^ (n + 1) - 1 ∈ L ^ 2 := by
    rw [sq, ← he]
    exact Ideal.mul_mem_mul hn h
  have hs : (∑ j ∈ Finset.range p, ((c ^ p ^ (n + 1)) ^ j - 1)) ∈ L ^ 2 :=
    Ideal.sum_mem _ fun j _ =>
      Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ j) hx
  rw [Finset.sum_sub_distrib] at hs
  simpa only [normElement, pow_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, c] using hs

theorem uniform_norm : Statements.UniformNorm := by
  intro p hp Y _ _ _ n hfin hdim M
  let R := Series p 1
  let T : R := MvPowerSeries.X 0
  let I := Ideal.span {(p : R)}
  let J := Ideal.span {T ^ p ^ n}
  let L := J ⊔ I
  have ht : T ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (MvPowerSeries.X (0 : Fin 1) : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hle : J • M ≤ I • M := power_le_multiples p _ ht _ hdim
  have hl : L • M = I • M := by
    unfold L
    rw [Submodule.sup_smul, sup_eq_right.mpr hle]
  have hn : normElement p n ∈ L := by
    apply Submodule.mem_sup.mpr
    refine ⟨T ^ ((p - 1) * p ^ n), Ideal.mem_span_singleton.mpr ?_, _,
      norm_sub_power_mem p n, add_sub_cancel _ _⟩
    rw [mul_comm, pow_mul]
    exact dvd_pow_self _ (by have := hp.out.two_le; omega)
  have hc : (1 + T) ^ (p ^ n) - 1 ∈ L :=
    Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton_self _, _,
      generator_sub_power_mem p n, add_sub_cancel _ _⟩
  have hpj : (p : R) ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (p : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact PadicInt.p_nonunit
  exact ⟨(Submodule.smul_mono (L.span_singleton_le_iff_mem.mpr hn)
    (le_refl M)).trans hl.le, image_eq_of_sub_mem_square _ _ L hpj hl
      (norm_congruent p n L hc hn)⟩

end B0193
