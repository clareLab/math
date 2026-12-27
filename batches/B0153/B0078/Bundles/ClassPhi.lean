module

public import B0078.Bundles.Reconstruct
public import B0078.Bundles.DetClass

@[expose] public section

open Module Function
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod DetClass

variable {U V W : KMod}

lemma exists_mem_Paff_neg (D : Divisor) : ∃ a : R, a ≠ 0 ∧ algebraMap R K a ∈ Paff (-D) := by
  classical
  let S : Finset (HeightOneSpectrum R) := D.some.support
  let J : Ideal R := ∏ v ∈ S, v.asIdeal ^ (D (some v)).toNat
  have hJ : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  refine ⟨a, ha0, fun q hq => ?_⟩
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hq
  rw [Finsupp.neg_apply]
  by_cases hw : w ∈ S
  · have hmem : a ∈ w.asIdeal ^ (D (some w)).toNat :=
      (Ideal.prod_le_inf.trans (Finset.inf_le hw)) haJ
    have hv := (w.intValuation_le_pow_iff_mem a _).mpr hmem
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K), ← val_some] at hv
    refine hv.trans (WithZero.exp_le_exp.mpr ?_)
    have := Int.self_le_toNat (D (some w))
    omega
  · have hD : D (some w) = 0 := by
      simpa [S, Finsupp.mem_support_iff, Finsupp.some_apply] using hw
    rw [hD, neg_zero, WithZero.exp_zero]
    exact val_some_algebraMap_le_one w a

lemma mem_range_of_mem_Paff_zero {f : K} (hf : f ∈ Paff 0) : ∃ r : R, algebraMap R K r = f :=
  mem_range_of_val_le_one fun v => by simpa using hf (some v) (Option.some_ne_none v)

lemma algebraMap_mem_Paff_zero (r : R) : algebraMap R K r ∈ Paff 0 := fun q hq => by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.mp hq
  simpa using val_some_algebraMap_le_one v r

def PR (V : KMod) : Submodule R (ΩV V) where
  carrier := PV V
  add_mem' := (PV V).add_mem
  zero_mem' := (PV V).zero_mem
  smul_mem' r ω h := by
    refine ⟨fun v => ?_, fun w => ?_⟩
    · change r • ω.1.1 v ∈ Paff 0
      rw [Algebra.smul_def]
      simpa using mul_mem_LS (algebraMap_mem_Paff_zero r) (h.1 v)
    · change r • ω.1.2 w ∈ Paff 0
      rw [Algebra.smul_def]
      simpa using mul_mem_LS (algebraMap_mem_Paff_zero r) (h.2 w)

lemma mem_PR {ω : ΩV V} : ω ∈ PR V ↔ ω ∈ PV V := Iff.rfl

theorem isLat_PR (V : KMod) : IsLat (Module.finBasis K (ΩV V)) (PR V) := by
  obtain ⟨D, hS⟩ := exists_bounds V
  obtain ⟨a, ha0, ha⟩ := exists_mem_Paff_neg D
  refine ⟨⟨a, ha0, fun p hp i => ?_⟩, ⟨a, ha0, fun i => ?_⟩⟩
  · have h1 := hS.upP p hp i
    rw [Basis.equivFun_apply] at h1
    have h2 := mul_mem_LS ha h1
    rw [neg_add_cancel] at h2
    exact mem_range_of_mem_Paff_zero h2
  · apply hS.lowP
    intro j
    rw [Basis.equivFun_apply, map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [Finsupp.single_eq_same, mul_one]; exact ha
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]; exact Submodule.zero_mem _

def cΦ (V : KMod) : ClassGroup R := clsOf (Module.finBasis K (ΩV V)) (PR V) (isLat_PR V)

theorem _root_.B0078.KMod.SES.cΦ_mul (s : SES U V W) (hs : s.Compatible) :
    cΦ V = cΦ W * cΦ U :=
  clsOf_ses (ΩMap s.p) (ΩMap s.i) (ΩMap_injective s.p s.surj₀ s.surj₁) hs.surj (ΩMap_exact s)
    (P₁ := PR W) (P₂ := PR V) (P₃ := PR U)
    (fun x => by
      rw [mem_PR, mem_PR, ← comap_PV s]
      rfl)
    (fun y => by
      rw [mem_PR, ← hs.mapP]
      rfl)
    _ _ _ (isLat_PR W) (isLat_PR V) (isLat_PR U)

theorem cΦ_sum (V W : KMod) : cΦ (sum V W) = cΦ W * cΦ V :=
  (sumSES V W).cΦ_mul (sumSES_compatible V W)

theorem cΦ_congr (e : Iso V W) : cΦ V = cΦ W := by
  have hP : ∀ x, x ∈ PR W ↔ ΩIso e x ∈ PR V := by
    intro x
    rw [mem_PR, mem_PR]
    constructor
    · intro hx; exact ΩMap_PV e.toMor hx
    · intro hx
      have := ΩMap_PV e.symm.toMor hx
      rwa [show ΩMap e.symm.toMor (ΩIso e x) = x from (ΩIso e).symm_apply_apply x] at this
  have h1 := clsOf_map (Module.finBasis K (ΩV W)) (ΩIso e) hP (isLat_PR W)
  let σ : Fin (finrank K (ΩV W)) ≃ Fin (finrank K (ΩV V)) := finCongr (finrank_ΩV_congr e).symm
  have h2 := clsOf_reindex ((Module.finBasis K (ΩV W)).map (ΩIso e)) σ
    ((isLat_PR W).map (ΩIso e) hP)
  unfold cΦ
  rw [← h1, ← h2]
  exact clsOf_eq _ _ _ _

def PaffR (D : Divisor) : Submodule R K where
  carrier := Paff D
  add_mem' := (Paff D).add_mem
  zero_mem' := (Paff D).zero_mem
  smul_mem' r f h := by
    change r • f ∈ Paff D
    rw [Algebra.smul_def]
    simpa using mul_mem_LS (algebraMap_mem_Paff_zero r) h

lemma mem_PaffR {D : Divisor} {f : K} : f ∈ PaffR D ↔ f ∈ Paff D := Iff.rfl

lemma detSpan_singleton (P : Submodule R K) :
    detSpan (Basis.singleton (Fin 1) K) P = P := by
  apply le_antisymm
  · rw [detSpan, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [Basis.det_apply, Matrix.det_unique]
    simp only [Basis.toMatrix_apply, Basis.singleton_repr]
    exact hv _
  · intro f hf
    have := det_mem_detSpan (Basis.singleton (Fin 1) K) (v := fun _ => f) (P := P)
      (fun _ => hf)
    rwa [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, Basis.singleton_repr] at this

theorem cΦ_of_equiv (φ : ΩV V ≃ₗ[K] K) (P : Submodule R K) (hP : ∀ x, x ∈ PR V ↔ φ x ∈ P) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ, ((I : FractionalIdeal R⁰ K) : Submodule R K) = P ∧
      cΦ V = ClassGroup.mk K I := by
  have hl := (isLat_PR V).map φ hP
  have hσ : finrank K (ΩV V) = 1 := by rw [φ.finrank_eq, Module.finrank_self]
  let σ : Fin (finrank K (ΩV V)) ≃ Fin 1 := finCongr hσ
  have hl' := hl.reindex σ
  have hsing : IsLat (Basis.singleton (Fin 1) K) P := by
    obtain ⟨d, hd, hb⟩ := hl'.bound
    obtain ⟨c, hc, hs⟩ := hl'.spans
    set b := ((Module.finBasis K (ΩV V)).map φ).reindex σ with hb_def
    have hb0 : b 0 ≠ 0 := b.ne_zero 0
    have hrepr : ∀ f : K, b.repr f 0 * b 0 = f := by
      intro f
      have := b.sum_repr f
      rw [Fin.sum_univ_one, smul_eq_mul] at this
      exact this
    obtain ⟨d', hd', x', hx'⟩ : ∃ d' : R, d' ≠ 0 ∧
        ∃ x' : R, algebraMap R K x' = algebraMap R K d' * b 0 := by
      obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) (b 0)
      refine ⟨y, nonZeroDivisors.ne_zero hy, x, ?_⟩
      rw [← hxy, mul_div_cancel₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hy)
    obtain ⟨d'', hd'', x'', hx''⟩ : ∃ d'' : R, d'' ≠ 0 ∧
        ∃ x'' : R, algebraMap R K x'' = algebraMap R K d'' * (b 0)⁻¹ := by
      obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) (b 0)⁻¹
      refine ⟨y, nonZeroDivisors.ne_zero hy, x, ?_⟩
      rw [← hxy, mul_div_cancel₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hy)
    refine ⟨⟨d * d', mul_ne_zero hd hd', fun f hf i => ?_⟩,
      ⟨c * d'', mul_ne_zero hc hd'', fun i => ?_⟩⟩
    · rw [Basis.singleton_repr]
      obtain ⟨x, hx⟩ : ∃ x : R, algebraMap R K x = algebraMap R K d * b.repr f 0 := hb f hf 0
      refine ⟨x * x', ?_⟩
      rw [map_mul, hx, hx', map_mul]
      calc algebraMap R K d * b.repr f 0 * (algebraMap R K d' * b 0)
          = algebraMap R K d * algebraMap R K d' * (b.repr f 0 * b 0) := by ring
        _ = algebraMap R K d * algebraMap R K d' * f := by rw [hrepr f]
    · rw [Basis.singleton_apply, smul_eq_mul, mul_one]
      have h1 := hs 0
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R K (c * d'') = algebraMap R K x'' * (algebraMap R K c * b 0) := by
        rw [hx'', map_mul]
        field_simp
      rw [h2]
      have := P.smul_mem x'' h1
      rwa [Algebra.smul_def] at this
  refine ⟨Units.mk0 (frac (Basis.singleton (Fin 1) K) P hsing) (frac_ne_zero _ _ hsing), ?_, ?_⟩
  · rw [Units.val_mk0, coe_frac, detSpan_singleton]
  · unfold cΦ
    rw [← clsOf_map (Module.finBasis K (ΩV V)) φ hP (isLat_PR V),
      ← clsOf_reindex _ σ hl, ← clsOf_eq _ _ hl' hsing]
    rfl

theorem cΦ_F {D : Divisor} (hD : deg D ≤ 3) :
    ∃ I : (FractionalIdeal R⁰ K)ˣ, ((I : FractionalIdeal R⁰ K) : Submodule R K) = PaffR D ∧
      cΦ (F D) = ClassGroup.mk K I := by
  refine cΦ_of_equiv (evIso hD).symm (PaffR D) fun x => ?_
  rw [mem_PR, mem_PaffR]
  have hx : x = evΩ D ((evIso hD).symm x) := ((evIso hD).apply_symm_apply x).symm
  conv_lhs => rw [hx]
  exact evΩ_mem_PV_iff hD _

end Curve

end

end B0078
