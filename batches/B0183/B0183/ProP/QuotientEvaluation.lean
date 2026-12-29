module

public import B0183.Series.Evaluation
public import B0183.ProP.Augmentation
public import B0183.ProP.GroupAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

variable {R : Type u} [CommRing R] {I : Ideal R}

theorem mem_adicLevel_self_iff {h : ℕ} {r : R} :
    r ∈ Series.adicLevel (S := R) I h ↔ r ∈ I ^ h := by
  change r ∈ I ^ h • (⊤ : Ideal R) ↔ _
  rw [smul_eq_mul, Ideal.mul_top]

section Finite

variable {C : Type v} [Monoid C]

theorem eq_sum_smul_single (x : MonoidAlgebra R C) :
    x = ∑ c ∈ x.coeff.support, x.coeff c • single c (1 : R) := by
  apply MonoidAlgebra.coeff_injective
  rw [coeff_sum]
  simp only [coeff_smul, coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (Finsupp.sum_single x.coeff).symm

theorem mem_adicLevel_iff {h : ℕ} {x : MonoidAlgebra R C} :
    x ∈ Series.adicLevel I h ↔ ∀ c, x.coeff c ∈ I ^ h := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr t _ c => ?_) (fun a b ha hb c => ?_)
    · rw [coeff_smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem (ha c) (hb c)
  · intro hx
    rw [eq_sum_smul_single x]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem_smul (hx c) Submodule.mem_top

variable [Finite C] [IsAdicComplete I R]

instance : IsAdicComplete I (MonoidAlgebra R C) where
  haus' x hx := by
    apply MonoidAlgebra.coeff_injective
    ext c
    have : ∀ n, x.coeff c ∈ I ^ n • (⊤ : Submodule R R) := fun n => by
      have h := hx n
      rw [SModEq.sub_mem, sub_zero] at h
      exact mem_adicLevel_self_iff.mpr (mem_adicLevel_iff.mp h c)
    have h0 := IsHausdorff.haus (I := I) (M := R) inferInstance (x.coeff c)
      fun n => by rw [SModEq.sub_mem, sub_zero]; exact this n
    rw [h0]
    rfl
  prec' f hf := by
    classical
    have := Fintype.ofFinite C
    have hc : ∀ c : C, ∃ L : R, ∀ n, (f n).coeff c - L ∈ I ^ n := by
      intro c
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance
        (f := fun n => (f n).coeff c) (by
          intro m n hmn
          have h := hf hmn
          rw [SModEq.sub_mem] at h ⊢
          rw [← Finsupp.sub_apply, ← MonoidAlgebra.coeff_sub]
          exact mem_adicLevel_self_iff.mpr (mem_adicLevel_iff.mp h c))
      refine ⟨L, fun n => ?_⟩
      have h := hL n
      rw [SModEq.sub_mem] at h
      exact mem_adicLevel_self_iff.mp h
    choose L hL using hc
    refine ⟨∑ c, L c • single c (1 : R), fun n => ?_⟩
    rw [SModEq.sub_mem]
    refine mem_adicLevel_iff.mpr fun c => ?_
    have hcoeff : (∑ c, L c • single c (1 : R)).coeff c = L c := by
      rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single c]
      · simp [coeff_single]
      · intro b _ hb
        simp [coeff_single, hb]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff]
    exact hL c n

end Finite

variable (I) in
def groupFamily (p : ℕ) [Fact p.Prime] (hp : (p : R) ∈ I) {C : Type v} [Group C] [Finite C]
    (hC : IsPGroup p C) {X : Type w} (g : X → C) (J : Finset X) (hJ : ∀ x ∉ J, g x = 1) :
    Series.NilpotentFamily I (MonoidAlgebra R C) X where
  elem x := single (g x) 1 - 1
  support := J
  eq_zero x hx := by rw [hJ x hx, ← one_def, sub_self]
  nilpotent h := ⟨h * Nat.card C, fun w hw => by
    refine mem_adicLevel_iff.mpr fun c => ?_
    let φ := Ideal.Quotient.mk (I ^ h)
    have hk : ((p : R ⧸ I ^ h)) ^ h = 0 := by
      rw [← map_natCast φ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp h
    have hz := prod_single_sub_one_eq_zero_of_pow p hk C hC (w.map g)
      (by rw [List.length_map]; exact hw)
    have hm : mapRingHom C φ (w.map fun x => single (g x) (1 : R) - 1).prod = 0 := by
      rw [map_list_prod, List.map_map, ← hz, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp [map_sub, map_one]
    have := congrArg (fun z => z.coeff c) hm
    simp only [coeff_mapRingHom] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using this)⟩

end B0183
