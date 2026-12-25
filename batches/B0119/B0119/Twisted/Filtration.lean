module

public import B0119.Twisted.Digit
public import B0119.Cube.Degree

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

section Basic

variable {p : ℕ}

theorem zmodSquareFiltration_of_le_two {i : ℕ} (h : i ≤ 2) : zmodSquareFiltration p i = ⊤ := by
  show (if i ≤ 2 then ⊤ else if i ≤ p + 1 then AddSubgroup.zmultiples (p : ZMod (p ^ 2))
    else ⊥) = ⊤
  rw [ite_eq_left h]

theorem zmodSquareFiltration_of_two_lt {i : ℕ} (h : 2 < i) (h' : i ≤ p + 1) :
    zmodSquareFiltration p i = AddSubgroup.zmultiples (p : ZMod (p ^ 2)) := by
  show (if i ≤ 2 then ⊤ else if i ≤ p + 1 then AddSubgroup.zmultiples (p : ZMod (p ^ 2))
    else ⊥) = _
  rw [ite_eq_right (by omega), ite_eq_left h']

theorem zmodSquareFiltration_eq_bot {i : ℕ} (h : 2 < i) (h' : p + 1 < i) :
    zmodSquareFiltration p i = ⊥ := by
  show (if i ≤ 2 then ⊤ else if i ≤ p + 1 then AddSubgroup.zmultiples (p : ZMod (p ^ 2))
    else ⊥) = ⊥
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem degreeFiltration_of_le {A : Type*} [AddCommGroup A] {t i : ℕ} (h : i ≤ t) :
    degreeFiltration A t i = ⊤ := by
  show (if i ≤ t then ⊤ else ⊥) = ⊤
  rw [ite_eq_left h]

theorem degreeFiltration_of_lt {A : Type*} [AddCommGroup A] {t i : ℕ} (h : t < i) :
    degreeFiltration A t i = ⊥ := by
  show (if i ≤ t then ⊤ else ⊥) = ⊥
  rw [ite_eq_right (by omega)]

theorem isFiltration_zmodSquareFiltration : IsFiltration (zmodSquareFiltration p) := by
  refine ⟨zmodSquareFiltration_of_le_two (by omega), zmodSquareFiltration_of_le_two (by omega),
    fun i => ?_⟩
  by_cases h1 : i + 1 ≤ 2
  · exact le_of_eq (by
      rw [zmodSquareFiltration_of_le_two h1, zmodSquareFiltration_of_le_two (by omega)])
  · by_cases h2 : i + 1 ≤ p + 1
    · by_cases h3 : i ≤ 2
      · rw [zmodSquareFiltration_of_le_two h3]
        exact le_top
      · exact le_of_eq (by
          rw [zmodSquareFiltration_of_two_lt (by omega) h2,
            zmodSquareFiltration_of_two_lt (by omega) (by omega)])
    · rw [zmodSquareFiltration_eq_bot (by omega) (by omega)]
      exact bot_le

theorem natCast_mul_self_eq_zero : (p : ZMod (p ^ 2)) * p = 0 := by
  rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]

theorem nsmul_eq_zero_of_mem {a : ZMod (p ^ 2)}
    (ha : a ∈ AddSubgroup.zmultiples (p : ZMod (p ^ 2))) : p • a = 0 := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
  rw [zsmul_eq_mul, nsmul_eq_mul]
  calc (p : ZMod (p ^ 2)) * (k * p) = k * (p * p) := by ring
    _ = 0 := by rw [natCast_mul_self_eq_zero, mul_zero]

theorem isHomogeneousFiltration_degreeFiltration (t : ℕ) :
    IsHomogeneousFiltration p (degreeFiltration (ZMod p) t) := by
  intro i a _
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact zero_mem _

theorem isFiltration_twistFiltration {b : ℕ} (hb : 1 ≤ b) :
    IsFiltration (twistFiltration p b) :=
  (isFiltration_degreeFiltration hb).prod
    (isFiltration_zmodSquareFiltration.prod (isFiltration_degreeFiltration (by omega)))

theorem twistFiltration_eq_bot {b : ℕ} (hb : 1 ≤ b) :
    twistFiltration p b (p + 1 + b + 1) = ⊥ :=
  prodFiltration_eq_bot (degreeFiltration_of_lt (by omega))
    (prodFiltration_eq_bot (zmodSquareFiltration_eq_bot (by omega) (by omega))
      (degreeFiltration_of_lt (by omega)))

variable {ι : Type*} [Fintype ι]

theorem isHostKraCube_twistFiltration_iff {b : ℕ}
    {q : (ι → Fin 2) → ZMod p × ZMod (p ^ 2) × ZMod p} :
    IsHostKraCube (twistFiltration p b) q ↔ IsDegreeLT ι (b + 1) (fun v => (q v).1) ∧
      IsHostKraCube (zmodSquareFiltration p) (fun v => (q v).2.1) ∧
        IsDegreeLT ι (p + 1 + b + 1) (fun v => (q v).2.2) := by
  simp only [twistFiltration, isHostKraCube_prod_iff, isHostKraCube_degreeFiltration_iff]

omit [Fintype ι] in
theorem mobius_reduction [DecidableEq ι] (y : (ι → Fin 2) → ZMod (p ^ 2)) (S : Finset ι) :
    mobius (fun v => reduction p (y v)) S = reduction p (mobius y S) :=
  mobius_map (reduction p).toAddMonoidHom y S

theorem isHostKraCube_zmodSquareFiltration_of_card_le (h : Fintype.card ι ≤ 2)
    (y : (ι → Fin 2) → ZMod (p ^ 2)) : IsHostKraCube (zmodSquareFiltration p) y := by
  classical
  rw [isHostKraCube_iff]
  intro S
  rw [zmodSquareFiltration_of_le_two ((card_le_univ S).trans h)]
  exact AddSubgroup.mem_top _

end Basic

section Sums

variable {ι : Type*} [Fintype ι]

theorem map_monomialSum {A B F : Type*} [AddCommGroup A] [AddCommGroup B] [FunLike F A B]
    [AddMonoidHomClass F A B] (φ : F) (a : Finset ι → A) (v : ι → Fin 2) :
    φ (monomialSum a v) = monomialSum (fun S => φ (a S)) v := by
  unfold monomialSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rfl
  · exact map_zero φ

omit [Fintype ι] in
theorem mobius_zero [DecidableEq ι] {A : Type*} [AddCommGroup A] (S : Finset ι) :
    mobius (fun _ : ι → Fin 2 => (0 : A)) S = 0 := by
  simp [mobius]

end Sums

def liftDigit (p : ℕ) (u : ZMod p) : ZMod (p ^ 2) := (u.val : ZMod (p ^ 2))

variable {p : ℕ} [hp : Fact p.Prime]

theorem nsmul_mem_zmultiples_natCast (a : ZMod (p ^ 2)) :
    p • a ∈ AddSubgroup.zmultiples (p : ZMod (p ^ 2)) := by
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(a.val : ℤ), ?_⟩
  rw [natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

theorem isHomogeneousFiltration_zmodSquareFiltration :
    IsHomogeneousFiltration p (zmodSquareFiltration p) := by
  have h2 := hp.out.two_le
  intro i a ha
  by_cases hi : i ≤ 2
  · by_cases hi' : i + p - 1 ≤ 2
    · rw [zmodSquareFiltration_of_le_two hi']
      exact AddSubgroup.mem_top _
    · rw [zmodSquareFiltration_of_two_lt (by omega) (by omega)]
      exact nsmul_mem_zmultiples_natCast a
  · by_cases hi2 : i ≤ p + 1
    · rw [zmodSquareFiltration_of_two_lt (by omega) hi2] at ha
      rw [nsmul_eq_zero_of_mem ha]
      exact zero_mem _
    · rw [zmodSquareFiltration_eq_bot (by omega) (by omega), AddSubgroup.mem_bot] at ha
      rw [ha, smul_zero]
      exact zero_mem _

theorem isHomogeneousFiltration_twistFiltration (b : ℕ) :
    IsHomogeneousFiltration p (twistFiltration p b) :=
  (isHomogeneousFiltration_degreeFiltration b).prod
    (isHomogeneousFiltration_zmodSquareFiltration.prod
      (isHomogeneousFiltration_degreeFiltration _))

variable {ι : Type*} [Fintype ι]

theorem isDegreeLT_reduction {y : (ι → Fin 2) → ZMod (p ^ 2)}
    (hy : IsHostKraCube (zmodSquareFiltration p) y) :
    IsDegreeLT ι 3 (fun v => reduction p (y v)) := by
  classical
  rw [isHostKraCube_iff] at hy
  rw [isDegreeLT_iff]
  intro S hS
  rw [mobius_reduction]
  have h := hy S
  by_cases h1 : S.card ≤ p + 1
  · rw [zmodSquareFiltration_of_two_lt (by omega) h1] at h
    exact reduction_eq_zero_of_mem h
  · rw [zmodSquareFiltration_eq_bot (by omega) (by omega), AddSubgroup.mem_bot] at h
    rw [h, map_zero]

theorem reduction_liftDigit (u : ZMod p) : reduction p (liftDigit p u) = u := by
  rw [liftDigit, reduction_natCast, ZMod.natCast_zmod_val]

theorem secondDigit_liftDigit (u : ZMod p) : secondDigit p (liftDigit p u) = 0 := by
  have h1 : u.val < p := ZMod.val_lt u
  rw [liftDigit, secondDigit, ZMod.val_natCast, Nat.mod_eq_of_lt (h1.trans lt_sq),
    Nat.div_eq_of_lt h1, Nat.cast_zero]

theorem liftDigit_zero : liftDigit p 0 = 0 := by
  rw [liftDigit, ZMod.val_zero, Nat.cast_zero]

theorem twistMap_liftDigit (x u z : ZMod p) : twistMap p (x, liftDigit p u, z) = (x, u, z) := by
  simp only [twistMap_apply, reduction_liftDigit, secondDigit_liftDigit, mul_zero, sub_zero]

theorem exists_lift_of_isDegreeLT {u : (ι → Fin 2) → ZMod p} (hu : IsDegreeLT ι 3 u) :
    ∃ y, IsHostKraCube (zmodSquareFiltration p) y ∧ ∀ v, reduction p (y v) = u v := by
  classical
  refine ⟨monomialSum (fun S => liftDigit p (mobius u S)),
    ⟨fun S => liftDigit p (mobius u S), fun S => ?_, fun v => rfl⟩, fun v => ?_⟩
  · show liftDigit p (mobius u S) ∈ zmodSquareFiltration p S.card
    by_cases hS : S.card ≤ 2
    · rw [zmodSquareFiltration_of_le_two hS]
      exact AddSubgroup.mem_top _
    · rw [isDegreeLT_iff.1 hu S (by omega), liftDigit_zero]
      exact zero_mem _
  · rw [map_monomialSum]
    simp only [reduction_liftDigit]
    exact sum_mobius u v

theorem digitShift_secondDigit {a : ZMod (p ^ 2)} (ha : reduction p a = 0) :
    digitShift p (secondDigit p a) = a := by
  obtain ⟨m, rfl⟩ := exists_digitShift_eq ha
  have h := secondDigit_add_digitShift (p := p) 0 m
  rw [zero_add, secondDigit_zero, zero_add] at h
  rw [h]

theorem exists_secondDigit_eq_add {y y' : (ι → Fin 2) → ZMod (p ^ 2)}
    (hy : IsHostKraCube (zmodSquareFiltration p) y)
    (hy' : IsHostKraCube (zmodSquareFiltration p) y')
    (h : ∀ v, reduction p (y v) = reduction p (y' v)) :
    ∃ t : (ι → Fin 2) → ZMod p, IsDegreeLT ι (p + 2) t ∧
      ∀ v, secondDigit p (y' v) = secondDigit p (y v) + t v := by
  classical
  have he : ∀ S, mobius (fun v => y' v - y v) S ∈ zmodSquareFiltration p S.card :=
    isHostKraCube_iff.1 (hy'.sub hy)
  have hred : ∀ S, reduction p (mobius (fun v => y' v - y v) S) = 0 := by
    intro S
    rw [← mobius_reduction]
    have e : (fun v => reduction p (y' v - y v)) = fun _ => 0 := by
      funext v
      rw [map_sub, h v, sub_self]
    rw [e, mobius_zero]
  have hds : ∀ S, digitShift p (secondDigit p (mobius (fun v => y' v - y v) S)) =
      mobius (fun v => y' v - y v) S := fun S => digitShift_secondDigit (hred S)
  refine ⟨monomialSum (fun S => secondDigit p (mobius (fun v => y' v - y v) S)),
    ⟨fun S => secondDigit p (mobius (fun v => y' v - y v) S), fun S hS => ?_, fun v => rfl⟩,
    fun v => ?_⟩
  · have hmem := he S
    have h2 := hp.out.two_le
    rw [zmodSquareFiltration_eq_bot (by omega) (by omega), AddSubgroup.mem_bot] at hmem
    show secondDigit p (mobius (fun v => y' v - y v) S) = 0
    rw [hmem, secondDigit_zero]
  · have hev : digitShift p
        (monomialSum (fun S => secondDigit p (mobius (fun v => y' v - y v) S)) v) =
        y' v - y v := by
      rw [map_monomialSum]
      simp only [hds]
      exact sum_mobius (fun v => y' v - y v) v
    have hev' : y' v = y v + digitShift p
        (monomialSum (fun S => secondDigit p (mobius (fun v => y' v - y v) S)) v) := by
      rw [hev]
      abel
    rw [hev', secondDigit_add_digitShift]

theorem isDegreeLT_twist_correction {b : ℕ} {q : (ι → Fin 2) → ZMod p × ZMod (p ^ 2) × ZMod p}
    (hq : IsHostKraCube (twistFiltration p b) q) {y : (ι → Fin 2) → ZMod (p ^ 2)}
    (hy : IsHostKraCube (zmodSquareFiltration p) y)
    (h : ∀ v, reduction p (y v) = reduction p (q v).2.1) :
    IsDegreeLT ι (p + 1 + b + 1) (fun v => ((q v).2.2 - (q v).1 * secondDigit p (q v).2.1) +
      (q v).1 * secondDigit p (y v)) := by
  obtain ⟨hx, hy0, hz⟩ := isHostKraCube_twistFiltration_iff.1 hq
  obtain ⟨t, ht, hst⟩ := exists_secondDigit_eq_add hy0 hy (fun v => (h v).symm)
  have hsum := hz.add ((isDegreeLT_mul hx ht).mono
    (show b + 1 + (p + 2) - 1 ≤ p + 1 + b + 1 by omega))
  convert hsum using 1
  funext v
  simp only [hst v]
  ring

end B0119
