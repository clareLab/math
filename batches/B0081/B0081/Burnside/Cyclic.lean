module

public import B0081.Burnside.Ideal
public import B0081.Burnside.Trace
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Group.Action.Sigma

@[expose] public noncomputable section

namespace B0081

open MulAction Finset Subgroup

open scoped Classical

universe u

variable {G : Type u} [Group G]

section Sigma

variable {ι : Type*} [Fintype ι] (F : ι → Type*) [∀ i, MulAction G (F i)] [∀ i, Finite (F i)]

theorem marks_sigma : marks G (Σ i, F i) = ∑ i, marks G (F i) := by
  funext K
  simp only [marks, Finset.sum_apply]
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  congr 1
  have hmem : ∀ (i : ι) (a : F i), (⟨i, a⟩ : Σ i, F i) ∈ fixedPoints K (Σ i, F i) ↔
      a ∈ fixedPoints K (F i) := fun i a ↦ by
    simp only [mem_fixedPoints_subgroup, Sigma.smul_mk, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, (hmem _ _).mp x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, (hmem _ _).mpr y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Sigma

section Mobius

variable [Fintype G]

def cyclicMobius : Subgroup G → ℤ :=
  (wellFounded_gt (α := Subgroup G)).fix fun C m ↦
    if IsCyclic C then 1 - ∑ D ∈ (univ.filter (C < ·)).attach, m D.1 (mem_filter.mp D.2).2
    else 0

theorem cyclicMobius_eq (C : Subgroup G) : cyclicMobius C =
    if IsCyclic C then 1 - ∑ D ∈ univ.filter (C < ·), cyclicMobius D else 0 := by
  rw [cyclicMobius, WellFounded.fix_eq]
  simp only [Finset.sum_attach]

theorem sum_cyclicMobius {C : Subgroup G} (hC : IsCyclic C) :
    ∑ D ∈ univ.filter (C ≤ ·), cyclicMobius D = 1 := by
  have : univ.filter (C ≤ ·) = insert C (univ.filter (C < ·)) := by
    ext D
    simp [le_iff_eq_or_lt, eq_comm]
  rw [this, sum_insert (by simp), cyclicMobius_eq C]
  simp only [hC, ↓reduceIte]
  ring

theorem sum_cyclicMobius_mem (h : G) : ∑ D ∈ univ.filter (h ∈ ·), cyclicMobius D = 1 := by
  have : univ.filter (fun D : Subgroup G ↦ h ∈ D) = univ.filter (zpowers h ≤ ·) := by
    ext D
    simp [zpowers_le]
  rw [this, sum_cyclicMobius inferInstance]

omit [Fintype G] in
theorem smul_mk_eq_iff (C : Subgroup G) (g z : G) :
    g • (z : G ⧸ C) = z ↔ z⁻¹ * g * z ∈ C := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← C.inv_mem_iff]
  rw [show ((g * z)⁻¹ * z)⁻¹ = z⁻¹ * g * z by group]

theorem card_mul_marks_quotient (C : Subgroup G) (g : G) :
    (Nat.card C : ℤ) * marks G (G ⧸ C) (zpowers g) =
      ((univ.filter fun z : G ↦ z⁻¹ * g * z ∈ C).card : ℤ) := by
  rw [marks_zpowers]
  norm_cast
  rw [show Nat.card {x : G ⧸ C // g • x = x} = Nat.card ↑{q : G ⧸ C | g • q = q} from rfl,
    ← QuotientGroup.card_preimage_mk C {q | g • q = q}]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ smul_mk_eq_iff C g z)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_cyclicMobius_mul_marks (g : G) :
    ∑ C, cyclicMobius C * ((Nat.card C : ℤ) * marks G (G ⧸ C) (zpowers g)) = Nat.card G := by
  simp_rw [card_mul_marks_quotient, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ z : G, ∑ C : Subgroup G, cyclicMobius C *
      ((if z⁻¹ * g * z ∈ C then 1 else 0 : ℕ) : ℤ) = 1 := fun z ↦ by
    rw [← sum_cyclicMobius_mem (z⁻¹ * g * z), Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    split_ifs <;> simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

theorem marks_quotient_eq_zero {C H : Subgroup G} (hC : IsCyclic C) (hH : ¬ IsCyclic H) :
    marks G (G ⧸ C) H = 0 := by
  by_contra hne
  have hpos : 0 < marks G (G ⧸ C) H :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
  obtain ⟨q, hq⟩ := exists_le_stabilizer_of_marks_pos hpos
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  have hmem : ∀ h : H, z⁻¹ * (h : G) * z ∈ C := fun h ↦
    (smul_mk_eq_iff C h z).mp (hq h.2)
  let f : H →* C :=
    { toFun := fun h ↦ ⟨z⁻¹ * h * z, hmem h⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext
        (show z⁻¹ * ((a : G) * b) * z = (z⁻¹ * a * z) * (z⁻¹ * b * z) by group) }
  exact hH (isCyclic_of_injective f fun a b hab ↦ Subtype.ext (mul_left_cancel (mul_right_cancel
    (congrArg Subtype.val hab : z⁻¹ * (a : G) * z = z⁻¹ * b * z))))

def cosetSum (n : Subgroup G → ℕ) : Type u := Σ p : Σ C : Subgroup G, Fin (n C), G ⧸ p.1

instance (n : Subgroup G → ℕ) : MulAction G (cosetSum n) :=
  inferInstanceAs (MulAction G (Σ p : Σ C : Subgroup G, Fin (n C), G ⧸ p.1))

instance (n : Subgroup G → ℕ) : Finite (cosetSum n) :=
  inferInstanceAs (Finite (Σ p : Σ C : Subgroup G, Fin (n C), G ⧸ p.1))

theorem marks_cosetSum (n : Subgroup G → ℕ) :
    marks G (cosetSum n) = ∑ C, (n C : ℤ) • marks G (G ⧸ C) := by
  rw [show marks G (cosetSum n) = marks G (Σ p : Σ C : Subgroup G, Fin (n C), G ⧸ p.1) from rfl,
    marks_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  change ∑ _x : Fin (n C), marks G (G ⧸ C) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, natCast_zsmul]

variable (G) in
def positiveCosets : Type u := cosetSum fun C : Subgroup G ↦ Nat.card C * (cyclicMobius C).toNat

variable (G) in
def negativeCosets : Type u := (Σ _ : Fin (Nat.card G), G ⧸ (⊤ : Subgroup G)) ⊕
  cosetSum fun C : Subgroup G ↦ Nat.card C * (-cyclicMobius C).toNat

instance : MulAction G (positiveCosets G) := inferInstanceAs (MulAction G (cosetSum _))

instance : Finite (positiveCosets G) := inferInstanceAs (Finite (cosetSum _))

instance : MulAction G (negativeCosets G) :=
  inferInstanceAs (MulAction G ((Σ _ : Fin (Nat.card G), G ⧸ (⊤ : Subgroup G)) ⊕ cosetSum _))

instance : Finite (negativeCosets G) :=
  inferInstanceAs (Finite ((Σ _ : Fin (Nat.card G), G ⧸ (⊤ : Subgroup G)) ⊕ cosetSum _))

theorem marks_negativeCosets_sub (H : Subgroup G) :
    marks G (negativeCosets G) H - marks G (positiveCosets G) H =
      Nat.card G - ∑ C, cyclicMobius C * ((Nat.card C : ℤ) * marks G (G ⧸ C) H) := by
  have : Unique (G ⧸ (⊤ : Subgroup G)) :=
    @uniqueOfSubsingleton _ QuotientGroup.subsingleton_quotient_top (1 : G)
  rw [show marks G (negativeCosets G) = marks G ((Σ _ : Fin (Nat.card G),
      G ⧸ (⊤ : Subgroup G)) ⊕ cosetSum fun C : Subgroup G ↦ Nat.card C * (-cyclicMobius C).toNat)
    from rfl, marks_sum, marks_sigma, show marks G (positiveCosets G) = marks G (cosetSum
      fun C : Subgroup G ↦ Nat.card C * (cyclicMobius C).toNat) from rfl, marks_cosetSum,
    marks_cosetSum, marks_unique]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
  have key : ∀ C : Subgroup G, ((Nat.card C * (-cyclicMobius C).toNat : ℕ) : ℤ) -
      ((Nat.card C * (cyclicMobius C).toNat : ℕ) : ℤ) = -(Nat.card C * cyclicMobius C) := by
    intro C
    push_cast
    rw [← mul_sub, ← neg_sub, Int.toNat_sub_toNat_neg, mul_neg]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← sub_mul, key]
  ring

theorem card_fixedBy_negativeCosets (g : G) :
    Nat.card {x : negativeCosets G // g • x = x} =
      Nat.card {x : positiveCosets G // g • x = x} := by
  have h := marks_negativeCosets_sub (zpowers g)
  rw [sum_cyclicMobius_mul_marks, sub_self, sub_eq_zero, marks_zpowers, marks_zpowers] at h
  exact_mod_cast h

theorem sub_mul_eq_card_smul (y : burnsideRing G)
    (hy : ∀ g : G, (y : Subgroup G → ℤ) (zpowers g) = 0) :
    (burnsideClass G (negativeCosets G) - burnsideClass G (positiveCosets G)) * y =
      (Nat.card G : ℤ) • y := by
  refine eq_of_markHom_eq fun H ↦ ?_
  rw [map_mul, map_zsmul, smul_eq_mul, map_sub, markHom_apply, markHom_apply, markHom_apply,
    coe_burnsideClass, coe_burnsideClass, marks_negativeCosets_sub]
  by_cases hH : IsCyclic H
  · obtain ⟨g, rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.mp hH
    rw [hy g, mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun C _ ↦ ?_, sub_zero]
    by_cases hC : IsCyclic C
    · rw [marks_quotient_eq_zero hC hH, mul_zero, mul_zero]
    · rw [cyclicMobius_eq]
      simp only [hC, ↓reduceIte, zero_mul]

end Mobius

end B0081
