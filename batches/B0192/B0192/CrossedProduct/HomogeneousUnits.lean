module

public import B0192.CrossedProduct.Restrict
public import B0192.Hughes.UnitClosure

@[expose] public section

namespace B0192

universe u

noncomputable section

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)

theorem basisMap_single (g : G) (a : K) :
    X.basisMap (Finsupp.single g a) = X.coeff a * X.unit g :=
  Finsupp.sum_single_index (by rw [map_zero, zero_mul])

theorem eq_of_term_eq {a b : K} {g h : G} (ha : a ≠ 0)
    (e : X.coeff a * (X.unit g : X.R) = X.coeff b * X.unit h) : g = h := by
  rw [← basisMap_single, ← basisMap_single] at e
  rcases (Finsupp.single_eq_single_iff _ _ _ _).1 (X.basisMap_bijective.1 e) with h1 | h1
  · exact h1.1
  · exact absurd h1.1 ha

theorem exists_unit_inv (g : G) :
    ∃ e : K, (((X.unit g)⁻¹ : X.Rˣ) : X.R) = X.coeff e * X.unit g⁻¹ := by
  have := X.nontrivial
  obtain ⟨c, hc⟩ := X.mul g⁻¹ g
  obtain ⟨c1, -, hc1⟩ := X.exists_unit_one
  rw [inv_mul_cancel, hc1, ← map_mul] at hc
  have hne : c * c1 ≠ 0 := fun h0 =>
    (X.unit g⁻¹ * X.unit g).ne_zero (by rw [Units.val_mul, hc, h0, map_zero])
  refine ⟨(c * c1)⁻¹, Units.inv_eq_of_mul_eq_one_left ?_⟩
  rw [mul_assoc, hc, ← map_mul, inv_mul_cancel₀ hne, map_one]

theorem exists_term_mul_term (a b : K) (g h : G) :
    ∃ c : K, X.coeff a * (X.unit g : X.R) * (X.coeff b * X.unit h) =
      X.coeff c * X.unit (g * h) := by
  obtain ⟨b', hb'⟩ := X.conj g b
  obtain ⟨c, hc⟩ := X.mul g h
  refine ⟨a * b' * c, ?_⟩
  calc X.coeff a * (X.unit g : X.R) * (X.coeff b * X.unit h)
      = X.coeff a * ((X.unit g : X.R) * X.coeff b) * X.unit h := by simp only [mul_assoc]
    _ = X.coeff a * X.coeff b' * ((X.unit g : X.R) * X.unit h) := by
        rw [hb']; simp only [mul_assoc]
    _ = X.coeff (a * b' * c) * X.unit (g * h) := by rw [hc]; simp only [map_mul, mul_assoc]

theorem val_mul_inv_val {L : Subgroup G} (u : (X.sub L)ˣ) :
    ((u : X.sub L) : X.R) * ((u⁻¹ : (X.sub L)ˣ) : X.sub L) = 1 := by
  rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]

theorem val_ne_zero {L : Subgroup G} (u : (X.sub L)ˣ) : ((u : X.sub L) : X.R) ≠ 0 := by
  have := X.nontrivial
  intro h
  have h1 := X.val_mul_inv_val u
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

def homogeneousUnits (L : Subgroup G) : Subgroup (X.sub L)ˣ where
  carrier := {u | ∃ a : K, ∃ g ∈ L, ((u : X.sub L) : X.R) = X.coeff a * X.unit g}
  one_mem' := by
    obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
    refine ⟨c⁻¹, 1, L.one_mem, ?_⟩
    show (1 : X.R) = X.coeff c⁻¹ * X.unit 1
    rw [hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  mul_mem' := by
    rintro u v ⟨a, g, hg, hu⟩ ⟨b, h, hh, hv⟩
    obtain ⟨c, hc⟩ := X.exists_term_mul_term a b g h
    refine ⟨c, g * h, L.mul_mem hg hh, ?_⟩
    show ((u : X.sub L) : X.R) * ((v : X.sub L) : X.R) = _
    rw [hu, hv, hc]
  inv_mem' := by
    rintro u ⟨a, g, hg, hu⟩
    have hw := X.val_mul_inv_val u
    have ha : a ≠ 0 := fun h0 => X.val_ne_zero u (by rw [hu, h0, map_zero, zero_mul])
    obtain ⟨e, he⟩ := X.exists_unit_inv g
    obtain ⟨b, hb⟩ := X.conj g⁻¹ a⁻¹
    refine ⟨e * b, g⁻¹, L.inv_mem hg, ?_⟩
    have hv : (((X.unit g)⁻¹ : X.Rˣ) : X.R) * X.coeff a⁻¹ * ((u : X.sub L) : X.R) = 1 := by
      rw [hu, mul_assoc, ← mul_assoc (X.coeff a⁻¹), ← map_mul, inv_mul_cancel₀ ha, map_one,
        one_mul, Units.inv_mul]
    calc (((u⁻¹ : (X.sub L)ˣ) : X.sub L) : X.R)
        = (((X.unit g)⁻¹ : X.Rˣ) : X.R) * X.coeff a⁻¹ *
            (((u : X.sub L) : X.R) * ((u⁻¹ : (X.sub L)ˣ) : X.sub L)) := by
          rw [← mul_assoc, hv, one_mul]
      _ = X.coeff (e * b) * X.unit g⁻¹ := by
          rw [hw, mul_one, he, mul_assoc, hb, ← mul_assoc, ← map_mul]

variable {X}

theorem mem_homogeneousUnits {L : Subgroup G} {u : (X.sub L)ˣ} :
    u ∈ X.homogeneousUnits L ↔
      ∃ a : K, ∃ g ∈ L, ((u : X.sub L) : X.R) = X.coeff a * X.unit g :=
  Iff.rfl

variable (X)

def homogeneousValue {L : Subgroup G} (u : X.homogeneousUnits L) : X.R :=
  (((u : (X.sub L)ˣ) : X.sub L) : X.R)

def degreeFun {L : Subgroup G} (u : X.homogeneousUnits L) : G :=
  (mem_homogeneousUnits.1 u.2).choose_spec.choose

theorem degreeFun_mem {L : Subgroup G} (u : X.homogeneousUnits L) : X.degreeFun u ∈ L :=
  (mem_homogeneousUnits.1 u.2).choose_spec.choose_spec.1

theorem homogeneousValue_eq {L : Subgroup G} (u : X.homogeneousUnits L) :
    X.homogeneousValue u =
      X.coeff (mem_homogeneousUnits.1 u.2).choose * X.unit (X.degreeFun u) :=
  (mem_homogeneousUnits.1 u.2).choose_spec.choose_spec.2

theorem degreeFun_eq {L : Subgroup G} {u : X.homogeneousUnits L} {a : K} {g : G}
    (h : X.homogeneousValue u = X.coeff a * X.unit g) : X.degreeFun u = g := by
  have h0 := X.homogeneousValue_eq u
  rw [h] at h0
  have ha : a ≠ 0 := fun h1 => X.val_ne_zero (u : (X.sub L)ˣ) (by
    show X.homogeneousValue u = 0
    rw [h, h1, map_zero, zero_mul])
  exact (X.eq_of_term_eq ha h0).symm

def degree (L : Subgroup G) : X.homogeneousUnits L →* L where
  toFun u := ⟨X.degreeFun u, X.degreeFun_mem u⟩
  map_one' := Subtype.ext (by
    obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
    refine X.degreeFun_eq (a := c⁻¹) ?_
    show (1 : X.R) = X.coeff c⁻¹ * X.unit 1
    rw [hc, ← map_mul, inv_mul_cancel₀ hc0, map_one])
  map_mul' u v := Subtype.ext (by
    obtain ⟨c, hc⟩ := X.exists_term_mul_term (mem_homogeneousUnits.1 u.2).choose
      (mem_homogeneousUnits.1 v.2).choose (X.degreeFun u) (X.degreeFun v)
    refine X.degreeFun_eq (a := c) ?_
    show X.homogeneousValue u * X.homogeneousValue v = _
    rw [X.homogeneousValue_eq u, X.homogeneousValue_eq v, hc]
    rfl)

theorem coe_degree {L : Subgroup G} (u : X.homogeneousUnits L) :
    (X.degree L u : G) = X.degreeFun u :=
  rfl

def unitHom {L : Subgroup G} (i : DivRep (X.sub L)) : X.homogeneousUnits L →* i.Dˣ :=
  (Units.map i.map.toMonoidHom).comp (X.homogeneousUnits L).subtype

theorem coe_unitHom {L : Subgroup G} (i : DivRep (X.sub L)) (u : X.homogeneousUnits L) :
    (X.unitHom i u : i.D) = i.map ((u : (X.sub L)ˣ) : X.sub L) :=
  rfl

def termUnit (L : Subgroup G) (a : K) (ha : a ≠ 0) {g : G} (hg : g ∈ L) :
    X.homogeneousUnits L :=
  ⟨Units.map (X.restrictCoeff L).toMonoidHom (Units.mk0 a ha) * X.restrictUnit L ⟨g, hg⟩,
    ⟨a, g, hg, rfl⟩⟩

theorem homogeneousValue_termUnit (L : Subgroup G) (a : K) (ha : a ≠ 0) {g : G}
    (hg : g ∈ L) : X.homogeneousValue (X.termUnit L a ha hg) = X.coeff a * X.unit g :=
  rfl

theorem degree_termUnit (L : Subgroup G) (a : K) (ha : a ≠ 0) {g : G} (hg : g ∈ L) :
    (X.degree L (X.termUnit L a ha hg) : G) = g :=
  X.degreeFun_eq (X.homogeneousValue_termUnit L a ha hg)

def lift (L : Subgroup G) (g : L) : X.homogeneousUnits L :=
  ⟨X.restrictUnit L g, ⟨1, g, g.2, by rw [map_one, one_mul]; rfl⟩⟩

theorem degree_lift (L : Subgroup G) (g : L) : X.degree L (X.lift L g) = g :=
  Subtype.ext (X.degreeFun_eq (a := 1) (by
    show (X.unit g : X.R) = X.coeff 1 * X.unit g
    rw [map_one, one_mul]))

theorem degree_surjective (L : Subgroup G) : Function.Surjective (X.degree L) :=
  fun g => ⟨X.lift L g, X.degree_lift L g⟩

theorem coe_unitHom_lift {L : Subgroup G} (i : DivRep (X.sub L)) (g : L) :
    (X.unitHom i (X.lift L g) : i.D) = i.map (X.subUnit L g) :=
  rfl

def negOne (L : Subgroup G) : X.homogeneousUnits L :=
  ⟨-1, by
    obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
    refine ⟨-c⁻¹, 1, L.one_mem, ?_⟩
    show ((-1 : X.sub L) : X.R) = X.coeff (-c⁻¹) * X.unit 1
    rw [hc, ← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
    rfl⟩

theorem degree_negOne (L : Subgroup G) : X.degree L (X.negOne L) = 1 := by
  obtain ⟨c, hc0, hc⟩ := X.exists_unit_one
  refine Subtype.ext (X.degreeFun_eq (a := -c⁻¹) ?_)
  show ((-1 : X.sub L) : X.R) = X.coeff (-c⁻¹) * X.unit 1
  rw [hc, ← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
  rfl

theorem unitHom_negOne {L : Subgroup G} (i : DivRep (X.sub L)) :
    (X.unitHom i (X.negOne L) : i.D) = -1 := by
  show i.map ((-1 : (X.sub L)ˣ) : X.sub L) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]

theorem unitClosure_le_coefficientField {L : Subgroup G} (i : DivRep (X.sub L))
    (M : Subgroup G) :
    unitClosure (X.degree L) (X.unitHom i) (M.subgroupOf L) ≤ X.coefficientField i M := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  have hdeg : X.degreeFun u ∈ M := hu
  refine Subfield.subset_closure ⟨((u : (X.sub L)ˣ) : X.sub L), ?_, rfl⟩
  show X.homogeneousValue u ∈ X.sub M
  rw [X.homogeneousValue_eq u]
  exact mul_mem (X.coeff_mem_sub M _) (X.unit_mem_sub hdeg)

theorem coefficientField_le_unitClosure {L : Subgroup G} (i : DivRep (X.sub L))
    {M : Subgroup G} (hM : M ≤ L) :
    X.coefficientField i M ≤ unitClosure (X.degree L) (X.unitHom i) (M.subgroupOf L) := by
  classical
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hf⟩ := X.sub_subset_termSet M hx
  have hterm : ∀ (g : M) (a : K), X.coeff a * (X.unit g : X.R) ∈ X.sub L := fun g a =>
    mul_mem (X.coeff_mem_sub L a) (X.unit_mem_sub (hM g.2))
  have hx' : x = f.sum fun g a => (⟨X.coeff a * X.unit g, hterm g a⟩ : X.sub L) := by
    refine Subtype.ext ?_
    rw [← hf]
    exact (map_finsuppSum (X.sub L).subtype f
      (fun g a => (⟨X.coeff a * X.unit g, hterm g a⟩ : X.sub L))).symm
  rw [hx', map_finsuppSum]
  refine Subfield.sum_mem _ fun g _ => ?_
  show i.map ⟨X.coeff (f g) * X.unit (g : G), hterm g (f g)⟩ ∈ _
  by_cases ha : f g = 0
  · have h0 : (⟨X.coeff (f g) * X.unit g, hterm g (f g)⟩ : X.sub L) = 0 :=
      Subtype.ext (by
        show X.coeff (f g) * (X.unit g : X.R) = 0
        rw [ha, map_zero, zero_mul])
    rw [h0, map_zero]
    exact Subfield.zero_mem _
  · have hmem : (X.degree L (X.termUnit L (f g) ha (hM g.2)) : G) ∈ M := by
      rw [X.degree_termUnit]
      exact g.2
    exact unit_mem_unitClosure (X.degree L) (X.unitHom i) (M := M.subgroupOf L) hmem

theorem unitClosure_eq_coefficientField {L : Subgroup G} (i : DivRep (X.sub L))
    {M : Subgroup G} (hM : M ≤ L) :
    unitClosure (X.degree L) (X.unitHom i) (M.subgroupOf L) = X.coefficientField i M :=
  le_antisymm (X.unitClosure_le_coefficientField i M) (X.coefficientField_le_unitClosure i hM)

end CrossedProduct

end

end B0192
