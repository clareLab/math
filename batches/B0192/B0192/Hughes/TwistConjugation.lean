module

public import B0192.Hughes.CharacterTwist

public section

namespace B0192

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {P Q J : Subgroup G}
  {ψ : J →* Multiplicative ℤ}

theorem unitClosure_induction {C : unitClosure deg φ P → Prop}
    (gen : ∀ u (hu : deg u ∈ P), C ⟨φ u, unit_mem_unitClosure deg φ hu⟩)
    (one : C 1) (add : ∀ a b, C a → C b → C (a + b))
    (mul : ∀ a b, C a → C b → C (a * b))
    (neg : ∀ a, C a → C (-a)) (inv : ∀ a, C a → C a⁻¹)
    (a : unitClosure deg φ P) : C a := by
  let S : Set (unitClosure deg φ P) := Set.range fun u : P.comap deg =>
    (⟨φ u, unit_mem_unitClosure deg φ u.2⟩ : unitClosure deg φ P)
  have hl : unitClosure deg φ P ≤ (Subfield.closure S).map (unitClosure deg φ P).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Subfield.mem_map.mpr ⟨_, Subfield.subset_closure ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  obtain ⟨y, hy, hy'⟩ := Subfield.mem_map.mp (hl a.2)
  have hya : y = a := Subtype.ext hy'
  subst a
  clear hy'
  induction hy using Subfield.closure_induction with
  | mem _ h => obtain ⟨u, rfl⟩ := h; exact gen u u.2
  | one => exact one
  | add a b _ _ ha hb => exact add a b ha hb
  | mul a b _ _ ha hb => exact mul a b ha hb
  | neg a _ ha => exact neg a ha
  | inv a _ ha => exact inv a ha

theorem unitConjugation_mem_of_le (deg : U →* G) (φ : U →* Dˣ) {t : U}
    (h : ∀ g ∈ P, deg t * g * (deg t)⁻¹ ∈ Q) {x : D} (hx : x ∈ unitClosure deg φ P) :
    unitConjugation φ t x ∈ unitClosure deg φ Q := by
  have hl : unitClosure deg φ P ≤ (unitClosure deg φ Q).comap (unitConjugation φ t) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap, unitConjugation_unit]
    refine unit_mem_unitClosure deg φ ?_
    rw [map_mul, map_mul, map_inv]
    exact h _ hu
  exact hl hx

theorem IsCharacterTwist.conjugation
    {k : unitClosure deg φ P →+* CentralLaurentSeries D}
    {l : unitClosure deg φ Q →+* CentralLaurentSeries D}
    (hk : IsCharacterTwist deg φ ψ P k) (hl : IsCharacterTwist deg φ ψ Q l)
    {t : U} (ht : deg t ∈ J) (h : ∀ g ∈ P, deg t * g * (deg t)⁻¹ ∈ Q)
    (a : unitClosure deg φ P) :
    l ⟨unitConjugation φ t a, unitConjugation_mem_of_le deg φ h a.2⟩ =
      twistedUnit deg φ ψ t * k a * (twistedUnit deg φ ψ t)⁻¹ := by
  let w := Units.mk0 _ (twistedUnit_ne_zero (φ := φ) (ψ := ψ) ht)
  let f := ((unitConjugation φ t).comp (unitClosure deg φ P).subtype).codRestrict
    (unitClosure deg φ Q) (fun x => unitConjugation_mem_of_le deg φ h x.2)
  let g := unitConjugation (MonoidHom.id (CentralLaurentSeries D)ˣ) w
  change (l.comp f) a = (g.comp k) a
  induction a using unitClosure_induction with
  | gen u hu =>
    have hm : deg (t * u * t⁻¹) ∈ Q := by rw [map_mul, map_mul, map_inv]; exact h _ hu
    have he : f ⟨φ u, unit_mem_unitClosure deg φ hu⟩ =
        ⟨φ (t * u * t⁻¹), unit_mem_unitClosure deg φ hm⟩ :=
      Subtype.ext (unitConjugation_unit φ t u)
    have htu : deg (t * u) ∈ J := by rw [map_mul]; exact J.mul_mem ht (hk.1 hu)
    have hi : deg t⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem ht
    rw [RingHom.comp_apply, he, hl.2 _ hm, RingHom.comp_apply, hk.2 _ hu,
      twistedUnit_mul htu hi, twistedUnit_mul ht (hk.1 hu), twistedUnit_inv ht]
    rfl
  | one => rw [map_one, map_one]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  | neg _ ha => rw [map_neg, map_neg, ha]
  | inv _ ha => rw [map_inv₀, map_inv₀, ha]

end B0192
