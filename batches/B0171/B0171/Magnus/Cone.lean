module

public import B0171.Magnus.Filtration
public import B0171.Magnus.Order
public import B0171.MalcevNeumann.PositiveCone

@[expose] public section

namespace B0171

open B0096

noncomputable section

open LargeMonoidAlgebra

variable {W : Type*} [LinearOrder W] (Gr : SimpleGraph W)

def positiveCone : Set (RightAngledArtinGroup Gr) :=
  {a | ∃ d, HasOrderAtLeast (letterDegree Gr) ((magnusHom Gr a : MagnusSeries Gr) - 1) d ∧
    IsLeadingPositive (component Gr ((magnusHom Gr a : MagnusSeries Gr) - 1) d)}

variable {Gr}

theorem val_magnusHom_inv_sub_one (a : RightAngledArtinGroup Gr) :
    (magnusHom Gr a⁻¹ : MagnusSeries Gr) - 1 = -((magnusHom Gr a : MagnusSeries Gr) - 1) +
      -(((↑(magnusHom Gr a)⁻¹ : MagnusSeries Gr) - 1) *
        ((magnusHom Gr a : MagnusSeries Gr) - 1)) := by
  have h1 : ((↑(magnusHom Gr a)⁻¹ : MagnusSeries Gr) * (magnusHom Gr a : MagnusSeries Gr)) = 1 :=
    Units.inv_mul _
  have h2 : -((magnusHom Gr a : MagnusSeries Gr) - 1) +
      -(((↑(magnusHom Gr a)⁻¹ : MagnusSeries Gr) - 1) * ((magnusHom Gr a : MagnusSeries Gr) - 1)) =
      ↑(magnusHom Gr a)⁻¹ - ↑(magnusHom Gr a)⁻¹ * ↑(magnusHom Gr a) := by
    noncomm_ring
  rw [map_inv, h2, h1]

theorem val_magnusHom_conj_sub_one (a g : RightAngledArtinGroup Gr) :
    (magnusHom Gr (g * a * g⁻¹) : MagnusSeries Gr) - 1 =
      ((magnusHom Gr a : MagnusSeries Gr) - 1) +
        (((magnusHom Gr g : MagnusSeries Gr) - 1) * ((magnusHom Gr a : MagnusSeries Gr) - 1) +
          ((magnusHom Gr a : MagnusSeries Gr) - 1) * ((↑(magnusHom Gr g)⁻¹ : MagnusSeries Gr) - 1) +
          ((magnusHom Gr g : MagnusSeries Gr) - 1) * ((magnusHom Gr a : MagnusSeries Gr) - 1) *
            ((↑(magnusHom Gr g)⁻¹ : MagnusSeries Gr) - 1)) := by
  have h1 : (magnusHom Gr g : MagnusSeries Gr) * ↑(magnusHom Gr g)⁻¹ = 1 := Units.mul_inv _
  have h2 : ((magnusHom Gr a : MagnusSeries Gr) - 1) +
        (((magnusHom Gr g : MagnusSeries Gr) - 1) * ((magnusHom Gr a : MagnusSeries Gr) - 1) +
          ((magnusHom Gr a : MagnusSeries Gr) - 1) * ((↑(magnusHom Gr g)⁻¹ : MagnusSeries Gr) - 1) +
          ((magnusHom Gr g : MagnusSeries Gr) - 1) * ((magnusHom Gr a : MagnusSeries Gr) - 1) *
            ((↑(magnusHom Gr g)⁻¹ : MagnusSeries Gr) - 1)) =
      (magnusHom Gr g : MagnusSeries Gr) * (magnusHom Gr a : MagnusSeries Gr) *
          ↑(magnusHom Gr g)⁻¹ - (magnusHom Gr g : MagnusSeries Gr) * ↑(magnusHom Gr g)⁻¹ := by
    noncomm_ring
  rw [h2, h1, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]

theorem isPositiveCone_positiveCone : IsPositiveCone (positiveCone Gr) where
  mul_mem a ha b hb := by
    obtain ⟨d, hd, hpa⟩ := ha
    obtain ⟨e, he, hpb⟩ := hb
    have hd1 : 1 ≤ d := one_le_of_component_ne_zero (magnusHom_mem a).2.2.1 hpa.ne_zero
    have he1 : 1 ≤ e := one_le_of_component_ne_zero (magnusHom_mem b).2.2.1 hpb.ne_zero
    have hxy : (magnusHom Gr (a * b) : MagnusSeries Gr) - 1 =
        ((magnusHom Gr a : MagnusSeries Gr) - 1) + ((magnusHom Gr b : MagnusSeries Gr) - 1) +
          ((magnusHom Gr a : MagnusSeries Gr) - 1) * ((magnusHom Gr b : MagnusSeries Gr) - 1) := by
      rw [map_mul, Units.val_mul, val_mul_sub_one]
    have hprod := hd.mul (letterDegree_mul Gr) he
    rcases lt_trichotomy d e with hde | rfl | hde
    · refine ⟨d, ?_⟩
      obtain ⟨h1, h2⟩ := lowest_add hd ((he.mono hde).add (hprod.mono (by omega)))
      rw [hxy, add_assoc]
      exact ⟨h1, by rw [h2]; exact hpa⟩
    · refine ⟨d, ?_⟩
      obtain ⟨h1, h2⟩ := lowest_add (hd.add he) (hprod.mono (by omega))
      rw [hxy]
      refine ⟨h1, ?_⟩
      rw [h2, component_add]
      exact hpa.add hpb
    · refine ⟨e, ?_⟩
      obtain ⟨h1, h2⟩ := lowest_add he ((hd.mono hde).add (hprod.mono (by omega)))
      have hc : ((magnusHom Gr a : MagnusSeries Gr) - 1) +
          ((magnusHom Gr b : MagnusSeries Gr) - 1) +
          ((magnusHom Gr a : MagnusSeries Gr) - 1) * ((magnusHom Gr b : MagnusSeries Gr) - 1) =
          ((magnusHom Gr b : MagnusSeries Gr) - 1) + (((magnusHom Gr a : MagnusSeries Gr) - 1) +
          ((magnusHom Gr a : MagnusSeries Gr) - 1) * ((magnusHom Gr b : MagnusSeries Gr) - 1)) := by
        abel
      rw [hxy, hc]
      exact ⟨h1, by rw [h2]; exact hpb⟩
  one_notMem := by
    rintro ⟨d, -, hp⟩
    apply hp.ne_zero
    rw [map_one, Units.val_one, sub_self, component_zero]
  mem_or_inv_mem a ha := by
    obtain ⟨d, hd, hc⟩ := exists_lowest (val_magnusHom_sub_one_ne_zero ha)
    have hlf : IsLocallyFinite Gr ((magnusHom Gr a : MagnusSeries Gr) - 1) :=
      (magnusHom_mem a).1.sub isLocallyFinite_one
    rcases isLeadingPositive_or_neg (hlf.finite_support_component d) hc with h | h
    · exact Or.inl ⟨d, hd, h⟩
    · refine Or.inr ⟨d, ?_⟩
      have hr := (((magnusHom_mem a).2.2.2.mul (letterDegree_mul Gr) hd).neg).mono
        (show d + 1 ≤ 1 + d by omega)
      obtain ⟨h1, h2⟩ := lowest_add hd.neg hr
      rw [val_magnusHom_inv_sub_one]
      refine ⟨h1, ?_⟩
      rw [h2, component_neg]
      exact h
  conj_mem a ha g := by
    obtain ⟨d, hd, hp⟩ := ha
    refine ⟨d, ?_⟩
    have hy := (magnusHom_mem g).2.2.1
    have hy' := (magnusHom_mem g).2.2.2
    have hℓ := letterDegree_mul Gr
    have hr := ((((hy.mul hℓ hd).mono (show d + 1 ≤ 1 + d by omega)).add
      ((hd.mul hℓ hy').mono (le_refl (d + 1)))).add
      (((hy.mul hℓ hd).mul hℓ hy').mono (show d + 1 ≤ 1 + d + 1 by omega)))
    obtain ⟨h1, h2⟩ := lowest_add hd hr
    rw [val_magnusHom_conj_sub_one]
    exact ⟨h1, by rw [h2]; exact hp⟩

theorem units_map_comp_magnusHom_aut (σ : Gr ≃g Gr) :
    (Units.map (pushforwardRingHom (R := ℤ) (submonoidAut_injective σ)).toMonoidHom).comp
      (magnusHom Gr) = (magnusHom Gr).comp (RightAngledArtinGroup.ofIso σ) := by
  refine RightAngledArtinGroup.hom_ext fun w => Units.ext ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, magnusHom_of, RightAngledArtinGroup.ofIso_of,
    magnusHom_of, Units.coe_map]
  change pushforwardRingHom _ (magnusSeriesUnit Gr w : MagnusSeries Gr) =
    (magnusSeriesUnit Gr (σ w) : MagnusSeries Gr)
  rw [val_magnusSeriesUnit, val_magnusSeriesUnit, map_add, map_one, pushforwardRingHom_apply,
    pushforward_single (submonoidAut_injective σ), submonoidAut_letterGenerator]

theorem hasOrderAtLeast_pushforward_aut (σ : Gr ≃g Gr) {f : MagnusSeries Gr} {d : ℕ}
    (hf : HasOrderAtLeast (letterDegree Gr) f d) :
    HasOrderAtLeast (letterDegree Gr) (pushforward (submonoidAut σ) f) d := by
  intro m hm
  by_cases h : ∃ m₀, submonoidAut σ m₀ = m
  · obtain ⟨m₀, rfl⟩ := h
    rw [coeff_pushforward_apply (submonoidAut_injective σ)]
    rw [letterDegree_submonoidAut] at hm
    exact hf m₀ hm
  · push Not at h
    exact coeff_pushforward_of_notMem f h

theorem component_pushforward_aut_apply (σ : Gr ≃g Gr) (f : MagnusSeries Gr) (d : ℕ)
    (m : projectionSubmonoid Gr) :
    component Gr (pushforward (submonoidAut σ) f) d (submonoidAut σ m) = component Gr f d m := by
  simp only [component, letterDegree_submonoidAut,
    coeff_pushforward_apply (submonoidAut_injective σ)]

theorem component_pushforward_aut_of_notMem (σ : Gr ≃g Gr) (f : MagnusSeries Gr) (d : ℕ)
    {m : projectionSubmonoid Gr} (h : ∀ m₀, submonoidAut σ m₀ ≠ m) :
    component Gr (pushforward (submonoidAut σ) f) d m = 0 := by
  simp only [component, coeff_pushforward_of_notMem f h, ite_self]

theorem IsLeadingPositive.pushforward_aut (σ : Gr ≃g Gr) (hσ : StrictMono σ) {f : MagnusSeries Gr}
    {d : ℕ} (h : IsLeadingPositive (component Gr f d)) :
    IsLeadingPositive (component Gr (pushforward (submonoidAut σ) f) d) := by
  obtain ⟨m, hm, hlt⟩ := h
  refine ⟨submonoidAut σ m, by rw [component_pushforward_aut_apply]; exact hm, fun m' hm' => ?_⟩
  by_cases h : ∃ m₀, submonoidAut σ m₀ = m'
  · obtain ⟨m₀, rfl⟩ := h
    rw [component_pushforward_aut_apply]
    exact hlt m₀ ((strictMono_submonoidAut σ hσ).lt_iff_lt.1 hm')
  · push Not at h
    exact component_pushforward_aut_of_notMem σ f d h

theorem ofIso_mem_positiveCone (σ : Gr ≃g Gr) (hσ : StrictMono σ) {a : RightAngledArtinGroup Gr}
    (ha : a ∈ positiveCone Gr) : RightAngledArtinGroup.ofIso σ a ∈ positiveCone Gr := by
  obtain ⟨d, hd, hp⟩ := ha
  have hx : (magnusHom Gr (RightAngledArtinGroup.ofIso σ a) : MagnusSeries Gr) - 1 =
      pushforward (submonoidAut σ) ((magnusHom Gr a : MagnusSeries Gr) - 1) := by
    rw [← MonoidHom.comp_apply (magnusHom Gr) (RightAngledArtinGroup.ofIso σ) a,
      ← units_map_comp_magnusHom_aut, MonoidHom.comp_apply, Units.coe_map]
    change pushforwardRingHom _ _ - 1 = pushforwardRingHom (submonoidAut_injective σ) _
    rw [map_sub, map_one]
  simp only [positiveCone, Set.mem_ofPred_eq]
  rw [hx]
  exact ⟨d, hasOrderAtLeast_pushforward_aut σ hd, hp.pushforward_aut σ hσ⟩

end

end B0171
