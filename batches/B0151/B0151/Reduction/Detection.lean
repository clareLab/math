module

public import B0151.Reduction.LinearCode
public import B0064.Main

@[expose] public section

namespace B0151

open B0040 B0064

variable {m : ℕ} {L L' : B0040.LinList m}

theorem isSol_of_rename (e : L.V ≃ L'.V) (h : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c')
    {H : Type*} [Group H] {X : L.V → H} {j : H}
    (hX : B0064.LinList.IsSol L X j) :
    B0064.LinList.IsSol L' (fun v => X (e.symm v)) j where
  pow_X _ := hX.pow_X _
  pow_j := hX.pow_j
  comm_j _ := hX.comm_j _
  holds c' hc' := by
    obtain ⟨c, hc, rfl⟩ := h c' hc'
    rw [LinCons.holds_map]
    simpa using hX.holds c hc

theorem rename_symm (e : L.V ≃ L'.V) (h₁ : ∀ c ∈ L.cons, c.map e ∈ L'.cons) :
    ∀ c ∈ L.cons, ∃ c' ∈ L'.cons, c'.map e.symm = c := fun c hc =>
  ⟨c.map e, h₁ c hc, by
    rw [LinCons.map_map]
    simp only [Equiv.symm_apply_apply]
    exact LinCons.map_id' c⟩

theorem detects_of_rename {P : FinPres} {w : Word P.n} (e : L.V ≃ L'.V)
    (h₁ : ∀ c ∈ L.cons, c.map e ∈ L'.cons) (h₂ : ∀ c' ∈ L'.cons, ∃ c ∈ L.cons, c.map e = c')
    (hD : Detects P w m (B0064.LinList.IsSol L)) : Detects P w m (B0064.LinList.IsSol L') where
  trivial hw H _ Y j hY := by
    have := isSol_of_rename e.symm (rename_symm e h₁) hY
    exact hD.trivial hw H _ j this
  finite hw H _ _ Y j hY := by
    have := isSol_of_rename e.symm (rename_symm e h₁) hY
    exact hD.finite hw H _ j this
  algebra hw := by
    obtain ⟨A, _, _, _, X, hX⟩ := hD.algebra hw
    exact ⟨A, inferInstance, inferInstance, inferInstance, _, isSol_of_rename e h₂ hX⟩
  finiteAlgebra hw := by
    obtain ⟨A, _, _, _, _, X, hX⟩ := hD.finiteAlgebra hw
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, _,
      isSol_of_rename e h₂ hX⟩

theorem hasOpSol_iff_of_detects {P : FinPres} {w : Word P.n} (hm : 2 ≤ m) (L : B0040.LinList m)
    (hD : Detects P w m (B0064.LinList.IsSol L)) :
    (L.HasOpSol ↔ P.word w ≠ 1) ∧ (L.HasFinOpSol ↔ NontrivialInFiniteQuotient (P.word w)) := by
  have hcan := B0064.LinList.isSol_intSys L
  have hJm := IntSys.pow_J m L.denseA L.denseB
  have i1 : P.word w = 1 → IntSys.J m L.denseA L.denseB = 1 := fun hw =>
    hD.trivial hw _ _ _ hcan
  have i2 : P.word w ≠ 1 → orderOf (IntSys.J m L.denseA L.denseB) = m := by
    intro hw
    obtain ⟨A, _, _, _, X, hX⟩ := hD.algebra hw
    let f := B0064.LinList.lift hX
    have hfJ := B0064.LinList.lift_J hX
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hJm) ?_
    have := orderOf_map_dvd f (IntSys.J m L.denseA L.denseB)
    rwa [hfJ, orderOf_scalarUnit (by omega)] at this
  have i3 : NontrivialInFiniteQuotient (P.word w) → ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (φ : IntSys.Γ m L.denseA L.denseB →* F), orderOf (φ (IntSys.J m L.denseA L.denseB)) = m := by
    intro hs
    obtain ⟨A, _, _, _, _, X, hX⟩ := hD.finiteAlgebra hs
    let f := B0064.LinList.lift hX
    have hfJ := B0064.LinList.lift_J hX
    obtain ⟨d, g, hg⟩ := exists_units_injective A
    refine exists_finite_orderOf (by omega) hJm (g.comp f) ?_
    rw [MonoidHom.comp_apply, hfJ, orderOf_injective g hg, orderOf_scalarUnit (by omega)]
  have i5 : ¬ NontrivialInFiniteQuotient (P.word w) → ∀ (F : Type) [Group F] [Finite F]
      (φ : IntSys.Γ m L.denseA L.denseB →* F), φ (IntSys.J m L.denseA L.denseB) = 1 :=
    fun hs F _ _ φ => hD.finite hs F _ _ (hcan.map φ)
  refine ⟨⟨fun h hw => ?_, fun hw => ?_⟩, ⟨fun h => ?_, fun hs => ?_⟩⟩
  · have := lin_orderOf_J (by omega) L h
    rw [i1 hw, orderOf_one] at this
    omega
  · exact (B0064.LinList.opSol_of_isSol (by omega) L hcan (i2 hw)).1
  · by_contra hs
    obtain ⟨F, _, _, φ, hφ⟩ :=
      B0064.LinList.nontrivialInFiniteQuotient_J_of_hasFinOpSol hm L h
    exact hφ (i5 hs F φ)
  · obtain ⟨F, _, hF, χ, hχ⟩ := i3 hs
    exact (B0064.LinList.opSol_of_isSol (by omega) L (hcan.map χ)
      hχ).2 hF

end B0151
