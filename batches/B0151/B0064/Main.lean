module

public import B0064.Induction.Detection
public import B0064.Analysis.Eigenvector
public import B0064.Analysis.FiniteQuotient
public import B0040.Main.BS

@[expose] public section

namespace B0064

open B0040

theorem reduction_every_modulus : Statements.ReductionEveryModulus := by
  intro m hm P w
  have hD := detects_reduceLin hm P w
  have hcan := LinList.isSol_intSys (reduceLin m P w)
  have hJm := IntSys.pow_J m (reduceLin m P w).denseA (reduceLin m P w).denseB
  have i1 : P.word w = 1 →
      IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB = 1 := fun hw =>
    hD.trivial hw _ _ _ hcan
  have i2 : P.word w ≠ 1 →
      orderOf (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) = m := by
    intro hw
    obtain ⟨A, _, _, _, X, hX⟩ := hD.algebra hw
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hJm) ?_
    have := orderOf_map_dvd (LinList.lift hX)
      (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB)
    rwa [LinList.lift_J, orderOf_scalarUnit (by omega)] at this
  have i3 : NontrivialInFiniteQuotient (P.word w) → ∃ (F : Type) (_ : Group F) (_ : Finite F)
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →* F),
        orderOf (φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB)) = m := by
    intro hs
    obtain ⟨A, _, _, _, _, X, hX⟩ := hD.finiteAlgebra hs
    obtain ⟨d, g, hg⟩ := exists_units_injective A
    refine exists_finite_orderOf (by omega) hJm (g.comp (LinList.lift hX)) ?_
    rw [MonoidHom.comp_apply, LinList.lift_J, orderOf_injective g hg,
      orderOf_scalarUnit (by omega)]
  have i5 : ¬ NontrivialInFiniteQuotient (P.word w) → ∀ (F : Type) [Group F] [Finite F]
      (φ : IntSys.Γ m (reduceLin m P w).denseA (reduceLin m P w).denseB →* F),
        φ (IntSys.J m (reduceLin m P w).denseA (reduceLin m P w).denseB) = 1 :=
    fun hs F _ _ φ => hD.finite hs F _ _ (hcan.map φ)
  refine ⟨i1, i2, i3, fun hs => ?_, i5, fun hs d φ => ?_, ⟨fun h hw => ?_, fun hw => ?_⟩,
    ⟨fun h => ?_, fun hs => ?_⟩⟩
  · obtain ⟨F, _, _, χ, hχ⟩ := i3 hs
    exact exists_unitary_orderOf χ hχ
  · by_contra h
    obtain ⟨F, _, _, ψ, hψ⟩ := malcev_unitary φ h
    exact hψ (i5 hs F ψ)
  · have := lin_orderOf_J (by omega) (reduceLin m P w) h
    rw [i1 hw, orderOf_one] at this
    omega
  · exact (LinList.opSol_of_isSol (by omega) (reduceLin m P w) hcan (i2 hw)).1
  · by_contra hs
    obtain ⟨F, _, _, φ, hφ⟩ :=
      LinList.nontrivialInFiniteQuotient_J_of_hasFinOpSol hm (reduceLin m P w) h
    exact hφ (i5 hs F φ)
  · obtain ⟨F, _, hF, χ, hχ⟩ := i3 hs
    exact (LinList.opSol_of_isSol (by omega) (reduceLin m P w) (hcan.map χ) hχ).2 hF

theorem separating_systems_every_modulus : Statements.SeparatingSystemsEveryModulus := by
  have main : ∀ m : ℕ, 2 ≤ m →
      orderOf (IntSys.J m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB) = m ∧
      ∀ (d : ℕ) (φ : IntSys.Γ m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB →*
          Matrix.unitaryGroup (Fin d) ℂ),
        φ (IntSys.J m (reduceLin m bs bsWord).denseA (reduceLin m bs bsWord).denseB) = 1 :=
    fun m hm => ⟨(reduction_every_modulus m hm bs bsWord).2.1 bs_word_ne_one,
      (reduction_every_modulus m hm bs bsWord).2.2.2.2.2.1 bs_not_survives⟩
  exact ⟨fun m hm => ⟨_, _, _, _, main m hm⟩, main⟩

end B0064
