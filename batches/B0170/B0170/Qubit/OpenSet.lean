module

public import B0170.Closure.Separation
public import B0170.Qubit.EntropyProperties
public import B0170.Qubit.Groupings
public import B0170.Transfer.Bulk

@[expose] public section

namespace B0170

open B0047

theorem isSymTable_bulkBase4 {κ : Type} [Fintype κ] [DecidableEq κ] (place : κ → Site5)
    (ψ : (κ → Fin 2) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : IsSymTable (bulkBase4 place ψ) := by
  refine ⟨?_, fun U => ?_⟩
  · have e : (Finset.univ.filter fun r => place r ∈ (∅ : Finset Site5)) = ∅ := by
      ext r
      simp
    rw [bulkBase4, e, entropy_empty, hψ, Real.negMulLog_one, zero_div]
  · have e : (Finset.univ.filter fun r => place r ∈ Uᶜ) =
        (Finset.univ.filter fun r => place r ∈ U)ᶜ := by
      ext r
      simp
    rw [bulkBase4, bulkBase4, e, entropy_compl]

theorem isSymTable_grouped {h : Finset Site5 → ℝ} (hh : IsSymTable h) (φ : Site5 → Party5) :
    IsSymTable (grouped h φ) := by
  refine ⟨?_, fun S => ?_⟩
  · have e : (Finset.univ.filter fun v => φ v ∈ (∅ : Finset Party5)) = ∅ := by
      ext v
      simp
    rw [grouped, e, hh.1]
  · have e : (Finset.univ.filter fun v => φ v ∈ Sᶜ) = (Finset.univ.filter fun v => φ v ∈ S)ᶜ := by
      ext v
      simp
    rw [grouped, grouped, e, hh.2]

theorem mergeMap_surjective :
    ∀ x y : Site5, x.idx < y.idx → ∀ k : Fin 6, ∃ v, mergeMap x y v = k := by
  decide +kernel

theorem exists_surjective_factor (φ : Site5 → Party5) :
    ∃ φ' : Site5 → Party5, Function.Surjective φ' ∧ ∃ ρ : Party5 → Party5, ∀ v, φ v = ρ (φ' v) := by
  have key : ∀ x y : Site5, x.idx < y.idx → φ x = φ y →
      ∃ φ' : Site5 → Party5, Function.Surjective φ' ∧
        ∃ ρ : Party5 → Party5, ∀ v, φ v = ρ (φ' v) := by
    intro x y hlt he
    refine ⟨fun v => partyIndex.symm (mergeMap x y v), fun p => ?_,
      fun p => φ (mergeRep y (partyIndex p)), fun v => ?_⟩
    · obtain ⟨v, hv⟩ := mergeMap_surjective x y hlt (partyIndex p)
      exact ⟨v, by simp [hv]⟩
    · simp only [Equiv.apply_symm_apply]
      rw [mergeRep_mergeMap x y v hlt]
      split_ifs with hv
      · rw [hv, he]
      · rfl
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide)
  rcases lt_trichotomy x.idx y.idx with h | h | h
  · exact key x y h he
  · exact absurd (Site5.idx_injective h) hxy
  · exact key y x h he.symm

theorem abs_minGeneralizedEntropy_sub_le {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (w : V ⊕ L → V ⊕ L → ℝ) (h₁ h₂ : Finset V → ℝ) (c : ℝ)
    (hc : ∀ W, |h₁ W - h₂ W| ≤ c) (S : Finset L) :
    |minGeneralizedEntropy w h₁ S - minGeneralizedEntropy w h₂ S| ≤ c := by
  obtain ⟨W₁, hW₁⟩ := exists_minGeneralizedEntropy_eq w h₁ S
  obtain ⟨W₂, hW₂⟩ := exists_minGeneralizedEntropy_eq w h₂ S
  have a := minGeneralizedEntropy_le w h₁ S W₂
  have b := minGeneralizedEntropy_le w h₂ S W₁
  have c1 := abs_le.mp (hc W₁)
  have c2 := abs_le.mp (hc W₂)
  rw [abs_le]
  constructor <;> linarith

theorem robust_five_party_violation :
    (∑ x, ‖productState x‖ ^ 2 = 1) ∧
      ineq5Left (minGeneralizedEntropy (starWeight 6400 16)
        (bulkBase4 productPlace productState)) = 31936 ∧
      ineq5Right (minGeneralizedEntropy (starWeight 6400 16)
        (bulkBase4 productPlace productState)) = 31938 ∧
      ∃ ε > 0, ∀ ψ' : (ProductRegister → Fin 2) → ℂ, ∑ x, ‖ψ' x‖ ^ 2 = 1 →
        (∀ x, ‖ψ' x - productState x‖ < ε) →
        (∀ φ : Site5 → Party5,
          SatisfiesHolographicEntropyInequalities (grouped (bulkBase4 productPlace ψ') φ)) ∧
        (∀ φ : Site5 → Party5, Function.Surjective φ → ∀ t : Finset Party5 → ℝ, IsSymTable t →
          (∀ S, |t S - grouped (bulkBase4 productPlace ψ') φ S| ≤ 1 / 224) →
          SatisfiesHolographicEntropyInequalities t) ∧
        ineq5Left (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace ψ')) +
            431 / 224 ≤
          ineq5Right (minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace ψ')) := by
  refine ⟨sum_norm_sq_productState, ineq5Left_boundary_productState,
    ineq5Right_boundary_productState, ?_⟩
  have hcont : ∀ U : Finset Site5,
      ContinuousAt (fun ψ => bulkBase4 productPlace ψ U) productState :=
    fun U => (continuousAt_entropy _ productState
      (by rw [sum_norm_sq_productState]; norm_num)).div_const _
  have hev : ∀ᶠ ψ in nhds productState, ∀ U : Finset Site5,
      dist (bulkBase4 productPlace ψ U) (bulkBase4 productPlace productState U) < 1 / 224 :=
    Filter.eventually_all.mpr fun U => Metric.tendsto_nhds.mp (hcont U) _ (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun ψ' hn hclose => ?_⟩
  have hd : dist ψ' productState < ε :=
    (dist_pi_lt_iff hε).mpr fun x => by rw [dist_eq_norm]; exact hclose x
  have hU : ∀ U, |bulkBase4 productPlace ψ' U - bulkBase4 productPlace productState U| ≤
      1 / 224 := fun U => by
    have := hball hd U
    rw [Real.dist_eq] at this
    exact this.le
  have hsym := isSymTable_bulkBase4 productPlace ψ' hn
  refine ⟨fun φ => ?_, fun φ hφ t ht hb => ?_, ?_⟩
  · obtain ⟨φ', hφ', ρ, hρ⟩ := exists_surjective_factor φ
    have hs : SatisfiesHolographicEntropyInequalities (grouped (bulkBase4 productPlace ψ') φ') :=
      satisfies_of_near_product φ' hφ' _ (isSymTable_grouped hsym φ') fun S =>
        (hU _).trans (by norm_num)
    have e : grouped (bulkBase4 productPlace ψ') φ = fun S =>
        grouped (bulkBase4 productPlace ψ') φ' (Finset.univ.filter fun a => ρ a ∈ S) := by
      funext S
      have e' : (Finset.univ.filter fun v => φ v ∈ S) =
          Finset.univ.filter fun v => φ' v ∈ Finset.univ.filter fun a => ρ a ∈ S := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρ]
      unfold grouped
      rw [e']
    rw [e]
    exact SatisfiesHolographicEntropyInequalities.pullback hs ρ
  · refine satisfies_of_near_product φ hφ t ht fun S => ?_
    have a := abs_le.mp (hb S)
    have b := abs_le.mp (hU (Finset.univ.filter fun v => φ v ∈ S))
    unfold grouped at a ⊢
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have hL : ∀ S, |minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace ψ') S -
        minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace productState) S| ≤
        1 / 224 :=
      abs_minGeneralizedEntropy_sub_le _ _ _ _ hU
    have h1 := ineq5Left_boundary_productState
    have h2 := ineq5Right_boundary_productState
    simp only [ineq5Left, ineq5Right] at h1 h2 ⊢
    have l1 := abs_le.mp (hL {.A, .B, .C})
    have l2 := abs_le.mp (hL {.A, .B, .D})
    have l3 := abs_le.mp (hL {.A, .B, .E})
    have l4 := abs_le.mp (hL {.A, .C, .D})
    have l5 := abs_le.mp (hL {.A, .D, .E})
    have l6 := abs_le.mp (hL {.B, .C, .E})
    have l7 := abs_le.mp (hL {.B, .D, .E})
    have r1 := abs_le.mp (hL {.A, .B})
    have r2 := abs_le.mp (hL {.A, .C})
    have r3 := abs_le.mp (hL {.A, .D})
    have r4 := abs_le.mp (hL {.B, .C})
    have r5 := abs_le.mp (hL {.B, .E})
    have r6 := abs_le.mp (hL {.D, .E})
    have r7 := abs_le.mp (hL {.A, .B, .C, .D})
    have r8 := abs_le.mp (hL {.A, .B, .C, .E})
    have r9 := abs_le.mp (hL {.A, .B, .D, .E})
    linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2, l5.1, l5.2, l6.1, l6.2, l7.1, l7.2,
      r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, r7.1, r7.2, r8.1,
      r8.2, r9.1, r9.2]

end B0170
