module

public import B0176.Valuation.ResidueGenerators

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w z

variable {K : Type u} [Field K] {X : Type w} {W : Subring K} {k : Type z} [Field k]
  {ψ : W →+* k} {m r l : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem mulVec_mem_residueTail (hψ : Function.Surjective ψ) {U : Mat (Series k X) m l}
    (hU : ∀ j, (fun i => U i j) ∈ residueImage W ψ P 0)
    {f : Fin l → Series k X} (hf : coeffVec f [] = 0) : U *ᵥ f ∈ residueTail W ψ P := by
  refine ⟨sum_mem_residueImage hψ Finset.univ hU f, ?_, fun x => ?_⟩
  · rw [coeffVec_mulVec_nil, hf, Matrix.mulVec_zero]
  · rw [rightQuotient_mulVec_of_nil U hf]
    exact sum_mem_residueImage hψ Finset.univ hU _

theorem injective_of_independentModuloTail (hψ : Function.Surjective ψ)
    {U : Mat (Series k X) m l} (hU : ∀ j, (fun i => U i j) ∈ residueImage W ψ P 0)
    (hi : IndependentModuloTail W ψ P (fun j i => U i j)) :
    ∀ f, U *ᵥ f = 0 → f = 0 := by
  have hc : ∀ f, U *ᵥ f = 0 → coeffVec f [] = 0 := by
    intro f hf
    let d : Fin l → Series k X := fun j => C ((f j).coeff [])
    have h0 : coeffVec (d - f) [] = 0 := by
      funext i
      simp [coeffVec, d, coeff_C]
    have ht := mulVec_mem_residueTail hψ hU h0
    rw [Matrix.mulVec_sub, hf, sub_zero] at ht
    exact hi _ ht
  have hall : ∀ (w : List X) f, U *ᵥ f = 0 → coeffVec f w = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact hc
    | append_singleton w x ih =>
      intro f hf
      exact ih _ (rightQuotient_eq_zero_of_mulVec x hf (hc f hf))
  intro f hf
  funext j
  ext w
  exact congrFun (hall w f hf) j

theorem exists_coeffs_for_residueTail (hVW : ∀ x : K, 0 ≤ v x → x ∈ W)
    (hψ : Function.Surjective ψ) (P : Mat (Series K X) m r) :
    ∃ F : Finset (List X), ∀ h ∈ residueImage W ψ P 0,
      (∀ w ∈ F, coeffVec h w = 0) → h ∈ residueTail W ψ P := by
  obtain ⟨l, U, -, hU, hi, hgen⟩ := exists_residue_generators hVW hψ P
  obtain ⟨F, hF⟩ := detectsConstants_of_injective U
    (injective_of_independentModuloTail hψ hU hi)
  refine ⟨F, fun h hh hz => ?_⟩
  obtain ⟨f, rfl⟩ := hgen h hh
  exact mulVec_mem_residueTail hψ hU (hF f hz)

theorem exists_lift_of_mem_residueTail {h : Fin m → Series k X} (hh : h ∈ residueTail W ψ P) :
    ∃ y ∈ preimageAt W P 0, coeffVec y [] = 0 ∧ residueVec W ψ (P *ᵥ y) = h := by
  have hex : ∀ x, ∃ y ∈ preimageAt W P 0,
      residueVec W ψ (P *ᵥ y) = fun i => rightQuotient x (h i) := hh.2.2
  choose y hy he using hex
  let z : Fin r → Series K X := fun j => ofRightQuotients (fun x => y x j)
  have hz : coeffVec z [] = 0 := rfl
  have hz0 : coeffVec (P *ᵥ z) [] = 0 := by rw [coeffVec_mulVec_nil, hz, Matrix.mulVec_zero]
  have hq : ∀ x, (fun i => rightQuotient x ((P *ᵥ z) i)) = P *ᵥ y x := by
    intro x
    rw [rightQuotient_mulVec_of_nil P hz]
    simp [z, rightQuotient_ofRightQuotients]
  refine ⟨z, ⟨fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, hz, ?_⟩
  · apply isIntegralIn_of_rightQuotient
    · rw [show ((P *ᵥ z) i).coeff [] = 0 from congrFun hz0 i]
      exact W.zero_mem
    · intro x
      rw [congrFun (hq x) i]
      exact (hy x).1 i
  · funext i
    refine ext_rightQuotient ?_ (fun x => ?_)
    · change residue W ψ (((P *ᵥ z) i).coeff []) = (h i).coeff []
      rw [show ((P *ᵥ z) i).coeff [] = 0 from congrFun hz0 i, residue_zero]
      exact (congrFun hh.2.1 i).symm
    · change rightQuotient x (residueSeries W ψ ((P *ᵥ z) i)) = _
      rw [rightQuotient_residueSeries, congrFun (hq x) i]
      exact congrFun (he x) i

end B0176.Series
