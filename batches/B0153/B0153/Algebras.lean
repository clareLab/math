module

public import B0153.Kronecker
public import B0078.Algebras.Main

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

theorem _root_.B0153.controlledWildAlgebrasTestFamilies :
    B0153.Statements.ControlledWildAlgebrasTestFamilies := by
  intro A _ _ E c C hE ι t T P hP U hU
  let L : Fin 3 ⊕ ι ⊕ ι → Test :=
    Sum.elim ![testFL E (E.obj P₀), testFL E (E.obj P₁), testFL E ⇑C]
      (Sum.elim (fun l => testFL E ⇑(T l)) (fun l => testFR E ⇑(T l)))
  obtain ⟨Q, hQP, hQU, hin, hout, htests, hdeg⟩ :=
    B0153.kroneckerAgreeOnTestFamilies (Fin 3 ⊕ ι ⊕ ι) (fun l => (L l).1)
      (fun l => (L l).2) P hP U
      (fun i => ⟨(hU i).1, B0153.mk_sum_lt (hU i).1 (hU i).2⟩)
  set M' := Rep.twist Q M
  set N' := Rep.twist Q N
  have hFL : ∀ {e : ℕ} (S : A → Matrix (Fin e) (Fin e) ℂ) (i : Fin 3 ⊕ ι ⊕ ι),
      L i = testFL E S →
      finrank ℂ (MatRep.Hom S (E.obj M')) =
        finrank ℂ (MatRep.Hom S (E.obj N')) := by
    intro e S i hi
    have h := (htests i).1
    revert h
    rw [hi]
    intro h
    rw [finrank_hom_obj_right, finrank_hom_obj_right]
    exact h
  have hFR : ∀ {e : ℕ} (S : A → Matrix (Fin e) (Fin e) ℂ) (i : Fin 3 ⊕ ι ⊕ ι),
      L i = testFR E S →
      finrank ℂ (MatRep.Hom (E.obj M') S) =
        finrank ℂ (MatRep.Hom (E.obj N') S) := by
    intro e S i hi
    have h := (htests i).2
    revert h
    rw [hi]
    intro h
    rw [finrank_hom_obj_left, finrank_hom_obj_left]
    exact h
  refine ⟨Q, objAlg E M', objAlg E N', hQP, hQU, objAlg_coe E M', objAlg_coe E N',
    fun S => ?_, fun S => ?_, fun l => ?_, fun k hk {z} Z hZ => ?_⟩
  · rw [objAlg_coe, objAlg_coe, finrank_hom_obj_right, finrank_hom_obj_right]
    exact hin _
  · rw [objAlg_coe, objAlg_coe, finrank_hom_obj_left, finrank_hom_obj_left]
    exact hout _
  · rw [objAlg_coe, objAlg_coe]
    exact ⟨hFL _ (Sum.inr (Sum.inl l)) rfl, hFR _ (Sum.inr (Sum.inr l)) rfl⟩
  · rw [objAlg_coe, objAlg_coe] at hZ
    let pr := homData E ⇑C
    have h₀ := hFL (E.obj P₀) (Sum.inl 0) rfl
    have h₁ := hFL (E.obj P₁) (Sum.inl 1) rfl
    have hC := hFL ⇑C (Sum.inl 2) rfl
    rw [hom_eq_AHom, hom_eq_AHom] at h₀ h₁ hC
    let eM := (isoSum pr (MatRep.copies k (E.obj M')) ⇑Z).trans
      (((isoCopies pr (E.obj M') k).trans ((isoGF M' hE).symm.copiesCongr k)).sumCongr
        (KMod.Iso.refl (pr.G ⇑Z)))
    let eN := (isoSum pr (MatRep.copies k (E.obj N')) ⇑Z).trans
      (((isoCopies pr (E.obj N') k).trans ((isoGF N' hE).symm.copiesCongr k)).sumCongr
        (KMod.Iso.refl (pr.G ⇑Z)))
    have hD := degK_of_degenerates pr _ _ hZ
      (by simp only [finrank_hom_sum_right, finrank_hom_copies_right]; rw [h₀])
      (by simp only [finrank_hom_sum_right, finrank_hom_copies_right]; rw [h₁])
      (by simp only [finrank_hom_sum_right, finrank_hom_copies_right]; rw [hC])
      (by
        show finrank ℂ (pr.G _).V₀ = finrank ℂ (pr.G _).V₀
        rw [eM.e₀.finrank_eq, eN.e₀.finrank_eq]
        show finrank ℂ (_ × _) = finrank ℂ (_ × _)
        rw [finrank_prod, finrank_prod, (finrank_copies _ k).1, (finrank_copies _ k).1])
      (by
        show finrank ℂ (pr.G _).V₁ = finrank ℂ (pr.G _).V₁
        rw [eM.e₁.finrank_eq, eN.e₁.finrank_eq]
        show finrank ℂ (_ × _) = finrank ℂ (_ × _)
        rw [finrank_prod, finrank_prod, (finrank_copies _ k).2, (finrank_copies _ k).2])
    have hD' := hD.congr eM eN
    let Zr := KMod.std (pr.G ⇑Z)
    have hrep := hD'.toRep ((B0078.Rep.copies k M').sum Zr)
      ((B0078.Rep.copies k N').sum Zr)
      ((Rep.isoSum _ _).trans ((Rep.isoCopies M' k).sumCongr (KMod.isoRealize _ _ _)))
      ((Rep.isoSum _ _).trans ((Rep.isoCopies N' k).sumCongr (KMod.isoRealize _ _ _)))
    exact hdeg k hk Zr hrep

theorem _root_.B0153.controlledWildAlgebrasCountableTests :
    B0153.ControlledWildAlgebrasCountableTests := by
  intro A _ _ _ E c C hE t T
  obtain ⟨Q, X, Y, hQP, -, h⟩ := B0153.controlledWildAlgebrasTestFamilies A E C
    hE ℕ t T (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp) (fun _ => Set.univ)
    (fun _ => B0153.univ_infinite_and_lt_of_countable)
  exact ⟨Q, X, Y, fun i j hij => by rw [hQP i j hij]; simp, h⟩

theorem _root_.B0153.controlledWildAlgebrasFiniteTestsNaturalEntries :
    B0153.ControlledWildAlgebrasFiniteTestsNaturalEntries := by
  intro A _ _ _ E c C hE m t T
  obtain ⟨Q, X, Y, hQP, hQU, h⟩ := B0153.controlledWildAlgebrasTestFamilies A E
    C hE (Fin m) t T (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp)
    (fun _ => Set.range (Nat.cast : ℕ → ℂ))
    (fun _ => B0153.infinite_and_lt_of_finite
      (Set.infinite_range_of_injective Nat.cast_injective))
  choose q hq using hQU
  let Qn : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => if i = j then q i else 1
  have hmap : Qn.map (Nat.cast : ℕ → ℂ) = Q := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Qn, hq]
    · simp [Qn, hij, hQP i j hij]
  refine ⟨Qn, X, Y, fun i j hij => by simp [Qn, hij], ?_⟩
  rw [hmap]
  exact h

end

end B0078.Algebras
