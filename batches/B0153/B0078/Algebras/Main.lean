module

public import B0078.Algebras.Adjoint
public import B0078.Algebras.Degeneration
public import B0078.Algebras.Inverse
public import B0078.Algebras.Sums
public import B0078.Twist.Main

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {A : Type*} [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {d₀ d₁ e : ℕ}

lemma finrank_hom_obj_right (S : A → Matrix (Fin e) (Fin e) ℂ) (U : Rep ℂ d₀ d₁) :
    finrank ℂ (MatRep.Hom S (E.obj U)) =
      finrank ℂ (B0078.Rep.Hom ((tri E).FL S) U) := by
  rw [hom_eq_AHom, obj_eq, (homReindexRight S ((tri E).blk U) _).finrank_eq,
    (tri E).finrank_hom_blk_right]

lemma finrank_hom_obj_left (S : A → Matrix (Fin e) (Fin e) ℂ) (U : Rep ℂ d₀ d₁) :
    finrank ℂ (MatRep.Hom (E.obj U) S) =
      finrank ℂ (B0078.Rep.Hom U (KMod.std ((tri E).FR S))) := by
  rw [hom_eq_AHom, obj_eq, (homReindexLeft ((tri E).blk U) S _).finrank_eq,
    (tri E).finrank_hom_blk_left]

lemma finrank_copies (V : KMod) : ∀ k, finrank ℂ (KMod.copies k V).V₀ = k * finrank ℂ V.V₀ ∧
    finrank ℂ (KMod.copies k V).V₁ = k * finrank ℂ V.V₁
  | 0 => ⟨by show finrank ℂ (Fin 0 → ℂ) = 0 * _; simp,
      by show finrank ℂ (Fin 0 → ℂ) = 0 * _; simp⟩
  | k + 1 => by
    obtain ⟨h₀, h₁⟩ := finrank_copies V k
    refine ⟨?_, ?_⟩
    · show finrank ℂ ((KMod.copies k V).V₀ × V.V₀) = _
      rw [finrank_prod, h₀]; ring
    · show finrank ℂ ((KMod.copies k V).V₁ × V.V₁) = _
      rw [finrank_prod, h₁]; ring

abbrev Test := Σ d : ℕ × ℕ, Rep ℂ d.1 d.2

def testFL (S : A → Matrix (Fin e) (Fin e) ℂ) : Test := ⟨(_, _), (tri E).FL S⟩

def testFR (S : A → Matrix (Fin e) (Fin e) ℂ) : Test := ⟨(_, _), KMod.std ((tri E).FR S)⟩

theorem controlledWildAlgebras : Statements.ControlledWildAlgebras := by
  intro A _ _ _ E c C hE m t T
  let L : Fin (m + m + 3) → Test := Fin.append (Fin.append (fun l => testFL E ⇑(T l))
    (fun l => testFR E ⇑(T l))) ![testFL E (E.obj P₀), testFL E (E.obj P₁), testFL E ⇑C]
  obtain ⟨Q, hQ, hin, hout, htests, hdeg⟩ :=
    kroneckerAgreeOnFiniteTests (m + m + 3) (fun l => (L l).1) (fun l => (L l).2)
  set M' := Rep.twist Q M
  set N' := Rep.twist Q N
  have hFL : ∀ {e : ℕ} (S : A → Matrix (Fin e) (Fin e) ℂ) (i : Fin (m + m + 3)),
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
  have hFR : ∀ {e : ℕ} (S : A → Matrix (Fin e) (Fin e) ℂ) (i : Fin (m + m + 3)),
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
  refine ⟨Q, objAlg E M', objAlg E N', hQ, objAlg_coe E M', objAlg_coe E N', fun S => ?_,
    fun S => ?_, fun l => ?_, fun k hk {z} Z hZ => ?_⟩
  · rw [objAlg_coe, objAlg_coe, finrank_hom_obj_right, finrank_hom_obj_right]
    exact hin _
  · rw [objAlg_coe, objAlg_coe, finrank_hom_obj_left, finrank_hom_obj_left]
    exact hout _
  · rw [objAlg_coe, objAlg_coe]
    refine ⟨hFL _ (Fin.castAdd 3 (Fin.castAdd m l)) ?_, hFR _ (Fin.castAdd 3 (Fin.natAdd m l)) ?_⟩
    · simp only [L]; rw [Fin.append_left, Fin.append_left]
    · simp only [L]; rw [Fin.append_left, Fin.append_right]
  · rw [objAlg_coe, objAlg_coe] at hZ
    let pr := homData E ⇑C
    have h₀ := hFL (E.obj P₀) (Fin.natAdd (m + m) 0) (by simp only [L]; rw [Fin.append_right]; rfl)
    have h₁ := hFL (E.obj P₁) (Fin.natAdd (m + m) 1) (by simp only [L]; rw [Fin.append_right]; rfl)
    have hC := hFL ⇑C (Fin.natAdd (m + m) 2) (by simp only [L]; rw [Fin.append_right]; rfl)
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

end

end B0078.Algebras
