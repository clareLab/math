module

public import B0078.Algebras.Transfer

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078.Algebras

noncomputable section

variable {A : Type*} {n : ℕ} (pr : HomData A)

namespace TData

variable {pr} {x₀ : Crd A n → ℂ} (T : TData pr x₀)

lemma eval_aeval_transferPoly (x : Crd A n → ℂ) (f : MvPolynomial (Rep.Coord T.FQ₀.w T.FQ₁.w) ℂ) :
    eval x (aeval T.transferPoly f) = eval (Rep.flat (T.transferRep x)) f := by
  have h1 : (aeval x).comp (aeval T.transferPoly) = aeval (Rep.flat (T.transferRep x)) := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    exact T.eval_transferPoly x i
  exact congrArg (fun φ => φ f) h1

lemma generic_of (σ₀ σ : A → Matrix (Fin n) (Fin n) ℂ) (hx : x₀ = MatRep.flat σ₀)
    (hh : eval (MatRep.flat σ) T.htot ≠ 0)
    (h₀ : finrank ℂ (AHom pr.B₀ σ) = finrank ℂ (AHom pr.B₀ σ₀))
    (h₁ : finrank ℂ (AHom pr.B₁ σ) = finrank ℂ (AHom pr.B₁ σ₀))
    (hC : finrank ℂ (AHom pr.C σ) = finrank ℂ (AHom pr.C σ₀))
    (hG₀ : finrank ℂ (pr.Gv pr.B₀ σ) = finrank ℂ (pr.Gv pr.B₀ σ₀))
    (hG₁ : finrank ℂ (pr.Gv pr.B₁ σ) = finrank ℂ (pr.Gv pr.B₁ σ₀)) : T.Generic σ := by
  subst hx
  simp only [htot, map_mul, mul_ne_zero_iff] at hh
  obtain ⟨⟨⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩, a₅⟩, a₆⟩ := hh
  have wW₀ : T.D₀.GenericW σ := ⟨a₁, by
    rw [finrank_kerAt_homL, h₀, ← finrank_kerAt_homL, T.D₀.FW.hw]⟩
  have wW₁ : T.D₁.GenericW σ := ⟨a₂, by
    rw [finrank_kerAt_homL, h₁, ← finrank_kerAt_homL, T.D₁.FW.hw]⟩
  have wH₀ : T.D₀.GenericH σ := ⟨a₃, by
    rw [finrank_kerAt_homL, hC, ← finrank_kerAt_homL, T.D₀.FH.hw]⟩
  have wH₁ : T.D₁.GenericH σ := ⟨a₄, by
    rw [finrank_kerAt_homL, hC, ← finrank_kerAt_homL, T.D₁.FH.hw]⟩
  have gW₀ : T.D₀.GenericW σ₀ := ⟨T.D₀.FW.h₀, T.D₀.FW.hw⟩
  have gW₁ : T.D₁.GenericW σ₀ := ⟨T.D₁.FW.h₀, T.D₁.FW.hw⟩
  have gH₀ : T.D₀.GenericH σ₀ := ⟨T.D₀.FH.h₀, T.D₀.FH.hw⟩
  have gH₁ : T.D₁.GenericH σ₀ := ⟨T.D₁.FH.h₀, T.D₁.FH.hw⟩
  refine ⟨wW₀, wW₁, wH₀, wH₁, ⟨a₅, ?_⟩, ⟨a₆, ?_⟩⟩
  · rw [T.D₀.finrank_kerAt_Lq_eq wW₀ wH₀, hG₀, ← T.D₀.finrank_kerAt_Lq_eq gW₀ gH₀, T.FQ₀.hw]
  · rw [T.D₁.finrank_kerAt_Lq_eq wW₁ wH₁, hG₁, ← T.D₁.finrank_kerAt_Lq_eq gW₁ gH₁, T.FQ₁.hw]

lemma generic_base (σ₀ : A → Matrix (Fin n) (Fin n) ℂ) (hx : x₀ = MatRep.flat σ₀) :
    T.Generic σ₀ := by
  refine T.generic_of σ₀ σ₀ hx ?_ rfl rfl rfl rfl rfl
  subst hx
  simp only [htot, map_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero T.D₀.FW.h₀ T.D₁.FW.h₀)
    T.D₀.FH.h₀) T.D₁.FH.h₀) T.FQ₀.h₀) T.FQ₁.h₀

end TData

theorem degK_of_degenerates (ρ σ₀ : A → Matrix (Fin n) (Fin n) ℂ)
    (h : MatRep.Degenerates ρ σ₀)
    (h₀ : finrank ℂ (AHom pr.B₀ ρ) = finrank ℂ (AHom pr.B₀ σ₀))
    (h₁ : finrank ℂ (AHom pr.B₁ ρ) = finrank ℂ (AHom pr.B₁ σ₀))
    (hC : finrank ℂ (AHom pr.C ρ) = finrank ℂ (AHom pr.C σ₀))
    (hG₀ : finrank ℂ (pr.Gv pr.B₀ ρ) = finrank ℂ (pr.Gv pr.B₀ σ₀))
    (hG₁ : finrank ℂ (pr.Gv pr.B₁ ρ) = finrank ℂ (pr.Gv pr.B₁ σ₀)) :
    KMod.DegK (pr.G ρ) (pr.G σ₀) := by
  set x₀ := MatRep.flat σ₀ with hx
  obtain ⟨FW₀⟩ := exists_kerFamily (homL (n := n) pr.B₀) x₀
  obtain ⟨FW₁⟩ := exists_kerFamily (homL (n := n) pr.B₁) x₀
  obtain ⟨FH⟩ := exists_kerFamily (homL (n := n) pr.C) x₀
  let D₀ : VData pr x₀ pr.B₀ := ⟨FW₀, FH, _, Module.finBasis ℂ (AHom pr.B₀ pr.C)⟩
  let D₁ : VData pr x₀ pr.B₁ := ⟨FW₁, FH, _, Module.finBasis ℂ (AHom pr.B₁ pr.C)⟩
  obtain ⟨FQ₀⟩ := exists_kerFamily D₀.Lq x₀
  obtain ⟨FQ₁⟩ := exists_kerFamily D₁.Lq x₀
  let T : TData pr x₀ := ⟨D₀, D₁, FQ₀, FQ₁⟩
  have horb : ∀ g : GL (Fin n) ℂ, eval (MatRep.flat (MatRep.conj g ρ))
      T.htot ≠ 0 → T.Generic (MatRep.conj g ρ) := fun g hg =>
    T.generic_of σ₀ _ hx hg
      (((homConjRight pr.B₀ g ρ).finrank_eq).symm.trans h₀)
      (((homConjRight pr.B₁ g ρ).finrank_eq).symm.trans h₁)
      (((homConjRight pr.C g ρ).finrank_eq).symm.trans hC)
      ((pr.isoConj g ρ).e₀.finrank_eq.trans hG₀)
      ((pr.isoConj g ρ).e₁.finrank_eq.trans hG₁)
  have hbase : T.Generic σ₀ := T.generic_base σ₀ hx
  have hne : eval x₀ T.htot ≠ 0 := by
    simp only [TData.htot, map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero FW₀.h₀ FW₁.h₀)
      FH.h₀) FH.h₀) FQ₀.h₀) FQ₁.h₀
  obtain ⟨g₁, hg₁⟩ : ∃ g : GL (Fin n) ℂ,
      eval (MatRep.flat (MatRep.conj g ρ)) T.htot ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact hne (h T.htot (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hall g))
  let mrep := T.transferRep (MatRep.flat (MatRep.conj g₁ ρ))
  let em : KMod.Iso (Rep.toKMod mrep) (pr.G ρ) :=
    (T.isoTransferRep (horb g₁ hg₁)).symm.trans (pr.isoConj g₁ ρ)
  have hdeg : Rep.Degenerates mrep (T.transferRep x₀) := by
    intro f hf
    have hP : eval x₀ (T.htot * aeval T.transferPoly f) = 0 := by
      refine h _ ?_
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      by_cases hz : eval (MatRep.flat (MatRep.conj g ρ)) T.htot = 0
      · rw [map_mul, hz, zero_mul]
      · rw [map_mul, T.eval_aeval_transferPoly]
        let e : KMod.Iso (Rep.toKMod mrep)
            (Rep.toKMod (T.transferRep (MatRep.flat (MatRep.conj g ρ)))) :=
          em.trans ((pr.isoConj g ρ).symm.trans (T.isoTransferRep (horb g hz)))
        rw [← Rep.act_of_iso e]
        rw [hf _ ⟨_, ⟨_, rfl⟩, rfl⟩, mul_zero]
    rw [map_mul, T.eval_aeval_transferPoly] at hP
    exact (mul_eq_zero.mp hP).resolve_left hne
  exact ⟨_, _, mrep, T.transferRep x₀, ⟨em⟩, ⟨(T.isoTransferRep hbase).symm⟩, hdeg⟩

end

end B0078.Algebras
