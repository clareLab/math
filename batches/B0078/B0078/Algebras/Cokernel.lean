module

public import B0078.Algebras.Families

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078.Algebras

noncomputable section

variable {A : Type*} {n m : ℕ} {pr : HomData A} {x₀ : Crd A n → ℂ}
  {B : A → Matrix (Fin m) (Fin m) ℂ}

namespace VData

variable (D : VData pr x₀ B)

def Lq : (Fin D.FH.w × Fin D.r) → Fin D.FW.w → MvPolynomial (Crd A n) ℂ :=
  fun col c => D.Ypoly col c

lemma kerAt_Lq (x : Crd A n → ℂ) : kerAt D.Lq x = LinearMap.ker (D.Yx x)ᵀ.mulVecLin := by
  ext φ
  constructor
  · intro h
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext col
    exact h col
  · intro h col
    have := congrFun h col
    exact this

variable {σ : A → Matrix (Fin n) (Fin n) ℂ}

lemma finrank_AHom (hW : D.GenericW σ) : finrank ℂ (AHom B σ) = D.FW.w := by
  rw [(LinearEquiv.ofBijective (D.piW σ) ⟨D.piW_injective hW, D.piW_surjective hW⟩).finrank_eq,
    Module.finrank_fin_fun]

lemma map_Gq (hW : D.GenericW σ) (hH : D.GenericH σ) :
    (pr.Gq B σ).map (D.piW σ) = LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin := by
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (D.mem_Dsp_iff hW hH f).1 hf
  · intro hy
    obtain ⟨f, rfl⟩ := D.piW_surjective hW y
    exact ⟨f, (D.mem_Dsp_iff hW hH f).2 hy, rfl⟩

lemma finrank_range_Yx (hW : D.GenericW σ) (hH : D.GenericH σ) :
    finrank ℂ (LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin) =
      finrank ℂ (pr.Gq B σ) := by
  rw [← D.map_Gq hW hH]
  exact (Submodule.equivMapOfInjective _ (D.piW_injective hW) _).finrank_eq.symm

lemma finrank_kerAt_Lq (x : Crd A n → ℂ) :
    finrank ℂ (kerAt D.Lq x) + finrank ℂ (LinearMap.range (D.Yx x).mulVecLin) = D.FW.w := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (D.Yx x)ᵀ.mulVecLin
  have h2 : finrank ℂ (LinearMap.range (D.Yx x)ᵀ.mulVecLin) =
      finrank ℂ (LinearMap.range (D.Yx x).mulVecLin) := Matrix.rank_transpose (D.Yx x)
  rw [Module.finrank_fin_fun] at h1
  rw [kerAt_Lq]
  omega

lemma finrank_kerAt_Lq_eq (hW : D.GenericW σ) (hH : D.GenericH σ) :
    finrank ℂ (kerAt D.Lq (MatRep.flat σ)) = finrank ℂ (pr.Gv B σ) := by
  have h1 := D.finrank_kerAt_Lq (MatRep.flat σ)
  have h2 := (pr.Gq B σ).finrank_quotient_add_finrank
  rw [D.finrank_range_Yx hW hH] at h1
  rw [D.finrank_AHom hW] at h2
  show _ = finrank ℂ (AHom B σ ⧸ pr.Gq B σ)
  omega

variable (FQ : KerFamily D.Lq x₀)

def qx (x : Crd A n → ℂ) : Matrix (Fin FQ.w) (Fin D.FW.w) ℂ := fun s c => eval x (FQ.u s c)

def GenericQ (σ : A → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  eval (MatRep.flat σ) FQ.h ≠ 0 ∧
    finrank ℂ (kerAt D.Lq (MatRep.flat σ)) = FQ.w

lemma q_surj (hQ : D.GenericQ FQ σ) :
    LinearMap.range (D.qx FQ (MatRep.flat σ)).mulVecLin = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  show (D.qx FQ (MatRep.flat σ)).rank = FQ.w
  rw [rank_eq_finrank_span_row]
  exact (finrank_span_eq_card (FQ.linearIndependent hQ.1)).trans (Fintype.card_fin _)

lemma q_mul_Y (hQ : D.GenericQ FQ σ) :
    D.qx FQ (MatRep.flat σ) * D.Yx (MatRep.flat σ) = 0 := by
  ext s col
  have h := FQ.mem _ hQ.1 hQ.2 s col
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma ker_q (hQ : D.GenericQ FQ σ) :
    LinearMap.ker (D.qx FQ (MatRep.flat σ)).mulVecLin =
      LinearMap.range (D.Yx (MatRep.flat σ)).mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      D.q_mul_Y FQ hQ, Matrix.zero_mulVec]
  · have h1 :=
      LinearMap.finrank_range_add_finrank_ker (D.qx FQ (MatRep.flat σ)).mulVecLin
    rw [D.q_surj FQ hQ, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    have h2 := D.finrank_kerAt_Lq (MatRep.flat σ)
    rw [hQ.2] at h2
    omega

def kerMap (σ : A → Matrix (Fin n) (Fin n) ℂ) : AHom B σ →ₗ[ℂ] (Fin FQ.w → ℂ) :=
  (D.qx FQ (MatRep.flat σ)).mulVecLin ∘ₗ D.piW σ

lemma ker_kerMap (hW : D.GenericW σ) (hH : D.GenericH σ) (hQ : D.GenericQ FQ σ) :
    LinearMap.ker (D.kerMap FQ σ) = pr.Gq B σ := by
  ext f
  rw [LinearMap.mem_ker, HomData.mem_Gq, D.mem_Dsp_iff hW hH, ← D.ker_q FQ hQ]
  rfl

lemma kerMap_surj (hW : D.GenericW σ) (hQ : D.GenericQ FQ σ) :
    Function.Surjective (D.kerMap FQ σ) := by
  intro y
  obtain ⟨z, hz⟩ : y ∈ LinearMap.range (D.qx FQ (MatRep.flat σ)).mulVecLin := by
    rw [D.q_surj FQ hQ]; trivial
  obtain ⟨f, hf⟩ := D.piW_surjective hW z
  exact ⟨f, by rw [kerMap, LinearMap.comp_apply, hf, hz]⟩

def Gequiv (hW : D.GenericW σ) (hH : D.GenericH σ) (hQ : D.GenericQ FQ σ) :
    pr.Gv B σ ≃ₗ[ℂ] (Fin FQ.w → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (D.ker_kerMap FQ hW hH hQ).symm).trans
    ((D.kerMap FQ σ).quotKerEquivOfSurjective (D.kerMap_surj FQ hW hQ))

lemma Gequiv_mk (hW : D.GenericW σ) (hH : D.GenericH σ) (hQ : D.GenericQ FQ σ) (f : AHom B σ) :
    D.Gequiv FQ hW hH hQ (Submodule.Quotient.mk f) = D.kerMap FQ σ f := by
  simp [Gequiv, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

lemma kerMap_eq_zero_iff (hW : D.GenericW σ) (hH : D.GenericH σ) (hQ : D.GenericQ FQ σ)
    (f : AHom B σ) :
    D.kerMap FQ σ f = 0 ↔ f.1 ∈ pr.Dsp B σ := by
  rw [← LinearMap.mem_ker, D.ker_kerMap FQ hW hH hQ]; rfl

end VData

end

end B0078.Algebras
