module

public import B0078.Algebras.Embedding

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {A : Type*} [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {c : ℕ}
  (C : A → Matrix (Fin c) (Fin c) ℂ) {d₀ d₁ : ℕ} (U : Rep ℂ d₀ d₁)

def hat₀ (v : Fin d₀ → ℂ) : Matrix (Fin d₀) (Fin 1) ℂ × Matrix (Fin d₁) (Fin 3) ℂ :=
  (Matrix.of fun r _ => v r, Matrix.of fun r j => (U j *ᵥ v) r)

def hat₁ (w : Fin d₁ → ℂ) : Matrix (Fin d₀) (Fin 0) ℂ × Matrix (Fin d₁) (Fin 1) ℂ :=
  (0, Matrix.of fun r _ => w r)

lemma hat₀_mem (v : Fin d₀ → ℂ) : hat₀ U v ∈ Rep.Hom P₀ U := fun j => by
  ext r i
  simp [hat₀, P₀, Matrix.mul_apply, mulVec, dotProduct]

lemma hat₁_mem (w : Fin d₁ → ℂ) : hat₁ (d₀ := d₀) w ∈ Rep.Hom P₁ U := fun _ =>
  Matrix.ext fun _ c => Fin.elim0 c

lemma hat₀_eq {g : Matrix (Fin d₀) (Fin 1) ℂ × Matrix (Fin d₁) (Fin 3) ℂ}
    (hg : g ∈ Rep.Hom P₀ U) : g = hat₀ U fun r => g.1 r 0 := by
  refine Prod.ext (Matrix.ext fun r i => ?_) (Matrix.ext fun r j => ?_)
  · rw [Subsingleton.elim i 0]; rfl
  · have h := congrArg (fun M => M r 0) (hg j)
    simp only [Matrix.mul_apply, P₀, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    simp [hat₀, mulVec, dotProduct]

lemma hat₁_eq {g : Matrix (Fin d₀) (Fin 0) ℂ × Matrix (Fin d₁) (Fin 1) ℂ} :
    g = hat₁ (d₀ := d₀) fun r => g.2 r 0 := by
  refine Prod.ext (Matrix.ext fun _ c => Fin.elim0 c) (Matrix.ext fun r i => ?_)
  rw [Subsingleton.elim i 0]; rfl

def lin₀ : (Fin d₀ → ℂ) →ₗ[ℂ] AHom (E.obj P₀) (E.obj U) where
  toFun v := ⟨E.map (hat₀ U v), E.map_mem (hat₀_mem U v)⟩
  map_add' v w := Subtype.ext (by
    show E.map (hat₀ U (v + w)) = E.map (hat₀ U v) + E.map (hat₀ U w)
    rw [← E.map_add]
    congr 1
    refine Prod.ext (Matrix.ext fun r i => ?_) (Matrix.ext fun r j => ?_) <;>
      simp [hat₀, Matrix.mulVec_add])
  map_smul' a v := Subtype.ext (by
    show E.map (hat₀ U (a • v)) = a • E.map (hat₀ U v)
    rw [← E.map_smul]
    congr 1
    refine Prod.ext (Matrix.ext fun r i => ?_) (Matrix.ext fun r j => ?_) <;>
      simp [hat₀, Matrix.mulVec_smul])

def lin₁ : (Fin d₁ → ℂ) →ₗ[ℂ] AHom (E.obj P₁) (E.obj U) where
  toFun w := ⟨E.map (hat₁ (d₀ := d₀) w), E.map_mem (hat₁_mem U w)⟩
  map_add' v w := Subtype.ext (by
    show E.map (hat₁ (d₀ := d₀) (v + w)) =
      E.map (hat₁ (d₀ := d₀) v) + E.map (hat₁ (d₀ := d₀) w)
    rw [← E.map_add]
    congr 1
    refine Prod.ext (Matrix.ext fun _ c => Fin.elim0 c) (Matrix.ext fun r j => ?_)
    simp [hat₁])
  map_smul' a v := Subtype.ext (by
    show E.map (hat₁ (d₀ := d₀) (a • v)) = a • E.map (hat₁ (d₀ := d₀) v)
    rw [← E.map_smul]
    congr 1
    refine Prod.ext (Matrix.ext fun _ c => Fin.elim0 c) (Matrix.ext fun r j => ?_)
    simp [hat₁])

def ell₀ : (Fin d₀ → ℂ) →ₗ[ℂ] ((homData E C).G (E.obj U)).V₀ :=
  ((homData E C).Gq (E.obj P₀) (E.obj U)).mkQ ∘ₗ lin₀ E U

def ell₁ : (Fin d₁ → ℂ) →ₗ[ℂ] ((homData E C).G (E.obj U)).V₁ :=
  ((homData E C).Gq (E.obj P₁) (E.obj U)).mkQ ∘ₗ lin₁ E U

variable {E C} (hE : E.IsControlled C)
include hE

omit hE [Ring A] [Algebra ℂ A] in
lemma factors_zero {m k : ℕ} (ρ : A → Matrix (Fin m) (Fin m) ℂ)
    (σ : A → Matrix (Fin k) (Fin k) ℂ) : MatRep.Factors C ρ σ 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

lemma ell₀_injective : Function.Injective (ell₀ E C U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hD : E.map (hat₀ U v) ∈ (homData E C).Dsp (E.obj P₀) (E.obj U) :=
    (Submodule.Quotient.mk_eq_zero ((homData E C).Gq _ (E.obj U))).1 hv
  have h1 := (hE P₀ U 0 (AHom _ _).zero_mem).unique
    (y₁ := 0) (y₂ := -hat₀ U v)
    ⟨(Rep.Hom P₀ U).zero_mem, by rw [E.map_zero, sub_zero]; exact factors_zero _ _⟩
    ⟨(Rep.Hom P₀ U).neg_mem (hat₀_mem U v), by
      rw [E.map_neg, zero_sub, neg_neg]; exact (factors_iff E C _ _ _).2 hD⟩
  have h2 := congrArg (fun g => g.1) h1
  funext r
  have := congrArg (fun M => M r 0) h2
  simpa [hat₀] using this.symm

lemma ell₀_surjective : Function.Surjective (ell₀ E C U) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨g, ⟨hg, hfac⟩, -⟩ := hE P₀ U f.1 f.2
    refine ⟨fun r => g.1 r 0, ?_⟩
    show Submodule.Quotient.mk (lin₀ E U _) = Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq]
    show (lin₀ E U _).1 - f.1 ∈ (homData E C).Dsp _ _
    have : (lin₀ E U fun r => g.1 r 0).1 = E.map g := by
      show E.map (hat₀ U _) = E.map g
      rw [← hat₀_eq U hg]
    rw [this, ← neg_sub]
    exact Submodule.neg_mem _ ((factors_iff E C _ _ _).1 hfac)

lemma ell₁_injective : Function.Injective (ell₁ E C U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hD : E.map (hat₁ (d₀ := d₀) w) ∈ (homData E C).Dsp (E.obj P₁) (E.obj U) :=
    (Submodule.Quotient.mk_eq_zero ((homData E C).Gq _ (E.obj U))).1 hw
  have h1 := (hE P₁ U 0 (AHom _ _).zero_mem).unique
    (y₁ := 0) (y₂ := -hat₁ (d₀ := d₀) w)
    ⟨(Rep.Hom P₁ U).zero_mem, by rw [E.map_zero, sub_zero]; exact factors_zero _ _⟩
    ⟨(Rep.Hom P₁ U).neg_mem (hat₁_mem U w), by
      rw [E.map_neg, zero_sub, neg_neg]; exact (factors_iff E C _ _ _).2 hD⟩
  have h2 := congrArg (fun g => g.2) h1
  funext r
  have := congrArg (fun M => M r 0) h2
  simpa [hat₁] using this.symm

lemma ell₁_surjective : Function.Surjective (ell₁ E C U) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨g, ⟨hg, hfac⟩, -⟩ := hE P₁ U f.1 f.2
    refine ⟨fun r => g.2 r 0, ?_⟩
    show Submodule.Quotient.mk (lin₁ E U _) = Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq]
    show (lin₁ E U _).1 - f.1 ∈ (homData E C).Dsp _ _
    have : (lin₁ E U fun r => g.2 r 0).1 = E.map g := by
      show E.map (hat₁ (d₀ := d₀) _) = E.map g
      rw [← hat₁_eq]
    rw [this, ← neg_sub]
    exact Submodule.neg_mem _ ((factors_iff E C _ _ _).1 hfac)

omit hE in
lemma ell_comm (j : Fin 3) (v : Fin d₀ → ℂ) :
    ell₁ E C U (U j *ᵥ v) = ((homData E C).G (E.obj U)).arr j (ell₀ E C U v) := by
  show Submodule.Quotient.mk (lin₁ E U _) =
    Submodule.Quotient.mk ((homData E C).arrMap j (E.obj U) (lin₀ E U v))
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show E.map (hat₁ (d₀ := d₀) (U j *ᵥ v)) = E.map (hat₀ U v) * E.map (incl j)
  rw [E.map_comp]
  congr 1
  refine Prod.ext (Matrix.ext fun _ c => Fin.elim0 c) (Matrix.ext fun r i => ?_)
  simp [hat₁, hat₀, incl, Matrix.mul_apply]

def isoGF : KMod.Iso (Rep.toKMod U) ((homData E C).G (E.obj U)) where
  e₀ := LinearEquiv.ofBijective (ell₀ E C U) ⟨ell₀_injective U hE, ell₀_surjective U hE⟩
  e₁ := LinearEquiv.ofBijective (ell₁ E C U) ⟨ell₁_injective U hE, ell₁_surjective U hE⟩
  comm j := LinearMap.ext fun v => ell_comm U j v

end

end B0078.Algebras
