module

public import B0112.Linear.Padding
public import B0112.Linear.Evaluation

@[expose] public section

namespace B0112

open Matrix Module

variable {F : Type*} [Field F]

theorem exists_embedding {n : ℕ} (W : Submodule F (Fin n → F)) :
    ∃ Φ : Matrix (Fin n) (Fin (finrank F W)) F, Function.Injective Φ.mulVecLin ∧
      LinearMap.range Φ.mulVecLin = W ∧
      (Φ - inclusion (finrank F W) n).rank ≤ n - finrank F W := by
  set m := finrank F W with hm
  have hmn : m ≤ n := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  let J : (Fin m → F) →ₗ[F] (Fin n → F) := (inclusion m n : Matrix (Fin n) (Fin m) F).mulVecLin
  have hJ : Function.Injective J := by
    intro u v huv
    have h := congrArg (fun x => (projection m n : Matrix (Fin m) (Fin n) F) *ᵥ x) huv
    simpa [J, Matrix.mulVec_mulVec, projection_mul_inclusion hmn] using h
  let U₀ := W.comap J
  obtain ⟨U₁, hU⟩ := Submodule.exists_isCompl U₀
  let W₀ : Submodule F W := (U₀.map J).comap W.subtype
  obtain ⟨W₁, hW⟩ := Submodule.exists_isCompl W₀
  have hU' := Submodule.finrank_add_eq_of_isCompl hU
  have hW' := Submodule.finrank_add_eq_of_isCompl hW
  rw [Module.finrank_fin_fun] at hU'
  have hmapU : U₀.map J ≤ W := Submodule.map_comap_le J W
  have hW₀ : finrank F W₀ = finrank F U₀ := by
    have h₁ : W₀.map W.subtype = U₀.map J := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.2 hmapU
    rw [← Submodule.finrank_map_subtype_eq W W₀, h₁]
    exact (Submodule.equivMapOfInjective J hJ U₀).finrank_eq.symm
  have hdim : finrank F U₁ = finrank F W₁ := by omega
  have : Module.Free F W₁ := Module.Free.of_divisionRing F W₁
  have : Module.Free F U₁ := Module.Free.of_divisionRing F U₁
  let ψ : U₁ ≃ₗ[F] W₁ := LinearEquiv.ofFinrankEq U₁ W₁ hdim
  let J₀ : U₀ →ₗ[F] W := (J ∘ₗ U₀.subtype).codRestrict W fun u => u.2
  let Φ' : (Fin m → F) →ₗ[F] W := LinearMap.ofIsCompl hU J₀ (W₁.subtype ∘ₗ ψ.toLinearMap)
  have hsurj : Function.Surjective Φ' := by
    intro w
    have hw : w ∈ W₀ ⊔ W₁ := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨u, hu, hua⟩ := ha
    refine ⟨((⟨u, hu⟩ : U₀) : Fin m → F) + ((ψ.symm ⟨b, hb⟩ : U₁) : Fin m → F), ?_⟩
    have e₁ : J₀ ⟨u, hu⟩ = a := Subtype.ext hua
    rw [map_add, LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right, e₁]
    simp
  have hinj : Function.Injective Φ' := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    rw [Module.finrank_fin_fun]
  let Φl : (Fin m → F) →ₗ[F] (Fin n → F) := W.subtype ∘ₗ Φ'
  have hΦ : (LinearMap.toMatrix' Φl).mulVecLin = Φl := by
    refine LinearMap.ext fun v => ?_
    rw [Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  refine ⟨LinearMap.toMatrix' Φl, ?_, ?_, ?_⟩
  · rw [hΦ]
    exact Subtype.val_injective.comp hinj
  · rw [hΦ, LinearMap.range_comp, LinearMap.range_eq_top.2 hsurj, Submodule.map_top,
      Submodule.range_subtype]
  · have hle : U₀ ≤ LinearMap.ker (LinearMap.toMatrix' Φl - inclusion m n).mulVecLin := by
      intro u hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero,
        LinearMap.toMatrix'_mulVec]
      have h₁ : Φ' u = J₀ ⟨u, hu⟩ := LinearMap.ofIsCompl_apply_left hU ⟨u, hu⟩
      simp only [Φl, LinearMap.comp_apply, h₁]
      rfl
    have h₁ := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.toMatrix' Φl - inclusion m n : Matrix (Fin n) (Fin m) F).mulVecLin
    rw [Module.finrank_fin_fun] at h₁
    have h₂ := Submodule.finrank_mono hle
    have h₃ : finrank F ↥(LinearMap.range J ⊓ W) = finrank F U₀ := by
      rw [← Submodule.map_comap_eq]
      exact (Submodule.equivMapOfInjective J hJ U₀).finrank_eq.symm
    have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range J) W
    have h₅ := Submodule.finrank_le (LinearMap.range J ⊔ W)
    rw [Module.finrank_fin_fun] at h₅
    have h₆ : finrank F (LinearMap.range J) = m := by
      rw [LinearMap.finrank_range_of_inj hJ, Module.finrank_fin_fun]
    unfold Matrix.rank
    omega

theorem exists_intertwine {n : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (Φ : Matrix (Fin n) p F) (C : Matrix (Fin n) (Fin n) F)
    (h : ∀ v, C *ᵥ (Φ *ᵥ v) ∈ LinearMap.range Φ.mulVecLin) :
    ∃ C₀ : Matrix p p F, Φ * C₀ = C * Φ := by
  have hu : ∀ j : p, ∃ u : p → F, Φ *ᵥ u = C *ᵥ (Φ *ᵥ Pi.single j 1) := by
    intro j
    obtain ⟨u, hu⟩ := h (Pi.single j 1)
    exact ⟨u, by rw [← Matrix.mulVecLin_apply, hu]⟩
  choose u hu using hu
  refine ⟨Matrix.of fun k j => u j k, ?_⟩
  ext i j
  have h₁ := congrFun (hu j) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h₁
  rw [Matrix.mul_apply]
  simpa [Matrix.mulVec, dotProduct] using h₁

theorem cancel_left_of_injective {n : ℕ} {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (Φ : Matrix (Fin n) p F) (hΦ : Function.Injective Φ.mulVecLin)
    {X Y : Matrix p q F} (h : Φ * X = Φ * Y) : X = Y := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  apply hΦ
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h]

theorem rank_sub_padding_le {m n : ℕ} (hmn : m ≤ n) (C : Matrix (Fin n) (Fin n) F)
    (C₀ : Matrix (Fin m) (Fin m) F) (Φ : Matrix (Fin n) (Fin m) F) (hΦ : Φ * C₀ = C * Φ)
    (c : ℕ) (hc : (Φ - inclusion m n).rank ≤ c) (hc' : n - m ≤ c) :
    (C - inclusion m n * C₀ * projection m n).rank ≤ 3 * c := by
  set J : Matrix (Fin n) (Fin m) F := inclusion m n
  set π : Matrix (Fin m) (Fin n) F := projection m n
  have hπJ : π * J = 1 := projection_mul_inclusion hmn
  have h₂ : J * C₀ * π * (J * π) = J * C₀ * π := by
    rw [Matrix.mul_assoc (J * C₀) π, ← Matrix.mul_assoc π J π, hπJ, Matrix.one_mul]
  have e₁ : C - J * C₀ * π = (C * J - J * C₀) * π + (C - J * C₀ * π) * (1 - J * π) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul C (J * C₀ * π) (J * π), h₂,
      Matrix.sub_mul (C * J) (J * C₀) π, Matrix.mul_assoc C J π]
    abel
  have e₂ : C * J - J * C₀ = C * (J - Φ) + (Φ - J) * C₀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hΦ]
    abel
  have h₃ : ((C * J - J * C₀) * π).rank ≤ 2 * c := by
    refine (rank_mul_le_left _ _).trans ?_
    rw [e₂]
    refine (rank_add_le _ _).trans ?_
    have h₄ : (C * (J - Φ)).rank ≤ c :=
      (rank_mul_le_right _ _).trans (by rw [rank_sub_comm]; exact hc)
    have h₅ : ((Φ - J) * C₀).rank ≤ c := (rank_mul_le_left _ _).trans hc
    omega
  have h₆ : ((C - J * C₀ * π) * (1 - J * π)).rank ≤ c :=
    (rank_mul_one_sub_le hmn _).trans hc'
  rw [e₁]
  refine (rank_add_le _ _).trans ?_
  omega

theorem exists_restriction {n : ℕ} (C D : Matrix (Fin n) (Fin n) F) (hCD : C * D = D * C)
    (W : Submodule F (Fin n → F)) (hC : ∀ v ∈ W, C *ᵥ v ∈ W) (hD : ∀ v ∈ W, D *ᵥ v ∈ W) :
    ∃ C₀ D₀ : Matrix (Fin (finrank F W)) (Fin (finrank F W)) F, C₀ * D₀ = D₀ * C₀ ∧
      (∀ f : MvPolynomial (Fin 2) F, (∀ v ∈ W, orderedEval f C D *ᵥ v = 0) →
        orderedEval f C₀ D₀ = 0) ∧
      (∀ X : Matrix (Fin n) (Fin n) F,
        (X - inclusion (finrank F W) n * C₀ * projection (finrank F W) n).rank ≤
          (X - C).rank + 3 * (n - finrank F W)) ∧
      (∀ X : Matrix (Fin n) (Fin n) F,
        (X - inclusion (finrank F W) n * D₀ * projection (finrank F W) n).rank ≤
          (X - D).rank + 3 * (n - finrank F W)) := by
  obtain ⟨Φ, hinj, hrange, hrank⟩ := exists_embedding W
  have hmn : finrank F W ≤ n := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  have hmem : ∀ v, Φ *ᵥ v ∈ W := fun v => by
    have h := LinearMap.mem_range_self Φ.mulVecLin v
    rw [hrange, Matrix.mulVecLin_apply] at h
    exact h
  obtain ⟨C₀, hC₀⟩ := exists_intertwine Φ C fun v => by
    rw [hrange]
    exact hC _ (hmem v)
  obtain ⟨D₀, hD₀⟩ := exists_intertwine Φ D fun v => by
    rw [hrange]
    exact hD _ (hmem v)
  refine ⟨C₀, D₀, ?_, ?_, ?_, ?_⟩
  · have key : ∀ {X Y : Matrix (Fin n) (Fin n) F} {X₀ Y₀ : Matrix (Fin (finrank F W))
        (Fin (finrank F W)) F}, Φ * X₀ = X * Φ → Φ * Y₀ = Y * Φ → Φ * (X₀ * Y₀) = X * Y * Φ := by
      intro X Y X₀ Y₀ h₁ h₂
      calc Φ * (X₀ * Y₀) = (Φ * X₀) * Y₀ := (Matrix.mul_assoc _ _ _).symm
        _ = (X * Φ) * Y₀ := by rw [h₁]
        _ = X * (Φ * Y₀) := Matrix.mul_assoc _ _ _
        _ = X * (Y * Φ) := by rw [h₂]
        _ = X * Y * Φ := (Matrix.mul_assoc _ _ _).symm
    apply cancel_left_of_injective Φ hinj
    rw [key hC₀ hD₀, key hD₀ hC₀, hCD]
  · intro f hf
    apply cancel_left_of_injective Φ hinj
    rw [mul_orderedEval_of_intertwine f Φ C D C₀ D₀ hC₀ hD₀, Matrix.mul_zero]
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hf _ (hmem v),
      Matrix.zero_mulVec]
  · intro X
    exact (rank_sub_le_add X C _).trans (Nat.add_le_add_left
      (rank_sub_padding_le hmn C C₀ Φ hC₀ _ hrank le_rfl) _)
  · intro X
    exact (rank_sub_le_add X D _).trans (Nat.add_le_add_left
      (rank_sub_padding_le hmn D D₀ Φ hD₀ _ hrank le_rfl) _)

end B0112
