module

public import B0163.Rank.Basic
public import B0163.Subspace.ProjectiveAction
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0163

open Matrix Module

universe u v

variable {k : Type*} [Field k]

def unitsToLinearEquiv {n : Type*} [Fintype n] [DecidableEq n] (A : GL n k) :
    (n → k) ≃ₗ[k] (n → k) :=
  LinearEquiv.ofLinearMap (A : Matrix n n k).mulVecLin ((A⁻¹ : GL n k) : Matrix n n k).mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])

theorem unitsToLinearEquiv_apply {n : Type*} [Fintype n] [DecidableEq n] (A : GL n k)
    (x : n → k) : unitsToLinearEquiv A x = (A : Matrix n n k) *ᵥ x :=
  rfl

variable (k) in
def inclusionMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) k :=
  (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k).submatrix id Fin.castSucc

variable (k) in
def projectionMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) k :=
  (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k).submatrix Fin.castSucc id

variable {m : ℕ}

theorem projectionMatrix_mul_inclusionMatrix :
    projectionMatrix k m * inclusionMatrix k m = 1 := by
  unfold projectionMatrix inclusionMatrix
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one _ (Fin.castSucc_injective m)]

theorem rank_inclusionMatrix : (inclusionMatrix k m).rank = m := by
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
  have h := Matrix.rank_mul_le_right (projectionMatrix k m) (inclusionMatrix k m)
  rwa [projectionMatrix_mul_inclusionMatrix, Matrix.rank_one, Fintype.card_fin] at h

theorem rank_one_sub_inclusionMatrix_mul_le :
    (1 - inclusionMatrix k m * projectionMatrix k m).rank ≤ 1 := by
  have h := Matrix.rank_mul_ge (1 - inclusionMatrix k m * projectionMatrix k m)
    (inclusionMatrix k m)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, projectionMatrix_mul_inclusionMatrix,
    Matrix.mul_one, sub_self, Matrix.rank_zero, rank_inclusionMatrix, Fintype.card_fin] at h
  omega

theorem inclusionMatrix_mulVec_injective :
    Function.Injective fun x : Fin m → k => inclusionMatrix k m *ᵥ x := by
  intro x y hxy
  have h := congrArg (fun z => projectionMatrix k m *ᵥ z) hxy
  simpa only [Matrix.mulVec_mulVec, projectionMatrix_mul_inclusionMatrix, Matrix.one_mulVec]
    using h

variable {Γ : Type*} [Group Γ]

theorem exists_compression (π : Γ →* GL (Fin (m + 1)) k) :
    ∃ f : Γ → GL (Fin m) k,
      (∀ x y, ((f (x * y)).val - f x * f y).rank ≤ 4) ∧
      ∀ g, ((π g).val * inclusionMatrix k m -
        inclusionMatrix k m * (f g).val).rank ≤ 2 := by
  set J := inclusionMatrix k m with hJ
  set P := projectionMatrix k m with hP
  set Q := 1 - J * P with hQ
  have hPJ : P * J = 1 := projectionMatrix_mul_inclusionMatrix
  have hQ1 : Q.rank ≤ 1 := rank_one_sub_inclusionMatrix_mul_le
  let c : Γ → Matrix (Fin m) (Fin m) k := fun g => P * (π g).val * J
  have hsplit : ∀ g, (π g).val * J = J * c g + Q * (π g).val * J :=
    fun g => by
      simp only [c, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
  have hc : ∀ g, m - 1 ≤ (c g).rank := fun g => by
    have h1 : ((π g).val * J).rank = m := by
      rw [rank_units_mul, hJ, rank_inclusionMatrix]
    have h2 := rank_add_le (J * c g) (Q * (π g).val * J)
    rw [← hsplit, h1] at h2
    have h3 := Matrix.rank_mul_le_right J (c g)
    have h4 : (Q * (π g).val * J).rank ≤ 1 :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans hQ1
    omega
  choose f hf using fun g => exists_units_rank_sub_le (c g)
  have hf1 : ∀ g, ((f g).val - c g).rank ≤ 1 := fun g => by
    have h1 := hf g
    have h2 := hc g
    rw [Fintype.card_fin] at h1
    omega
  have hdef : ∀ g h, (c (g * h) - c g * c h).rank ≤ 1 := fun g h => by
    have e : c (g * h) - c g * c h =
        P * (π g).val * Q * (π h).val * J := by
      simp only [c, hQ, map_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [e]
    exact (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
      (Matrix.rank_mul_le_right _ _)).trans hQ1
  refine ⟨f, fun x y => ?_, fun g => ?_⟩
  · have h1 := rank_sub_le_sub_add_sub (f (x * y)).val (c (x * y))
      ((f x).val * (f y).val)
    have h2 := rank_sub_le_sub_add_sub (c (x * y)) (c x * c y) ((f x).val * (f y).val)
    have h3 := rank_mul_sub_mul_le (c x) (f x).val (c y) (f y).val
    rw [rank_sub_comm (c x), rank_sub_comm (c y)] at h3
    have := hf1 x
    have := hf1 y
    have := hf1 (x * y)
    have := hdef x y
    omega
  · have e : (π g).val * J - J * (f g).val = Q * (π g).val * J +
        J * (c g - (f g).val) := by
      rw [hsplit, Matrix.mul_sub]
      abel
    rw [e]
    have h1 := rank_add_le (Q * (π g).val * J) (J * (c g - (f g).val))
    have h2 : (Q * (π g).val * J).rank ≤ 1 :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans hQ1
    have h3 := (Matrix.rank_mul_le_right J (c g - (f g).val)).trans
      ((rank_sub_comm (c g) (f g).val).trans_le (hf1 g))
    omega

theorem le_of_near_representation (π : Γ →* GL (Fin (m + 1)) k)
    (hirr : ∀ S : Submodule k (Fin (m + 1) → k),
      (∀ g, S.map (toLin' (π g).val) ≤ S) → S = ⊥ ∨ S = ⊤)
    (ρ : Γ →* GL (Fin m) k) (f : Γ → GL (Fin m) k) (l : ℕ)
    (hπ : ∀ g, ((π g).val * inclusionMatrix k m -
      inclusionMatrix k m * (f g).val).rank ≤ 2)
    (hρ : ∀ g, ((f g).val - ρ g).rank ≤ l) : m ≤ 2 * l + 4 := by
  set J := inclusionMatrix k m with hJ
  let τ : Γ → ((Fin (m + 1) → k) × (Fin m → k)) ≃ₗ[k] ((Fin (m + 1) → k) × (Fin m → k)) :=
    fun g => (unitsToLinearEquiv (π g)).prodCongr (unitsToLinearEquiv (ρ g))
  have hτ : ∀ g h, ∃ c : k, c ≠ 0 ∧ ∀ x, τ (g * h) x = c • τ g (τ h x) := fun g h =>
    ⟨1, one_ne_zero, fun x => by
      simp only [τ, one_smul, LinearEquiv.prodCongr_apply, unitsToLinearEquiv_apply, map_mul,
        Units.val_mul, Matrix.mulVec_mulVec]⟩
  have ha := isSubspaceAction_of_proportional τ hτ
  let φ : (Fin m → k) →ₗ[k] (Fin (m + 1) → k) × (Fin m → k) := J.mulVecLin.prod LinearMap.id
  have hφ : Function.Injective φ := fun x y hxy => congrArg Prod.snd hxy
  set W := LinearMap.range φ with hW
  have hWrank : finrank k W = m := by
    rw [hW, LinearMap.finrank_range_of_inj hφ, Module.finrank_fin_fun]
  have hd : ∀ g, finrank k W ≤
      finrank k ↥(W ⊓ W.map (τ g : _ →ₗ[k] _)) + (l + 2) := by
    intro g
    set A := (π g).val * J - J * (f g).val with hA
    set B := (ρ g).val - f g with hB
    have hrA : A.rank ≤ 2 := hπ g
    have hrB : B.rank ≤ l := by
      rw [hB, rank_sub_comm]
      exact hρ g
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A.mulVecLin)
      (LinearMap.ker B.mulVecLin)
    have h4 := Submodule.finrank_le (LinearMap.ker A.mulVecLin ⊔ LinearMap.ker B.mulVecLin)
    rw [Module.finrank_fin_fun] at h1 h2 h4
    have hAr : A.rank = finrank k ↥(LinearMap.range A.mulVecLin) := rfl
    have hBr : B.rank = finrank k ↥(LinearMap.range B.mulVecLin) := rfl
    have hle : ((LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin).map φ).map
        (τ g : _ →ₗ[k] _) ≤ W ⊓ W.map (τ g : _ →ₗ[k] _) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨?_, Submodule.mem_map_of_mem (LinearMap.mem_range_self φ x)⟩
      have hxA : A *ᵥ x = 0 := (Matrix.mulVecLin_apply A x).symm.trans (LinearMap.mem_ker.1 hx.1)
      have hxB : B *ᵥ x = 0 := (Matrix.mulVecLin_apply B x).symm.trans (LinearMap.mem_ker.1 hx.2)
      refine LinearMap.mem_range.2 ⟨(f g).val *ᵥ x, ?_⟩
      simp only [hA, Matrix.sub_mulVec, sub_eq_zero] at hxA
      simp only [hB, Matrix.sub_mulVec, sub_eq_zero] at hxB
      refine Prod.ext ?_ ?_
      · change J *ᵥ ((f g).val *ᵥ x) = (π g).val *ᵥ (J *ᵥ x)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hxA]
      · change (f g).val *ᵥ x = (ρ g).val *ᵥ x
        exact hxB.symm
    have h5 := Submodule.finrank_mono hle
    rw [LinearEquiv.finrank_map_eq, ← LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective φ hφ (LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin))]
      at h5
    omega
  obtain ⟨L, hL, hLd⟩ := ha.exists_invariant W (l + 2) hd
  rw [hWrank] at hLd
  have hfstτ : ∀ g, (toLin' (π g).val) ∘ₗ
      LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) =
      LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) ∘ₗ (τ g : _ →ₗ[k] _) := fun g => by
    refine LinearMap.ext fun x => ?_
    simp [τ, Matrix.toLin'_apply', unitsToLinearEquiv_apply]
  have hinv : ∀ M : Submodule k ((Fin (m + 1) → k) × (Fin m → k)),
      (∀ g, M.map (τ g : _ →ₗ[k] _) ≤ M) →
      ∀ g, (M.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k))).map
        (toLin' (π g).val) ≤
        M.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) := fun M hM g => by
    rw [← Submodule.map_comp, hfstτ, Submodule.map_comp]
    exact Submodule.map_mono (hM g)
  have hWfst : ∀ u ∈ W, LinearMap.fst k (Fin (m + 1) → k) (Fin m → k) u = 0 → u = 0 := by
    rintro _ ⟨x, rfl⟩ hx
    have hx' : J *ᵥ x = 0 := hx
    have : x = 0 := inclusionMatrix_mulVec_injective (hx'.trans (Matrix.mulVec_zero _).symm)
    simp [φ, this]
  have hWsnd : ∀ u ∈ W, LinearMap.snd k (Fin (m + 1) → k) (Fin m → k) u = 0 → u = 0 := by
    rintro _ ⟨x, rfl⟩ hx
    have : x = 0 := hx
    simp [φ, this]
  have hWL : finrank k ↥(W ⊓ L) ≤ m := (Submodule.finrank_mono inf_le_left).trans hWrank.le
  rcases hirr _ (hinv L fun g => (hL g).le) with hS | hS
  · have hbot : W ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu2 : LinearMap.fst k _ _ u ∈ L.map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) :=
        Submodule.mem_map_of_mem hu.2
      rw [hS, Submodule.mem_bot] at hu2
      exact (Submodule.mem_bot k).2 (hWfst u hu.1 hu2)
    rw [hbot, finrank_bot] at hLd
    omega
  · set Ks := LinearMap.ker (LinearMap.snd k (Fin (m + 1) → k) (Fin m → k)) with hKs
    have hKsrank : finrank k Ks = m + 1 := by
      rw [hKs, LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
        Module.finrank_fin_fun]
    have hUrank : finrank k ((Fin (m + 1) → k) × (Fin m → k)) = m + 1 + m := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hLrank : m + 1 ≤ finrank k L := by
      have h1 := Submodule.finrank_map_le (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) L
      rw [hS, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    have hKsinv : ∀ g, Ks.map (τ g : _ →ₗ[k] _) ≤ Ks := by
      rintro g _ ⟨u, hu, rfl⟩
      have hu' : u.2 = 0 := hu
      show ((τ g) u).2 = 0
      simp [τ, LinearEquiv.prodCongr_apply, unitsToLinearEquiv_apply, hu']
    have hTinv : ∀ g, (L ⊓ Ks).map (τ g : _ →ₗ[k] _) ≤ L ⊓ Ks := fun g =>
      (Submodule.map_inf_le _).trans (inf_le_inf (hL g).le (hKsinv g))
    have hKsL : Ks ≤ L := by
      rcases hirr _ (hinv (L ⊓ Ks) hTinv) with hT | hT
      · exfalso
        have hT0 : L ⊓ Ks = ⊥ := by
          rw [eq_bot_iff]
          intro u hu
          have hu2 : LinearMap.fst k _ _ u ∈
              (L ⊓ Ks).map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) :=
            Submodule.mem_map_of_mem hu
          rw [hT, Submodule.mem_bot] at hu2
          have hu3 : u.2 = 0 := hu.2
          exact (Submodule.mem_bot k).2 (Prod.ext hu2 hu3)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq L Ks
        have h2 := Submodule.finrank_le (L ⊔ Ks)
        rw [hT0, finrank_bot, hKsrank] at h1
        rw [hUrank] at h2
        omega
      · intro u hu
        have hu2 : LinearMap.fst k _ _ u ∈
            (L ⊓ Ks).map (LinearMap.fst k (Fin (m + 1) → k) (Fin m → k)) := by
          rw [hT]
          exact Submodule.mem_top
        obtain ⟨u', hu', he⟩ := hu2
        have e : u' = u := Prod.ext he ((hu'.2 : u'.2 = 0).trans (hu : u.2 = 0).symm)
        exact e ▸ hu'.1
    have hsup : (W ⊓ L) ⊔ Ks ≤ L := sup_le inf_le_right hKsL
    have hinf : (W ⊓ L) ⊓ Ks = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      exact (Submodule.mem_bot k).2 (hWsnd u hu.1.1 hu.2)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ L) Ks
    have h2 := Submodule.finrank_mono hsup
    rw [hinf, finrank_bot, hKsrank] at h1
    omega

theorem irreducible_gives_far_near_representation :
    ∀ (k : Type u) [Field k] (Γ : Type v) [Group Γ] (D : ℕ) (π : Γ →* GL (Fin D) k),
      (∀ S : Submodule k (Fin D → k),
        (∀ g, S.map (toLin' (π g : Matrix (Fin D) (Fin D) k)) ≤ S) → S = ⊥ ∨ S = ⊤) →
      ∃ f : Γ → GL (Fin (D - 1)) k,
        (∀ x y, ((f (x * y) : Matrix (Fin (D - 1)) (Fin (D - 1)) k) - f x * f y).rank ≤ 4) ∧
        ∀ ρ : Γ →* GL (Fin (D - 1)) k, ∃ x,
          ((D : ℝ) - 1) / 2 - 2 ≤
            (((f x : Matrix (Fin (D - 1)) (Fin (D - 1)) k) - ρ x).rank : ℝ) := by
  intro k _ Γ _ D π hirr
  rcases D with _ | m
  · refine ⟨fun _ => 1, fun x y => ?_, fun ρ => ⟨1, ?_⟩⟩
    · exact (Matrix.rank_le_card_width _).trans (by simp)
    · exact (show ((((0 : ℕ) : ℝ) - 1) / 2 - 2 ≤ 0) by norm_num).trans (Nat.cast_nonneg _)
  · rw [Nat.add_sub_cancel]
    obtain ⟨f, hf1, hf2⟩ := exists_compression (k := k) π
    refine ⟨f, hf1, fun ρ => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : ∀ x, 2 * ((f x).val - ρ x).rank + 5 ≤ m := fun x => by
      have h := hcon x
      push_cast at h
      have h2 : (2 * ((f x).val - ρ x).rank + 4 : ℝ) < m := by linarith
      have h3 : 2 * ((f x).val - ρ x).rank + 4 < m := by exact_mod_cast h2
      omega
    have h5 := h1 1
    have h6 := le_of_near_representation π hirr ρ f ((m - 5) / 2) hf2 fun g => by
      have := h1 g
      omega
    omega

end B0163
