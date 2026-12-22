module

public import B0037.CommonMap

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Consts

variable {ιR : Type*} (bR : Basis ιR K R)
variable {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
variable {X : Type*} [AddCommGroup X] [Module R X] [Module K X] [IsScalarTower K R X]
variable {X' : Type*} [AddCommGroup X'] [Module R X'] [Module K X'] [IsScalarTower K R X']

omit [Fintype ιA] [DecidableEq ιA] in
theorem map_smul_of_basis (g : X →ₗ[K] X') (e : Basis ιA K X)
    (h : ∀ s k, g (bR s • e k) = bR s • g (e k)) (r : R) (x : X) : g (r • x) = r • g x := by
  have h2 : ∀ s x, g (bR s • x) = bR s • g x := by
    intro s
    have : g ∘ₗ DistribSMul.toLinearMap K X (bR s) = DistribSMul.toLinearMap K X' (bR s) ∘ₗ g :=
      e.ext fun k => by simp [h]
    intro x
    exact LinearMap.congr_fun this x
  have : g ∘ₗ (LinearMap.id : R →ₗ[K] R).smulRight x =
      (LinearMap.id : R →ₗ[K] R).smulRight (g x) :=
    bR.ext fun s => by simp [h2]
  exact LinearMap.congr_fun this r

omit [DecidableEq ιA] in
theorem iso_of_structConsts_eq (e : Basis ιA K X) (e' : Basis ιA K X')
    (h : structConsts bR e = structConsts bR e') :
    Nonempty (X ≃ₗ[R] X') := by
  let θ : X ≃ₗ[K] X' := e.equiv e' (Equiv.refl ιA)
  have hθ : ∀ s k, θ (bR s • e k) = bR s • θ (e k) := by
    intro s k
    have h1 : bR s • e k = ∑ l, structConsts bR e s k l • e l := (e.sum_repr _).symm
    have h2 : bR s • e' k = ∑ l, structConsts bR e' s k l • e' l := (e'.sum_repr _).symm
    have h3 : θ (e k) = e' k := by simp [θ]
    rw [h3, h1, h2, h, map_sum]
    simp [θ]
  exact ⟨{ θ with map_smul' := map_smul_of_basis bR (θ : X →ₗ[K] X') e hθ }⟩

theorem iso_of_sigma_structConsts_eq {L d d' : ℕ} (hd : d < L + 1) (hd' : d' < L + 1)
    (e : Basis (Fin d) K X) (e' : Basis (Fin d') K X')
    (h : (⟨⟨d, hd⟩, structConsts bR e⟩ : Σ n : Fin (L + 1), ιR → Matrix (Fin n) (Fin n) K) =
      ⟨⟨d', hd'⟩, structConsts bR e'⟩) :
    Nonempty (X ≃ₗ[R] X') := by
  rw [Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hdd : d = d' := congrArg Fin.val h1
  subst hdd
  exact iso_of_structConsts_eq bR e e' (eq_of_heq h2)

end Consts

section Iso

variable [Finite K] {ιR : Type*} [Fintype ιR] (bR : Basis ιR K R)
variable {X : Type*} [AddCommGroup X] [Module R X] [Module K X] [IsScalarTower K R X]
  [FiniteDimensional K X]

theorem finite_hom_of_fd (Z : Type*) [AddCommGroup Z] [Module R Z] [Module K Z]
    [IsScalarTower K R Z] [FiniteDimensional K Z] (X₀ : Type*) [AddCommGroup X₀] [Module R X₀]
    [Module K X₀] [IsScalarTower K R X₀] [FiniteDimensional K X₀] : Finite (X₀ →ₗ[R] Z) := by
  have : Finite X₀ := Module.finite_of_finite K
  have : Finite Z := Module.finite_of_finite K
  exact Finite.of_injective (fun f : X₀ →ₗ[R] Z => (f : X₀ → Z)) DFunLike.coe_injective

omit [Finite K] in
theorem finiteDimensional_quot (W : Submodule R X) : FiniteDimensional K (X ⧸ W) :=
  Module.Finite.of_surjective (W.mkQ.restrictScalars K) (Submodule.mkQ_surjective W)

omit [Finite K] in
theorem finrank_quot_le (W : Submodule R X) : finrank K (X ⧸ W) ≤ finrank K X :=
  LinearMap.finrank_le_finrank_of_surjective (f := W.mkQ.restrictScalars K)
    (Submodule.mkQ_surjective W)

omit [Finite K] in
theorem finrank_lt_of_lt {W W' : Submodule R X} (h : W < W') :
    finrank K W < finrank K W' :=
  Submodule.finrank_lt_finrank_of_lt (s := W.restrictScalars K) (t := W'.restrictScalars K) h

omit [Finite K] in
theorem finrank_submodule_le (W : Submodule R X) : finrank K W ≤ finrank K X :=
  Submodule.finrank_le (W.restrictScalars K)

def homQuotEquiv {Z : Type*} [AddCommGroup Z] [Module R Z] (W : Submodule R X) :
    {f : X →ₗ[R] Z // W ≤ LinearMap.ker f} ≃ (X ⧸ W →ₗ[R] Z) where
  toFun f := W.liftQ f.1 f.2
  invFun g := ⟨g ∘ₗ W.mkQ, fun x hx => by
    simp [(Submodule.Quotient.mk_eq_zero W).mpr hx]⟩
  left_inv f := Subtype.ext (W.liftQ_mkQ f.1 f.2)
  right_inv g := Submodule.linearMap_qext W (W.liftQ_mkQ _ _)

omit [Fintype ιR] in
theorem card_le_ker_eq (Y₁ Y₂ : Type*) [AddCommGroup Y₁] [Module R Y₁] [Module K Y₁]
    [IsScalarTower K R Y₁] [FiniteDimensional K Y₁] [AddCommGroup Y₂] [Module R Y₂]
    [Module K Y₂] [IsScalarTower K R Y₂] [FiniteDimensional K Y₂]
    (hdim : finrank K Y₁ = finrank K Y₂)
    (h : ∀ d ≤ finrank K X, ∀ C : ιR → Matrix (Fin d) (Fin d) K,
      rankOn K Y₁ (homMat bR C) = rankOn K Y₂ (homMat bR C))
    (W : Submodule R X) :
    Nat.card {f : X →ₗ[R] Y₁ // W ≤ LinearMap.ker f} =
      Nat.card {f : X →ₗ[R] Y₂ // W ≤ LinearMap.ker f} := by
  have := finiteDimensional_quot (K := K) W
  have := finite_hom_of_fd (K := K) (R := R) Y₁ (X ⧸ W)
  have := finite_hom_of_fd (K := K) (R := R) Y₂ (X ⧸ W)
  rw [Nat.card_congr (homQuotEquiv W), Nat.card_congr (homQuotEquiv W)]
  let e := Module.finBasisOfFinrankEq K (X ⧸ W) rfl
  have h1 := finrank_hom_add_rankOn bR (Y := Y₁) e
  have h2 := finrank_hom_add_rankOn bR (Y := Y₂) e
  rw [h _ (finrank_quot_le W), hdim] at h1
  have hf : finrank K (X ⧸ W →ₗ[R] Y₁) = finrank K (X ⧸ W →ₗ[R] Y₂) := by omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := X ⧸ W →ₗ[R] Y₁),
    Module.natCard_eq_pow_finrank (K := K) (V := X ⧸ W →ₗ[R] Y₂), hf]

theorem card_le_ker_split (Z : Type*) [AddCommGroup Z] [Module R Z] [Module K Z]
    [IsScalarTower K R Z] [FiniteDimensional K Z] [Fintype (Submodule R X)]
    (W : Submodule R X) [DecidablePred fun W' : Submodule R X => W < W'] :
    Nat.card {f : X →ₗ[R] Z // W ≤ LinearMap.ker f} =
      Nat.card {f : X →ₗ[R] Z // LinearMap.ker f = W} +
        ∑ W' ∈ Finset.univ.filter (fun W' : Submodule R X => W < W'),
          Nat.card {f : X →ₗ[R] Z // LinearMap.ker f = W'} := by
  classical
  have := finite_hom_of_fd (K := K) (R := R) Z X
  let : Fintype (X →ₗ[R] Z) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : X →ₗ[R] Z => LinearMap.ker f)
    (s := Finset.univ.filter fun f : X →ₗ[R] Z => W ≤ LinearMap.ker f)
    (t := Finset.univ.filter (fun W' : Submodule R X => W ≤ W'))
    (fun f hf => by simpa using hf)]
  have hins : Finset.univ.filter (fun W' : Submodule R X => W ≤ W') =
      insert W (Finset.univ.filter (fun W' : Submodule R X => W < W')) := by
    ext W'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact h ▸ le_rfl
      · exact h.le
  rw [hins, Finset.sum_insert (by simp)]
  have hfib : ∀ W' : Submodule R X, W ≤ W' →
      ((Finset.univ.filter fun f : X →ₗ[R] Z => W ≤ LinearMap.ker f).filter
        fun f => LinearMap.ker f = W').card =
      (Finset.univ.filter fun f : X →ₗ[R] Z => LinearMap.ker f = W').card := by
    intro W' hW'
    rw [Finset.filter_filter]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hW', h⟩
  rw [hfib W le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun W' hW' => hfib W' ?_
  exact (Finset.mem_filter.mp hW').2.le

omit [Fintype ιR] in
theorem iso_of_rank_eq {Y : Type*} [AddCommGroup Y] [Module R Y] [Module K Y]
    [IsScalarTower K R Y] [FiniteDimensional K Y] (hdim : finrank K X = finrank K Y)
    (h : ∀ d ≤ finrank K X, ∀ C : ιR → Matrix (Fin d) (Fin d) K,
      rankOn K X (homMat bR C) = rankOn K Y (homMat bR C)) :
    Nonempty (X ≃ₗ[R] Y) := by
  classical
  have : Finite X := Module.finite_of_finite K
  have : Finite (Submodule R X) :=
    Finite.of_injective (fun p : Submodule R X => (p : Set X)) SetLike.coe_injective
  let : Fintype (Submodule R X) := Fintype.ofFinite _
  have := finite_hom_of_fd (K := K) (R := R) X X
  have := finite_hom_of_fd (K := K) (R := R) Y X
  have hle := card_le_ker_eq bR X Y hdim h
  have key : ∀ n : ℕ, ∀ W : Submodule R X, finrank K X - finrank K W ≤ n →
      Nat.card {f : X →ₗ[R] X // LinearMap.ker f = W} =
        Nat.card {f : X →ₗ[R] Y // LinearMap.ker f = W} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hW
      have hX := card_le_ker_split (K := K) X W
      have hY := card_le_ker_split (K := K) Y W
      have hsum : ∑ W' ∈ Finset.univ.filter (fun W' : Submodule R X => W < W'),
            Nat.card {f : X →ₗ[R] X // LinearMap.ker f = W'} =
          ∑ W' ∈ Finset.univ.filter (fun W' : Submodule R X => W < W'),
            Nat.card {f : X →ₗ[R] Y // LinearMap.ker f = W'} := by
        refine Finset.sum_congr rfl fun W' hW' => ?_
        have hlt : W < W' := (Finset.mem_filter.mp hW').2
        have h1 := finrank_lt_of_lt (K := K) hlt
        have h2 := finrank_submodule_le (K := K) W'
        exact ih (finrank K X - finrank K W') (by omega) W' le_rfl
      have := hle W
      omega
  have h0 := key _ ⊥ le_rfl
  have hpos : 0 < Nat.card {f : X →ₗ[R] X // LinearMap.ker f = ⊥} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨LinearMap.id, LinearMap.ker_id⟩⟩, inferInstance⟩
  rw [h0] at hpos
  obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hf
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.restrictScalars K)).mp hinj
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

end Iso

end

end B0037
