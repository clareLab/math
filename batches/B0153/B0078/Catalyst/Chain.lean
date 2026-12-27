module

public import B0078.Catalyst.Degeneration
public import B0078.Pairs.NoStableDegeneration

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace KMod

lemma _root_.B0078.Rep.tri_mulVec {d₀ d₁ w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁)
    (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ) (j : Fin 3) (z : Fin (d₀ + w₀) → ℂ) :
    Rep.sumEquiv d₁ w₁ (Rep.tri u w ξ j *ᵥ z) =
      (u j *ᵥ (Rep.sumEquiv d₀ w₀ z).1 + ξ j *ᵥ (Rep.sumEquiv d₀ w₀ z).2,
        w j *ᵥ (Rep.sumEquiv d₀ w₀ z).2) := by
  rw [Rep.sumEquiv_apply, Rep.sumEquiv_apply]
  simp only [Rep.tri, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · simp [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_mulVec, Function.comp_def]
  · simp [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_mulVec, Function.comp_def]

def realize (V : KMod) {d₀ d₁ : ℕ} (b₀ : Basis (Fin d₀) ℂ V.V₀) (b₁ : Basis (Fin d₁) ℂ V.V₁) :
    Rep ℂ d₀ d₁ := fun j => LinearMap.toMatrix b₀ b₁ (V.arr j)

def isoRealize (V : KMod) {d₀ d₁ : ℕ} (b₀ : Basis (Fin d₀) ℂ V.V₀) (b₁ : Basis (Fin d₁) ℂ V.V₁) :
    Iso (Rep.toKMod (realize V b₀ b₁)) V :=
  isoOfBasis V b₀ b₁ _ fun j i => by
    simp only [realize, LinearMap.toMatrix_apply]
    exact (b₁.sum_repr _).symm

abbrev std (V : KMod) : Rep ℂ (finrank ℂ V.V₀) (finrank ℂ V.V₁) :=
  realize V (Module.finBasis ℂ V.V₀) (Module.finBasis ℂ V.V₁)

def DegK (V W : KMod) : Prop :=
  ∃ (d₀ d₁ : ℕ) (a b : Rep ℂ d₀ d₁), Nonempty (Iso (Rep.toKMod a) V) ∧
    Nonempty (Iso (Rep.toKMod b) W) ∧ Rep.Degenerates a b

lemma dims_of_iso {d₀ d₁ e₀ e₁ : ℕ} {a : Rep ℂ d₀ d₁} {a' : Rep ℂ e₀ e₁}
    (e : Iso (Rep.toKMod a) (Rep.toKMod a')) : d₀ = e₀ ∧ d₁ = e₁ := by
  have h₀ := e.e₀.finrank_eq
  have h₁ := e.e₁.finrank_eq
  simp only [Rep.toKMod, Module.finrank_fin_fun] at h₀ h₁
  exact ⟨h₀, h₁⟩

theorem DegK.toRep {V W : KMod} (h : DegK V W) {e₀ e₁ : ℕ} (a' b' : Rep ℂ e₀ e₁)
    (ea : Iso (Rep.toKMod a') V) (eb : Iso (Rep.toKMod b') W) : Rep.Degenerates a' b' := by
  obtain ⟨d₀, d₁, a, b, ⟨ia⟩, ⟨ib⟩, hab⟩ := h
  obtain ⟨h₀, h₁⟩ := dims_of_iso (ia.trans ea.symm)
  subst h₀ h₁
  exact hab.of_iso (ia.trans ea.symm) (ib.trans eb.symm)

theorem DegK.refl (V : KMod) : DegK V V :=
  ⟨_, _, std V, std V, ⟨isoRealize V _ _⟩, ⟨isoRealize V _ _⟩, Rep.Degenerates.refl _⟩

theorem DegK.trans {U V W : KMod} (h₁ : DegK U V) (h₂ : DegK V W) : DegK U W := by
  obtain ⟨d₀, d₁, a, b, ⟨ia⟩, ⟨ib⟩, hab⟩ := h₁
  obtain ⟨e₀, e₁, b', c, ⟨ib'⟩, ⟨ic⟩, hbc⟩ := h₂
  obtain ⟨h₀, h₁⟩ := dims_of_iso (ib'.trans ib.symm)
  subst h₀ h₁
  exact ⟨_, _, a, c, ⟨ia⟩, ⟨ic⟩, hab.trans (hbc.of_iso (ib'.trans ib.symm) (Iso.refl _))⟩

theorem DegK.congr {V V' W W' : KMod} (h : DegK V W) (eV : Iso V V') (eW : Iso W W') :
    DegK V' W' := by
  obtain ⟨d₀, d₁, a, b, ⟨ia⟩, ⟨ib⟩, hab⟩ := h
  exact ⟨_, _, a, b, ⟨ia.trans eV⟩, ⟨ib.trans eW⟩, hab⟩

theorem DegK.sumRight {V W : KMod} (h : DegK V W) (Z : KMod) : DegK (sum V Z) (sum W Z) := by
  obtain ⟨d₀, d₁, a, b, ⟨ia⟩, ⟨ib⟩, hab⟩ := h
  exact ⟨_, _, a.sum (std Z), b.sum (std Z),
    ⟨(Rep.isoSum _ _).trans (ia.sumCongr (isoRealize Z _ _))⟩,
    ⟨(Rep.isoSum _ _).trans (ib.sumCongr (isoRealize Z _ _))⟩, hab.sum _⟩

def Iso.sumComm (V W : KMod) : Iso (sum V W) (sum W V) where
  e₀ := LinearEquiv.prodComm ℂ _ _
  e₁ := LinearEquiv.prodComm ℂ _ _
  comm _j := LinearMap.ext fun _x => rfl

theorem DegK.sumLeft {V W : KMod} (h : DegK V W) (Z : KMod) : DegK (sum Z V) (sum Z W) :=
  (h.sumRight Z).congr (Iso.sumComm _ _) (Iso.sumComm _ _)

lemma equivFun_symm_mulVec {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {m n : ℕ} (b : Basis (Fin m) ℂ M) (b' : Basis (Fin n) ℂ N) (f : M →ₗ[ℂ] N) (c : Fin m → ℂ) :
    b'.equivFun.symm (LinearMap.toMatrix b b' f *ᵥ c) = f (b.equivFun.symm c) := by
  conv_lhs => rw [show c = b.equivFun (b.equivFun.symm c) from (b.equivFun.apply_symm_apply c).symm]
  rw [Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, ← Basis.equivFun_apply,
    LinearEquiv.symm_apply_apply]

theorem DegK.of_ses {U V W : KMod} (s : SES U V W) : DegK V (sum U W) := by
  classical
  obtain ⟨s₀, hs₀⟩ := s.p.f₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s.surj₀)
  obtain ⟨s₁, hs₁⟩ := s.p.f₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s.surj₁)
  obtain ⟨t₀, ht₀⟩ := s.i.f₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr s.inj₀)
  obtain ⟨t₁, ht₁⟩ := s.i.f₁.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr s.inj₁)
  have hps₀ : ∀ y, s.p.f₀ (s₀ y) = y := fun y => congrArg (· y) hs₀
  have hps₁ : ∀ y, s.p.f₁ (s₁ y) = y := fun y => congrArg (· y) hs₁
  have hti₀ : ∀ x, t₀ (s.i.f₀ x) = x := fun x => congrArg (· x) ht₀
  have hti₁ : ∀ x, t₁ (s.i.f₁ x) = x := fun x => congrArg (· x) ht₁
  have hpi₀ : ∀ x, s.p.f₀ (s.i.f₀ x) = 0 := fun x => (s.exact₀ _).mpr ⟨x, rfl⟩
  have hpi₁ : ∀ x, s.p.f₁ (s.i.f₁ x) = 0 := fun x => (s.exact₁ _).mpr ⟨x, rfl⟩
  let r₀ : V.V₀ →ₗ[ℂ] U.V₀ := t₀ ∘ₗ (LinearMap.id - s₀ ∘ₗ s.p.f₀)
  let r₁ : V.V₁ →ₗ[ℂ] U.V₁ := t₁ ∘ₗ (LinearMap.id - s₁ ∘ₗ s.p.f₁)
  have hdec₀ : ∀ v, s.i.f₀ (r₀ v) + s₀ (s.p.f₀ v) = v := by
    intro v
    obtain ⟨x, hx⟩ := (s.exact₀ (v - s₀ (s.p.f₀ v))).mp (by simp [hps₀])
    simp only [r₀, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [← hx, hti₀, hx]; abel
  have hdec₁ : ∀ v, s.i.f₁ (r₁ v) + s₁ (s.p.f₁ v) = v := by
    intro v
    obtain ⟨x, hx⟩ := (s.exact₁ (v - s₁ (s.p.f₁ v))).mp (by simp [hps₁])
    simp only [r₁, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [← hx, hti₁, hx]; abel
  have hri₀ : ∀ x, r₀ (s.i.f₀ x) = x := fun x => by simp [r₀, hpi₀, hti₀]
  have hri₁ : ∀ x, r₁ (s.i.f₁ x) = x := fun x => by simp [r₁, hpi₁, hti₁]
  have hrs₀ : ∀ y, r₀ (s₀ y) = 0 := fun y => by simp [r₀, hps₀]
  have hrs₁ : ∀ y, r₁ (s₁ y) = 0 := fun y => by simp [r₁, hps₁]
  let φ₀ : (U.V₀ × W.V₀) ≃ₗ[ℂ] V.V₀ := LinearEquiv.ofLinearMap (LinearMap.coprod s.i.f₀ s₀)
    (LinearMap.prod r₀ s.p.f₀) (LinearMap.ext fun v => by simp [hdec₀])
    (LinearMap.ext fun x => by ext <;> simp [hri₀, hrs₀, hpi₀, hps₀])
  let φ₁ : (U.V₁ × W.V₁) ≃ₗ[ℂ] V.V₁ := LinearEquiv.ofLinearMap (LinearMap.coprod s.i.f₁ s₁)
    (LinearMap.prod r₁ s.p.f₁) (LinearMap.ext fun v => by simp [hdec₁])
    (LinearMap.ext fun x => by ext <;> simp [hri₁, hrs₁, hpi₁, hps₁])
  let bU₀ := Module.finBasis ℂ U.V₀
  let bU₁ := Module.finBasis ℂ U.V₁
  let bW₀ := Module.finBasis ℂ W.V₀
  let bW₁ := Module.finBasis ℂ W.V₁
  let ξ : Fin 3 → Matrix (Fin (finrank ℂ U.V₁)) (Fin (finrank ℂ W.V₀)) ℂ :=
    fun j => LinearMap.toMatrix bW₀ bU₁ (r₁ ∘ₗ V.arr j ∘ₗ s₀)
  let e₀ := (Rep.sumEquiv _ _).trans ((bU₀.equivFun.symm.prodCongr bW₀.equivFun.symm).trans φ₀)
  let e₁ := (Rep.sumEquiv _ _).trans ((bU₁.equivFun.symm.prodCongr bW₁.equivFun.symm).trans φ₁)
  have hcomm : ∀ j, (e₁ : _ →ₗ[ℂ] V.V₁) ∘ₗ
      (Rep.toKMod (Rep.tri (realize U bU₀ bU₁) (realize W bW₀ bW₁) ξ)).arr j =
      V.arr j ∘ₗ (e₀ : _ →ₗ[ℂ] V.V₀) := by
    intro j
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₀, e₁, LinearEquiv.trans_apply,
      Rep.toKMod, Matrix.toLin'_apply]
    rw [Rep.tri_mulVec]
    simp only [LinearEquiv.prodCongr_apply, realize, ξ, map_add, equivFun_symm_mulVec]
    set x := bU₀.equivFun.symm (Rep.sumEquiv _ _ z).1
    set y := bW₀.equivFun.symm (Rep.sumEquiv _ _ z).2
    show s.i.f₁ (U.arr j x + r₁ (V.arr j (s₀ y))) + s₁ (W.arr j y) =
      V.arr j (s.i.f₀ x + s₀ y)
    have hc : s.i.f₁ (U.arr j x) = V.arr j (s.i.f₀ x) := congrArg (· x) (s.i.comm j)
    have hp : s.p.f₁ (V.arr j (s₀ y)) = W.arr j y := by
      have := congrArg (· (s₀ y)) (s.p.comm j)
      simp only [LinearMap.comp_apply] at this
      rw [this, hps₀]
    rw [map_add, map_add, hc, ← hp, add_assoc, hdec₁]
  exact ⟨_, _, Rep.tri (realize U bU₀ bU₁) (realize W bW₀ bW₁) ξ,
    (realize U bU₀ bU₁).sum (realize W bW₀ bW₁), ⟨⟨e₀, e₁, hcomm⟩⟩,
    ⟨(Rep.isoSum _ _).trans ((isoRealize U _ _).sumCongr (isoRealize W _ _))⟩,
    Rep.degenerates_tri _ _ _⟩

open Curve in
theorem DegK.step (i : ℕ) :
    DegK (sum Mk (F (divChain vp i))) (sum Nk (F (divChain vp (i + 1)))) := by
  obtain ⟨s₁⟩ := ses₁ vp i
  obtain ⟨s₂⟩ := ses₂ vp i
  have h1 := (DegK.of_ses s₁).sumLeft (F 0)
  have h2 := (DegK.of_ses s₂).sumRight (F (divN₁ vp))
  have h1' := h1.congr (Iso.sumAssoc _ _ _).symm (Iso.sumAssoc _ _ _).symm
  refine h1'.trans (h2.congr (Iso.refl _) ?_)
  exact (Iso.sumComm _ _).trans (Iso.sumAssoc _ _ _).symm

open Curve in
theorem DegK.chain (i : ℕ) : (k : ℕ) →
    DegK (sum (copies k Mk) (F (divChain vp i))) (sum (copies k Nk) (F (divChain vp (i + k))))
  | 0 => DegK.refl _
  | k + 1 => by
    have ih := (DegK.chain i k).sumLeft Mk
    have st := (DegK.step (i + k)).sumLeft (copies k Nk)
    have e1 : Iso (sum (copies (k + 1) Mk) (F (divChain vp i)))
        (sum Mk (sum (copies k Mk) (F (divChain vp i)))) :=
      (((Iso.sumComm _ _).sumCongr (Iso.refl _))).trans (Iso.sumAssoc _ _ _)
    have e2 : Iso (sum Mk (sum (copies k Nk) (F (divChain vp (i + k)))))
        (sum (copies k Nk) (sum Mk (F (divChain vp (i + k))))) :=
      ((Iso.sumAssoc _ _ _).symm.trans ((Iso.sumComm _ _).sumCongr (Iso.refl _))).trans
        (Iso.sumAssoc _ _ _)
    have e3 : Iso (sum (copies k Nk) (sum Nk (F (divChain vp (i + k + 1)))))
        (sum (copies (k + 1) Nk) (F (divChain vp (i + (k + 1))))) := (Iso.sumAssoc _ _ _).symm
    exact (ih.congr e1.symm e2).trans (st.congr (Iso.refl _) e3)

end KMod

end

end B0078
