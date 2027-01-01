module

public import B0198.Galois.PairForms
public import B0198.Criteria.Selmer.LatticeBasis

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

structure Splitting (n : ℕ) (e : Module.End ℚ_[2] (Space n)) where
  dim : ℕ
  incl : Space dim →ₗ[ℚ_[2]] Space n
  proj : Space n →ₗ[ℚ_[2]] Space dim
  proj_incl : ∀ y, proj (incl y) = y
  incl_proj : ∀ x, incl (proj x) = e x

namespace Splitting

variable {n : ℕ} {e : Module.End ℚ_[2] (Space n)} (s : Splitting n e)

theorem incl_injective : Function.Injective s.incl := fun y y' h => by
  rw [← s.proj_incl y, h, s.proj_incl]

theorem apply_incl (y : Space s.dim) : e (s.incl y) = s.incl y := by
  rw [← s.incl_proj, s.proj_incl]

theorem proj_apply (x : Space n) : s.proj (e x) = s.proj x := by
  rw [← s.incl_proj, s.proj_incl]

theorem exists_splitting (he : e * e = e) (T : Set (Space n))
    (hT : ∃ M : Space n ≃ₗ[ℚ_[2]] Space n, T = M '' integralPoints n) :
    ∃ s : Splitting n e, ∀ y, s.incl y ∈ T ↔ y ∈ integralPoints s.dim := by
  obtain ⟨M, rfl⟩ := hT
  let W := LinearMap.range e
  have hfix : ∀ w ∈ W, e w = w := by
    rintro _ ⟨v, rfl⟩
    rw [← mul_apply_eq_comp, he]
  have hT0 : (0 : Space n) ∈ M '' integralPoints n := ⟨0, fun i => by simp, map_zero M⟩
  have hTadd : ∀ x ∈ M '' integralPoints n, ∀ y ∈ M '' integralPoints n,
      x + y ∈ M '' integralPoints n := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun i => (PadicInt.mem_subring_iff 2).mp (add_mem
      ((PadicInt.mem_subring_iff 2).mpr (hx i)) ((PadicInt.mem_subring_iff 2).mpr (hy i))),
      map_add M x y⟩
  have hTsmul : ∀ q : ℚ_[2], ‖q‖ ≤ 1 → ∀ x ∈ M '' integralPoints n,
      q • x ∈ M '' integralPoints n := by
    rintro q hq _ ⟨x, hx, rfl⟩
    refine ⟨q • x, fun i => ?_, map_smul M q x⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul hq (hx i) (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  let Λ : Set W := {w | (w : Space n) ∈ M '' integralPoints n}
  have h0 : (0 : W) ∈ Λ := hT0
  have hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ := fun x hx y hy => hTadd _ hx _ hy
  have hsmul : ∀ q : ℚ_[2], ‖q‖ ≤ 1 → ∀ x ∈ Λ, q • x ∈ Λ := fun q hq x hx => hTsmul q hq _ hx
  have hbdd : ∀ ℓ : W →ₗ[ℚ_[2]] ℚ_[2], ∃ N : ℝ, ∀ x ∈ Λ, ‖ℓ x‖ ≤ N := by
    intro ℓ
    let ℓ' := ℓ ∘ₗ e.rangeRestrict
    have hℓ : ∀ w : W, ℓ' w = ℓ w := fun w => by
      simp only [ℓ', LinearMap.comp_apply]
      congr 1
      exact Subtype.ext (hfix w w.2)
    refine ⟨∑ i, ‖ℓ' (M fun j => if i = j then (1 : ℚ_[2]) else 0)‖, fun x hx => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hx
    rw [← hℓ, ← hzx, pi_eq_sum_univ z, map_sum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz i)
  have habs : ∀ x : W, ∃ k : ℕ, (2 : ℚ_[2]) ^ k • x ∈ Λ := by
    intro x
    obtain ⟨N, hN⟩ := B0198.Criteria.exists_pow_mul_le_one (M.symm (x : Space n))
    refine ⟨N, (2 : ℚ_[2]) ^ N • M.symm (x : Space n), fun i => hN i, ?_⟩
    rw [map_smul, M.apply_symm_apply]
    rfl
  obtain ⟨m, κ, hκ, hli, hrep, hspan⟩ :=
    B0198.Criteria.exists_lattice_basis Λ h0 hadd hsmul hbdd habs
  let b : Module.Basis (Fin m) ℚ_[2] W := Module.Basis.mk hli fun x _ => by
    obtain ⟨q, rfl⟩ := hspan x
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hb : ∀ y, b.equivFun.symm y = ∑ j, y j • κ j := fun y => by
    rw [Module.Basis.equivFun_symm_apply]
    simp [b]
  have hrr : ∀ w : W, e.rangeRestrict (w : Space n) = w := fun w =>
    Subtype.ext (hfix w w.2)
  refine ⟨⟨m, W.subtype ∘ₗ b.equivFun.symm.toLinearMap, b.equivFun.toLinearMap ∘ₗ e.rangeRestrict,
    fun y => ?_, fun x => ?_⟩, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, hrr,
      LinearEquiv.apply_symm_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    constructor
    · intro hy
      obtain ⟨t, ht, htw⟩ := hrep (b.equivFun.symm y) hy
      rw [← hb] at htw
      rw [b.equivFun.symm.injective htw]
      exact ht
    · intro hy
      change b.equivFun.symm y ∈ Λ
      rw [hb]
      exact Finset.sum_induction _ (· ∈ Λ) (fun a b ha hb => hadd a ha b hb) h0
        fun j _ => hsmul _ (hy j) _ (hκ j)

section Representation

variable {G : Type} [Group G] (ρ : Representation ℚ_[2] G (Space n))
  (hρ : ∀ g x, e (ρ g x) = ρ g (e x))

def rep : Representation ℚ_[2] G (Space s.dim) where
  toFun g := s.proj ∘ₗ ρ g ∘ₗ s.incl
  map_one' := LinearMap.ext fun y => by simp [s.proj_incl]
  map_mul' g h := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, map_mul, s.incl_proj, hρ,
      s.apply_incl]

theorem rep_apply (g : G) (y : Space s.dim) :
    s.rep ρ hρ g y = s.proj (ρ g (s.incl y)) := rfl

theorem incl_rep (g : G) (y : Space s.dim) : s.incl (s.rep ρ hρ g y) = ρ g (s.incl y) := by
  rw [rep_apply, s.incl_proj, hρ, s.apply_incl]

theorem proj_rep (g : G) (x : Space n) : s.proj (ρ g x) = s.rep ρ hρ g (s.proj x) := by
  rw [rep_apply, s.incl_proj, ← hρ, s.proj_apply]

theorem semisimple (hs : Semisimple ρ) : Semisimple (s.rep ρ hρ) := by
  intro W hW
  let Y := W.map s.incl ⊔ LinearMap.ker s.proj
  have hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y := by
    intro g x hx
    obtain ⟨y, hy, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    rw [map_add]
    refine Submodule.add_mem_sup (Submodule.mem_map.mpr ⟨_, hW g w hw, s.incl_rep ρ hρ g w⟩) ?_
    rw [LinearMap.mem_ker, s.proj_rep ρ hρ, LinearMap.mem_ker.mp hk, map_zero]
  obtain ⟨X, hYX, hX⟩ := hs Y hY
  refine ⟨X.map s.proj, ?_, fun g y hy => ?_⟩
  · refine ⟨Submodule.disjoint_def.mpr fun y hy hy' => ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy'
      have hxY : x ∈ Y := by
        have : x = s.incl (s.proj x) + (x - s.incl (s.proj x)) := by abel
        rw [this]
        refine Submodule.add_mem_sup (Submodule.mem_map_of_mem hy) ?_
        rw [LinearMap.mem_ker, map_sub, s.proj_incl, sub_self]
      have := Submodule.disjoint_def.mp hYX.1 x hxY hx
      rw [this, map_zero]
    · refine eq_top_iff.mpr fun y _ => ?_
      have hyX : s.incl y ∈ Y ⊔ X := by
        rw [codisjoint_iff.mp hYX.2]
        exact Submodule.mem_top
      obtain ⟨u, hu, x, hx, hux⟩ := Submodule.mem_sup.mp hyX
      obtain ⟨w, hw, k, hk, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
      have := congrArg s.proj hux
      rw [map_add, map_add, s.proj_incl, s.proj_incl, LinearMap.mem_ker.mp hk, add_zero] at this
      rw [← this]
      exact Submodule.add_mem_sup hw' (Submodule.mem_map_of_mem hx)
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [← s.proj_rep ρ hρ]
    exact Submodule.mem_map_of_mem (hX g x hx)

end Representation

section Galois

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
  (hρ : ∀ g x, e (ρ g x) = ρ g (e x))

omit [NumberField F] [IsAlgClosure F L] in
theorem continuous_rep (h : Continuous fun p : Gal(L/F) × Space n => ρ p.1 p.2) :
    Continuous fun p : Gal(L/F) × Space s.dim => s.rep ρ hρ p.1 p.2 :=
  (continuous_space s.proj).comp
    (h.comp (continuous_fst.prodMk ((continuous_space s.incl).comp continuous_snd)))

omit [IsAlgClosure F L] in
theorem unramified_rep {S : Finset (PrimeIdeal F)} (h : UnramifiedOutside L ρ S) :
    UnramifiedOutside L (s.rep ρ hρ) S := fun p hp P hP hPp g hg =>
  LinearMap.ext fun y => by simp [rep_apply, h p hp P hP hPp g hg, s.proj_incl]

omit [IsAlgClosure F L] in
theorem frobenius_rep {S : Finset (PrimeIdeal F)} (h : NoFrobeniusSigns L ρ S) :
    NoFrobeniusSigns L (s.rep ρ hρ) S := by
  intro p hp P hP hPp φ hφ y hy
  have h0 : s.incl y = 0 := h p hp P hP hPp φ hφ _ (by
    rcases hy with e1 | e1
    · left
      rw [← s.incl_rep ρ hρ, e1]
    · right
      rw [← s.incl_rep ρ hρ, e1, map_neg])
  rw [← s.proj_incl y, h0, map_zero]

omit [IsAlgClosure F L] in
theorem localTwist_commute {m : ℕ} {σ : Representation ℚ_[2] Gal(L/F) (Space m)}
    {f : Space n →ₗ[ℚ_[2]] Space m} (hf : ∀ g x, f (ρ g x) = σ g (f x)) (v : Place F)
    (ψ : decomposition L v →* ℤˣ) (d : decomposition L v) (x : Space n) :
    f (localTwist L ρ v ψ d x) = localTwist L σ v ψ d (f x) :=
  twist_intertwine (ρ := fun d : decomposition L v => ρ d)
    (σ := fun d : decomposition L v => σ d) (fun d x => hf d x) ψ d x

omit [IsAlgClosure F L] in
theorem proj_localTwist (v : Place F) (ψ : decomposition L v →* ℤˣ) (d : decomposition L v)
    (x : Space n) :
    s.proj (localTwist L ρ v ψ d x) = localTwist L (s.rep ρ hρ) v ψ d (s.proj x) :=
  localTwist_commute ρ (s.proj_rep ρ hρ) v ψ d x

omit [IsAlgClosure F L] in
theorem incl_localTwist (v : Place F) (ψ : decomposition L v →* ℤˣ) (d : decomposition L v)
    (y : Space s.dim) :
    s.incl (localTwist L (s.rep ρ hρ) v ψ d y) = localTwist L ρ v ψ d (s.incl y) :=
  localTwist_commute (s.rep ρ hρ) (s.incl_rep ρ hρ) v ψ d y

def conditions (C : LocalConditions L ρ) : LocalConditions L (s.rep ρ hρ) := fun v ψ =>
  (C v ψ).map (h1Map _ _ s.proj (continuous_space _) (s.proj_localTwist ρ hρ v ψ))

omit [IsAlgClosure F L] in
theorem localMap_proj (C : LocalConditions L ρ) :
    LocalMap ρ (s.rep ρ hρ) s.proj C (s.conditions ρ hρ C) := by
  intro v ψ u w huw hu
  have : w = cocycleMap _ _ s.proj (continuous_space _) (s.proj_localTwist ρ hρ v ψ) u :=
    Subtype.ext (funext huw)
  rw [this]
  exact Submodule.mem_map_of_mem hu

omit [IsAlgClosure F L] in
theorem mem_of_mem_conditions {C : LocalConditions L ρ} (hC : EquivariantStable ρ C)
    {v : Place F} {ψ : decomposition L v →* ℤˣ} {f : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (u : cocycles (localTwist L (s.rep ρ hρ) v ψ))
    (w : cocycles (localTwist L ρ v ψ)) (hw : ∀ d, w.1 d = f (s.incl (u.1 d)))
    (hu : Submodule.Quotient.mk u ∈ s.conditions ρ hρ C v ψ) :
    Submodule.Quotient.mk w ∈ C v ψ := by
  obtain ⟨c, hc, hcu⟩ := Submodule.mem_map.mp hu
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [h1Map_mk] at hcu
  obtain ⟨x, hx⟩ := (mk_eq_mk_iff _ _ _).mp hcu
  have hfe : ∀ g x, (f * e) (ρ g x) = ρ g ((f * e) x) := fun g x => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hρ, hf]
  let w' := cocycleMap (localTwist L ρ v ψ) (localTwist L ρ v ψ) (f * e) (continuous_space _)
    (localTwist_commute ρ hfe v ψ) z
  have hw' : Submodule.Quotient.mk w' ∈ C v ψ := hC _ hfe v ψ z w' (fun _ => rfl) hc
  have : (Submodule.Quotient.mk w' : H1 (localTwist L ρ v ψ)) = Submodule.Quotient.mk w := by
    refine (mk_eq_mk_iff _ _ _).mpr ⟨f (s.incl x), fun d => ?_⟩
    have h1 := hx d
    rw [cocycleMap_apply] at h1
    have h2 := congrArg (fun y => f (s.incl y)) h1
    simp only [map_sub] at h2
    rw [s.incl_localTwist ρ hρ, localTwist_commute ρ hf] at h2
    rw [cocycleMap_apply, hw, mul_apply_eq_comp, ← s.incl_proj]
    exact h2
  rw [← this]
  exact hw'

omit [IsAlgClosure F L] in
theorem localMap_incl {C : LocalConditions L ρ} (hC : EquivariantStable ρ C) :
    LocalMap (s.rep ρ hρ) ρ s.incl (s.conditions ρ hρ C) C := fun _ _ u w huw hu =>
  s.mem_of_mem_conditions ρ hρ hC (f := 1) (fun _ _ => rfl) u w (fun d => huw d) hu

omit [IsAlgClosure F L] in
theorem equivariantStable_conditions {C : LocalConditions L ρ} (hC : EquivariantStable ρ C) :
    EquivariantStable (s.rep ρ hρ) (s.conditions ρ hρ C) := by
  intro f hf v ψ u w huw hu
  let f' := s.incl ∘ₗ f ∘ₗ s.proj
  have hf' : ∀ g x, f' (ρ g x) = ρ g (f' x) := fun g x => by
    simp only [f', LinearMap.comp_apply, s.proj_rep ρ hρ, hf, s.incl_rep ρ hρ]
  have hfi : ∀ g y, (f' ∘ₗ s.incl) (s.rep ρ hρ g y) = ρ g ((f' ∘ₗ s.incl) y) := fun g y => by
    show f' (s.incl (s.rep ρ hρ g y)) = ρ g (f' (s.incl y))
    rw [s.incl_rep ρ hρ, hf']
  let w' := cocycleMap (localTwist L (s.rep ρ hρ) v ψ) (localTwist L ρ v ψ) (f' ∘ₗ s.incl)
    (continuous_space _) (localTwist_commute (s.rep ρ hρ) hfi v ψ) u
  have hw' := s.mem_of_mem_conditions ρ hρ hC hf' u w' (fun _ => rfl) hu
  have : w = cocycleMap _ _ s.proj (continuous_space _) (s.proj_localTwist ρ hρ v ψ) w' :=
    Subtype.ext (funext fun d => by
      rw [huw, cocycleMap_apply, cocycleMap_apply]
      simp only [f', LinearMap.comp_apply, s.proj_incl])
  rw [this]
  exact Submodule.mem_map_of_mem hw'

omit [IsAlgClosure F L] in
theorem isotropic {S : Finset (PrimeIdeal F)} {C : LocalConditions L ρ}
    (hC : EquivariantStable ρ C) {β : LinearMap.BilinForm ℚ_[2] (Space n)} {T : Set (Space n)}
    (hT : IsStableLattice ρ T) {c : ℚ_[2]} (hc : c ≠ 0) (hint : ∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1)
    (hcup : ∀ v : Place F, IsOld S v → ∀ (ψ : decomposition L v →* ℤˣ)
      (u w : cocycles (localTwist L ρ v ψ)), (∀ d, u.1 d ∈ T) → (∀ d, w.1 d ∈ T) →
      Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition L v → ZMod (2 ^ k), IsLocallyConstant b ∧
        ∀ g h, reduction k (c * β (u.1 g) (localTwist L ρ v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomic L g.val) * b h - b (g * h))
    (hsT : ∀ y, s.incl y ∈ T ↔ y ∈ integralPoints s.dim) {f : Module.End ℚ_[2] (Space n)}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (hfT : ∀ x ∈ T, f x ∈ T)
    (β' : LinearMap.BilinForm ℚ_[2] (Space s.dim))
    (hβ' : ∀ x y, β' x y = β (f (s.incl x)) (s.incl y)) :
    Isotropic L (s.rep ρ hρ) S (s.conditions ρ hρ C) β' := by
  have hid : integralPoints s.dim = LinearEquiv.refl ℚ_[2] (Space s.dim) '' integralPoints s.dim :=
    Set.ext fun x => ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rw [← hyx]; exact hy⟩
  refine ⟨integralPoints s.dim, ⟨⟨LinearEquiv.refl _ _, hid⟩, fun g y hy => ?_⟩, c, hc,
    fun x hx y hy => ?_, ?_⟩
  · rw [← hsT, s.incl_rep ρ hρ]
    exact hT.2 g _ ((hsT y).mpr hy)
  · rw [hβ']
    exact hint _ (hfT _ ((hsT x).mpr hx)) _ ((hsT y).mpr hy)
  · intro v hv ψ u w hu hw hcu hcw k hk
    have hfi : ∀ g y, (f ∘ₗ s.incl) (s.rep ρ hρ g y) = ρ g ((f ∘ₗ s.incl) y) := fun g y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, s.incl_rep ρ hρ, hf]
    let u' := cocycleMap _ _ (f ∘ₗ s.incl) (continuous_space _)
      (localTwist_commute (s.rep ρ hρ) hfi v ψ) u
    let w' := cocycleMap _ _ s.incl (continuous_space _) (s.incl_localTwist ρ hρ v ψ) w
    have hu' : Submodule.Quotient.mk u' ∈ C v ψ :=
      s.mem_of_mem_conditions ρ hρ hC hf u u' (fun _ => rfl) hcu
    have hw' : Submodule.Quotient.mk w' ∈ C v ψ :=
      s.mem_of_mem_conditions ρ hρ hC (f := 1) (fun _ _ => rfl) w w' (fun _ => rfl) hcw
    obtain ⟨b, hb, hbeq⟩ := hcup v hv ψ u' w' (fun d => hfT _ ((hsT _).mpr (hu d)))
      (fun d => (hsT _).mpr (hw d)) hu' hw' k hk
    refine ⟨b, hb, fun g h => ?_⟩
    rw [hβ', s.incl_localTwist ρ hρ]
    exact hbeq g h

end Galois

end Splitting

end B0204
