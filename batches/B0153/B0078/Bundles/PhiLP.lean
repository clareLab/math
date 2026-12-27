module

public import B0078.Bundles.Phi
public import B0078.Bundles.Bounds

@[expose] public section

open Module Function

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod

variable {U V W : KMod}

instance instAddCommGroupΩV (V : KMod) : AddCommGroup ↥(ΩV V) := Submodule.addCommGroup (ΩV V)

abbrev Idx (V : KMod) : Type := Fin (finrank ℂ V.V₀) ⊕ Fin (finrank ℂ V.V₁)

def evB (V : KMod) : ΩV V →ₗ[K] (Idx V → K) where
  toFun ω := Sum.elim (fun k => ω.1.1 (Module.finBasis ℂ V.V₀ k))
    (fun k => ω.1.2 (Module.finBasis ℂ V.V₁ k))
  map_add' ω ω' := by funext x; cases x <;> rfl
  map_smul' c ω := by funext x; cases x <;> rfl

lemma evB_injective (V : KMod) : Injective (evB V) := by
  intro ω ω' h
  apply Subtype.ext
  apply Prod.ext
  · exact (Module.finBasis ℂ V.V₀).ext fun k => congrFun h (Sum.inl k)
  · exact (Module.finBasis ℂ V.V₁).ext fun k => congrFun h (Sum.inr k)

instance (V : KMod) : FiniteDimensional K (ΩV V) :=
  FiniteDimensional.of_injective (evB V) (evB_injective V)

instance instFreeΩV (V : KMod) : Module.Free K ↥(ΩV V) := Module.Free.of_divisionRing K _

lemma evB_mem_of_PV {ω : ΩV V} (h : ω ∈ PV V) (j : Idx V) : evB V ω j ∈ Paff 0 := by
  cases j with
  | inl k => exact h.1 _
  | inr k => exact h.2 _

lemma evB_mem_of_ΛV {ω : ΩV V} (h : ω ∈ ΛV V) (j : Idx V) : evB V ω j ∈ Λinf (9 • oD) := by
  cases j with
  | inl k => exact LS_mono _ (nsmul_le_nsmul_left oD_nonneg (by norm_num)) (h.1 _)
  | inr k => exact h.2 _

theorem exists_bounds (V : KMod) :
    ∃ D : Divisor, LatticeBounds (Module.finBasis K (ΩV V)).equivFun D (PV V) (ΛV V) := by
  classical
  set bΩ := Module.finBasis K (ΩV V) with hbΩ
  obtain ⟨g, hg⟩ := (evB V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (evB_injective V))
  set c : Fin (finrank K (ΩV V)) → Idx V → K := fun i j =>
    bΩ.equivFun (g (fun j' => if j = j' then 1 else 0)) i with hc
  obtain ⟨D₁, hD₁, h₁⟩ := exists_bound fun ij : Fin (finrank K (ΩV V)) × Idx V => c ij.1 ij.2
  have hval : ∀ i, ∃ D : Divisor, 0 ≤ D ∧ (∀ v, (bΩ i).1.1 v ∈ L D) ∧
      ∀ w, (bΩ i).1.2 w ∈ L D := by
    intro i
    obtain ⟨Da, hDa, ha⟩ := exists_bound_linearMap (bΩ i).1.1
    obtain ⟨Db, hDb, hb⟩ := exists_bound_linearMap (bΩ i).1.2
    exact ⟨Da + Db, add_nonneg hDa hDb, fun v => L_mono (le_add_of_nonneg_right hDb) (ha v),
      fun w => L_mono (le_add_of_nonneg_left hDa) (hb w)⟩
  choose Dv hDv hva hvb using hval
  set D₂ : Divisor := ∑ i, Dv i with hD₂def
  have hD₂ : ∀ i, Dv i ≤ D₂ := fun i =>
    Finset.single_le_sum (f := Dv) (fun j _ => hDv j) (Finset.mem_univ i)
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun i _ => hDv i
  have h9 : (0 : Divisor) ≤ 9 • oD := nsmul_nonneg oD_nonneg 9
  set D : Divisor := D₁ + D₂ + 9 • oD with hDdef
  have hDvD : ∀ i, Dv i ≤ D := fun i =>
    (hD₂ i).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left hD₁) h9)
  have hlow : ∀ i, -D + Dv i ≤ 0 := fun i => by rw [neg_add_nonpos_iff]; exact hDvD i
  have hlow6 : ∀ i, -D + Dv i ≤ 6 • oD := fun i =>
    (hlow i).trans (nsmul_nonneg oD_nonneg 6)
  have hlow9 : ∀ i, -D + Dv i ≤ 9 • oD := fun i => (hlow i).trans h9
  have hup : 0 + D₁ ≤ D := by
    rw [zero_add]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hD₂0) h9
  have hup9 : 9 • oD + D₁ ≤ D := by
    rw [hDdef, add_comm (D₁ + D₂)]; gcongr; exact le_add_of_nonneg_right hD₂0
  have hcoord : ∀ ω i, bΩ.equivFun ω i = ∑ j, evB V ω j * c i j := by
    intro ω i
    have h1 : g (evB V ω) = ω := by rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    have := LinearMap.pi_apply_eq_sum_univ
      (LinearMap.proj i ∘ₗ (bΩ.equivFun : ΩV V →ₗ[K] (Fin (finrank K (ΩV V)) → K)) ∘ₗ g)
      (evB V ω)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe, h1,
      smul_eq_mul] at this
    rw [this]
  have hω : ∀ ω : ΩV V, (∀ v, ω.1.1 v = ∑ i, bΩ.equivFun ω i * (bΩ i).1.1 v) ∧
      ∀ w, ω.1.2 w = ∑ i, bΩ.equivFun ω i * (bΩ i).1.2 w := by
    intro ω
    have h := bΩ.sum_equivFun ω
    constructor
    · intro v
      conv_lhs => rw [← h]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Prod.fst_sum, Prod.smul_fst,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    · intro w
      conv_lhs => rw [← h]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Prod.snd_sum, Prod.smul_snd,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨D, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ω hω'
    refine ⟨fun v => ?_, fun w => ?_⟩
    · rw [(hω ω).1 v]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hva i v)))
    · rw [(hω ω).2 w]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hvb i w)))
  · intro ω hω' i
    rw [hcoord ω i]
    exact Submodule.sum_mem _ fun j _ =>
      LS_mono _ hup (mul_mem_LS (evB_mem_of_PV hω' j) (mem_LS_of_mem_L (h₁ (i, j))))
  · intro ω hω'
    refine ⟨fun v => ?_, fun w => ?_⟩
    · rw [(hω ω).1 v]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow6 i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hva i v)))
    · rw [(hω ω).2 w]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow9 i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hvb i w)))
  · intro ω hω' i
    rw [hcoord ω i]
    exact Submodule.sum_mem _ fun j _ =>
      LS_mono _ hup9 (mul_mem_LS (evB_mem_of_ΛV hω' j) (mem_LS_of_mem_L (h₁ (i, j))))

def PhiLP (V : KMod) : LPair (ΩV V) := (exists_bounds V).choose_spec.toLPair

def χΦ (V : KMod) : ℤ := (PhiLP V).χ

theorem ΩMap_exact (s : SES U V W) : Exact (ΩMap s.p) (ΩMap s.i) := by
  intro ω
  constructor
  · intro h
    have h0 : ω.1.1 ∘ₗ s.i.f₀ = 0 := congrArg (fun x => x.1.1) h
    have h1 : ω.1.2 ∘ₗ s.i.f₁ = 0 := congrArg (fun x => x.1.2) h
    obtain ⟨a, ha⟩ := exists_factor_surj s.surj₀ (f := ω.1.1) fun v hv => by
      obtain ⟨u, rfl⟩ := (s.exact₀ v).mp hv
      exact congrArg (fun g => g u) h0
    obtain ⟨b, hb⟩ := exists_factor_surj s.surj₁ (f := ω.1.2) fun v hv => by
      obtain ⟨u, rfl⟩ := (s.exact₁ v).mp hv
      exact congrArg (fun g => g u) h1
    refine ⟨⟨(a, b), fun j => ?_⟩, ?_⟩
    · apply (LinearMap.cancel_right s.surj₀).mp
      rw [LinearMap.comp_assoc, ← s.p.comm j, ← LinearMap.comp_assoc, hb, ω.2 j,
        LinearMap.smul_comp, ha]
    · apply Subtype.ext
      apply Prod.ext
      · exact ha
      · exact hb
  · rintro ⟨ω', rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · ext u
      change ω'.1.1 (s.p.f₀ (s.i.f₀ u)) = 0
      rw [(s.exact₀ _).mpr ⟨u, rfl⟩, map_zero]
    · ext u
      change ω'.1.2 (s.p.f₁ (s.i.f₁ u)) = 0
      rw [(s.exact₁ _).mpr ⟨u, rfl⟩, map_zero]

lemma comap_PV (s : SES U V W) : (PV V).comap ((ΩMap s.p).restrictScalars ℂ) = PV W := by
  ext ω
  exact ⟨fun h => mem_PV_of_surjective s.p s.surj₀ s.surj₁ h, fun h => ΩMap_PV s.p h⟩

lemma comap_ΛV (s : SES U V W) : (ΛV V).comap ((ΩMap s.p).restrictScalars ℂ) = ΛV W := by
  ext ω
  exact ⟨fun h => mem_ΛV_of_surjective s.p s.surj₀ s.surj₁ h, fun h => ΩMap_ΛV s.p h⟩

structure _root_.B0078.KMod.SES.Compatible (s : SES U V W) : Prop where
  surj : Surjective (ΩMap s.i)
  mapP : (PV V).map ((ΩMap s.i).restrictScalars ℂ) = PV U
  mapΛ : (ΛV V).map ((ΩMap s.i).restrictScalars ℂ) = ΛV U

theorem _root_.B0078.KMod.SES.finrank_add (s : SES U V W) (hs : Surjective (ΩMap s.i)) :
    finrank K (ΩV V) = finrank K (ΩV W) + finrank K (ΩV U) := by
  have h := LinearMap.finrank_range_add_finrank_ker (ΩMap s.i)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, LinearMap.exact_iff.mp (ΩMap_exact s),
    LinearMap.finrank_range_of_inj (ΩMap_injective s.p s.surj₀ s.surj₁)] at h
  omega

theorem _root_.B0078.KMod.SES.χ_add (s : SES U V W) (hs : s.Compatible) : χΦ V = χΦ W + χΦ U :=
  LPair.χ_add ((ΩMap s.p).restrictScalars ℂ) ((ΩMap s.i).restrictScalars ℂ)
    (ΩMap_injective s.p s.surj₀ s.surj₁) hs.surj (ΩMap_exact s) (PhiLP W) (PhiLP V) (PhiLP U)
    (comap_PV s) (comap_ΛV s) hs.mapP hs.mapΛ

theorem _root_.B0078.KMod.SES.compatible_of_retraction (s : SES U V W) (r : Mor V U)
    (hr₀ : r.f₀ ∘ₗ s.i.f₀ = LinearMap.id) (hr₁ : r.f₁ ∘ₗ s.i.f₁ = LinearMap.id) : s.Compatible := by
  have hsec : ∀ ω, ΩMap s.i (ΩMap r ω) = ω := by
    intro ω
    apply Subtype.ext
    apply Prod.ext
    · change ω.1.1 ∘ₗ r.f₀ ∘ₗ s.i.f₀ = ω.1.1
      rw [hr₀, LinearMap.comp_id]
    · change ω.1.2 ∘ₗ r.f₁ ∘ₗ s.i.f₁ = ω.1.2
      rw [hr₁, LinearMap.comp_id]
  refine ⟨fun ω => ⟨ΩMap r ω, hsec ω⟩, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨ω, hω, rfl⟩
      exact ΩMap_PV s.i hω
    · intro ω hω
      exact ⟨ΩMap r ω, ΩMap_PV r hω, hsec ω⟩
  · apply le_antisymm
    · rintro _ ⟨ω, hω, rfl⟩
      exact ΩMap_ΛV s.i hω
    · intro ω hω
      exact ⟨ΩMap r ω, ΩMap_ΛV r hω, hsec ω⟩

theorem _root_.B0078.KMod.SES.compatible_of_finrank_χ (s : SES U V W)
    (hr : finrank K (ΩV V) = finrank K (ΩV W) + finrank K (ΩV U))
    (hχ : χΦ V = χΦ W + χΦ U) : s.Compatible := by
  have hsurj : Surjective (ΩMap s.i) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h := LinearMap.finrank_range_add_finrank_ker (ΩMap s.i)
    rw [LinearMap.exact_iff.mp (ΩMap_exact s),
      LinearMap.finrank_range_of_inj (ΩMap_injective s.p s.surj₀ s.surj₁)] at h
    omega
  have hPle : (PhiLP V).P.map ((ΩMap s.i).restrictScalars ℂ) ≤ (PhiLP U).P := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ΩMap_PV s.i hω
  have hΛle : (PhiLP V).Λ.map ((ΩMap s.i).restrictScalars ℂ) ≤ (PhiLP U).Λ := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ΩMap_ΛV s.i hω
  obtain ⟨h1, h2⟩ := LPair.map_eq_of_χ ((ΩMap s.p).restrictScalars ℂ)
    ((ΩMap s.i).restrictScalars ℂ) (ΩMap_injective s.p s.surj₀ s.surj₁) hsurj (ΩMap_exact s)
    (PhiLP W) (PhiLP V) (PhiLP U) (comap_PV s) (comap_ΛV s) hPle hΛle hχ
  exact ⟨hsurj, h1, h2⟩

def inlMor (V W : KMod) : Mor V (sum V W) where
  f₀ := LinearMap.inl ℂ _ _
  f₁ := LinearMap.inl ℂ _ _
  comm j := by ext x <;> simp

def fstMor (V W : KMod) : Mor (sum V W) V where
  f₀ := LinearMap.fst ℂ _ _
  f₁ := LinearMap.fst ℂ _ _
  comm j := by ext x <;> simp

def sndMor (V W : KMod) : Mor (sum V W) W where
  f₀ := LinearMap.snd ℂ _ _
  f₁ := LinearMap.snd ℂ _ _
  comm j := by ext x <;> simp

lemma exact_inl_snd' {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :
    Exact (LinearMap.inl ℂ A B) (LinearMap.snd ℂ A B) := by
  intro y
  constructor
  · intro h
    exact ⟨y.1, Prod.ext rfl h.symm⟩
  · rintro ⟨x, rfl⟩
    rfl

def sumSES (V W : KMod) : SES V (sum V W) W where
  i := inlMor V W
  p := sndMor V W
  inj₀ := LinearMap.inl_injective
  inj₁ := LinearMap.inl_injective
  surj₀ := LinearMap.snd_surjective
  surj₁ := LinearMap.snd_surjective
  exact₀ := exact_inl_snd'
  exact₁ := exact_inl_snd'

theorem sumSES_compatible (V W : KMod) : (sumSES V W).Compatible :=
  SES.compatible_of_retraction _ (fstMor V W) (LinearMap.fst_comp_inl ℂ _ _)
    (LinearMap.fst_comp_inl ℂ _ _)

theorem χΦ_sum (V W : KMod) : χΦ (sum V W) = χΦ W + χΦ V :=
  (sumSES V W).χ_add (sumSES_compatible V W)

theorem finrank_ΩV_sum (V W : KMod) :
    finrank K (ΩV (sum V W)) = finrank K (ΩV W) + finrank K (ΩV V) :=
  (sumSES V W).finrank_add (sumSES_compatible V W).surj

def _root_.B0078.KMod.Iso.toMor (e : Iso V W) : Mor V W := ⟨e.e₀, e.e₁, e.comm⟩

def ΩIso (e : Iso V W) : ΩV W ≃ₗ[K] ΩV V where
  toFun := ΩMap e.toMor
  invFun := ΩMap e.symm.toMor
  map_add' := (ΩMap e.toMor).map_add
  map_smul' := (ΩMap e.toMor).map_smul
  left_inv ω := by
    apply Subtype.ext
    apply Prod.ext
    · ext x; change ω.1.1 (e.e₀ (e.e₀.symm x)) = ω.1.1 x; rw [LinearEquiv.apply_symm_apply]
    · ext x; change ω.1.2 (e.e₁ (e.e₁.symm x)) = ω.1.2 x; rw [LinearEquiv.apply_symm_apply]
  right_inv ω := by
    apply Subtype.ext
    apply Prod.ext
    · ext x; change ω.1.1 (e.e₀.symm (e.e₀ x)) = ω.1.1 x; rw [LinearEquiv.symm_apply_apply]
    · ext x; change ω.1.2 (e.e₁.symm (e.e₁ x)) = ω.1.2 x; rw [LinearEquiv.symm_apply_apply]

lemma ΩIso_map_PV (e : Iso V W) :
    (PV W).map ((ΩIso e : ΩV W →ₗ[K] ΩV V).restrictScalars ℂ) = PV V := by
  apply le_antisymm
  · rintro _ ⟨ω, hω, rfl⟩
    exact ΩMap_PV e.toMor hω
  · intro ω hω
    refine ⟨(ΩIso e).symm ω, ΩMap_PV e.symm.toMor hω, ?_⟩
    exact (ΩIso e).apply_symm_apply ω

lemma ΩIso_map_ΛV (e : Iso V W) :
    (ΛV W).map ((ΩIso e : ΩV W →ₗ[K] ΩV V).restrictScalars ℂ) = ΛV V := by
  apply le_antisymm
  · rintro _ ⟨ω, hω, rfl⟩
    exact ΩMap_ΛV e.toMor hω
  · intro ω hω
    refine ⟨(ΩIso e).symm ω, ΩMap_ΛV e.symm.toMor hω, ?_⟩
    exact (ΩIso e).apply_symm_apply ω

theorem χΦ_congr (e : Iso V W) : χΦ V = χΦ W :=
  (LPair.χ_congr (PhiLP W) (PhiLP V) ((ΩIso e).restrictScalars ℂ) (ΩIso_map_PV e)
    (ΩIso_map_ΛV e)).symm

theorem finrank_ΩV_congr (e : Iso V W) : finrank K (ΩV V) = finrank K (ΩV W) :=
  (ΩIso e).finrank_eq.symm

end Curve

end

end B0078
