module

public import B0078.Bundles.Obstruction

@[expose] public section

open Module Function
open scoped nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod DetClass

variable {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
  (τ : Fin 3 → (ι → K) →ₗ[K] (ι → K))

def ΘV (V : KMod) : Submodule K ((V.V₀ →ₗ[ℂ] (ι → K)) × (V.V₁ →ₗ[ℂ] (ι → K))) where
  carrier := {ω | ∀ j, ω.2 ∘ₗ V.arr j = (τ j).restrictScalars ℂ ∘ₗ ω.1}
  add_mem' {ω ω'} h h' j := by
    change (ω.2 + ω'.2) ∘ₗ V.arr j = (τ j).restrictScalars ℂ ∘ₗ (ω.1 + ω'.1)
    rw [LinearMap.add_comp, h j, h' j, LinearMap.comp_add]
  zero_mem' j := by simp
  smul_mem' c ω h j := by
    change (c • ω.2) ∘ₗ V.arr j = (τ j).restrictScalars ℂ ∘ₗ (c • ω.1)
    rw [LinearMap.smul_comp, h j]
    exact LinearMap.ext fun x => by simp

instance instAddCommGroupΘV (V : KMod) : AddCommGroup ↥(ΘV τ V) :=
  Submodule.addCommGroup (ΘV τ V)

def PΘ (V : KMod) : Submodule ℂ (ΘV τ V) where
  carrier := {ω | (∀ v c, ω.1.1 v c ∈ Paff 0) ∧ ∀ w c, ω.1.2 w c ∈ Paff 0}
  add_mem' {_ω _ω'} h h' := ⟨fun v c => Submodule.add_mem _ (h.1 v c) (h'.1 v c),
    fun w c => Submodule.add_mem _ (h.2 w c) (h'.2 w c)⟩
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' a _ω h := ⟨fun v c => Submodule.smul_mem _ a (h.1 v c),
    fun w c => Submodule.smul_mem _ a (h.2 w c)⟩

def ΛΘ (V : KMod) : Submodule ℂ (ΘV τ V) where
  carrier := {ω | (∀ v c, ω.1.1 v c ∈ Λinf (n c • oD)) ∧ ∀ w c, ω.1.2 w c ∈ Λinf (n c • oD)}
  add_mem' {_ω _ω'} h h' := ⟨fun v c => Submodule.add_mem _ (h.1 v c) (h'.1 v c),
    fun w c => Submodule.add_mem _ (h.2 w c) (h'.2 w c)⟩
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _, fun _ _ => Submodule.zero_mem _⟩
  smul_mem' a _ω h := ⟨fun v c => Submodule.smul_mem _ a (h.1 v c),
    fun w c => Submodule.smul_mem _ a (h.2 w c)⟩

def ΘMap {V W : KMod} (f : Mor V W) : ΘV τ W →ₗ[K] ΘV τ V where
  toFun ω := ⟨(ω.1.1 ∘ₗ f.f₀, ω.1.2 ∘ₗ f.f₁), fun j => by
    change ω.1.2 ∘ₗ f.f₁ ∘ₗ V.arr j = (τ j).restrictScalars ℂ ∘ₗ (ω.1.1 ∘ₗ f.f₀)
    rw [f.comm j, ← LinearMap.comp_assoc, ω.2 j, LinearMap.comp_assoc]⟩
  map_add' ω ω' := rfl
  map_smul' c ω := rfl

variable {τ n}

omit [Fintype ι] [DecidableEq ι] in
lemma ΘMap_PΘ {V W : KMod} (f : Mor V W) {ω : ΘV τ W} (h : ω ∈ PΘ τ W) :
    ΘMap τ f ω ∈ PΘ τ V :=
  ⟨fun v c => h.1 (f.f₀ v) c, fun w c => h.2 (f.f₁ w) c⟩

omit [Fintype ι] [DecidableEq ι] in
lemma ΘMap_ΛΘ {V W : KMod} (f : Mor V W) {ω : ΘV τ W} (h : ω ∈ ΛΘ n τ W) :
    ΘMap τ f ω ∈ ΛΘ n τ V :=
  ⟨fun v c => h.1 (f.f₀ v) c, fun w c => h.2 (f.f₁ w) c⟩

omit [Fintype ι] [DecidableEq ι] in
lemma mem_PΘ_of_surjective {V W : KMod} (f : Mor V W) (h₀ : Surjective f.f₀)
    (h₁ : Surjective f.f₁) {ω : ΘV τ W} (h : ΘMap τ f ω ∈ PΘ τ V) : ω ∈ PΘ τ W := by
  refine ⟨fun v c => ?_, fun w c => ?_⟩
  · obtain ⟨u, rfl⟩ := h₀ v; exact h.1 u c
  · obtain ⟨u, rfl⟩ := h₁ w; exact h.2 u c

omit [Fintype ι] [DecidableEq ι] in
lemma mem_ΛΘ_of_surjective {V W : KMod} (f : Mor V W) (h₀ : Surjective f.f₀)
    (h₁ : Surjective f.f₁) {ω : ΘV τ W} (h : ΘMap τ f ω ∈ ΛΘ n τ V) : ω ∈ ΛΘ n τ W := by
  refine ⟨fun v c => ?_, fun w c => ?_⟩
  · obtain ⟨u, rfl⟩ := h₀ v; exact h.1 u c
  · obtain ⟨u, rfl⟩ := h₁ w; exact h.2 u c

omit [Fintype ι] [DecidableEq ι] in
lemma ΘMap_injective {V W : KMod} (f : Mor V W) (h₀ : Surjective f.f₀)
    (h₁ : Surjective f.f₁) : Injective (ΘMap τ f) := by
  intro ω ω' h
  have e1 := congrArg (fun x => x.1.1) h
  have e2 := congrArg (fun x => x.1.2) h
  apply Subtype.ext
  apply Prod.ext
  · exact (LinearMap.cancel_right h₀).mp e1
  · exact (LinearMap.cancel_right h₁).mp e2

abbrev IdxΘ (ι : Type) (V : KMod) : Type :=
  (Fin (finrank ℂ V.V₀) × ι) ⊕ (Fin (finrank ℂ V.V₁) × ι)

def evΘ (V : KMod) : ΘV τ V →ₗ[K] (IdxΘ ι V → K) where
  toFun ω := Sum.elim (fun k => ω.1.1 (Module.finBasis ℂ V.V₀ k.1) k.2)
    (fun k => ω.1.2 (Module.finBasis ℂ V.V₁ k.1) k.2)
  map_add' ω ω' := by funext x; cases x <;> rfl
  map_smul' c ω := by funext x; cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma evΘ_injective (V : KMod) : Injective (evΘ (τ := τ) V) := by
  intro ω ω' h
  apply Subtype.ext
  apply Prod.ext
  · exact (Module.finBasis ℂ V.V₀).ext fun k => funext fun c => congrFun h (Sum.inl (k, c))
  · exact (Module.finBasis ℂ V.V₁).ext fun k => funext fun c => congrFun h (Sum.inr (k, c))

instance (V : KMod) : FiniteDimensional K (ΘV τ V) :=
  FiniteDimensional.of_injective (evΘ V) (evΘ_injective V)

instance instFreeΘV (V : KMod) : Module.Free K ↥(ΘV τ V) := Module.Free.of_divisionRing K _

omit [DecidableEq ι] in
lemma le_sum_n (c : ι) : n c ≤ ∑ c', n c' :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

theorem exists_boundsΘ (V : KMod) :
    ∃ D : Divisor, LatticeBounds (Module.finBasis K (ΘV τ V)).equivFun D (PΘ τ V) (ΛΘ n τ V) := by
  classical
  set bΩ := Module.finBasis K (ΘV τ V) with hbΩ
  obtain ⟨g, hg⟩ := (evΘ (τ := τ) V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (evΘ_injective (τ := τ) V))
  let Lc : Fin (finrank K (ΘV τ V)) → (IdxΘ ι V → K) →ₗ[K] K := fun i =>
    LinearMap.proj i ∘ₗ (bΩ.equivFun : ΘV τ V →ₗ[K] (Fin (finrank K (ΘV τ V)) → K)) ∘ₗ g
  let c : Fin (finrank K (ΘV τ V)) → IdxΘ ι V → K := fun i j =>
    Lc i (fun j' => if j = j' then 1 else 0)
  obtain ⟨D₁, hD₁, h₁⟩ := exists_bound fun ij : Fin (finrank K (ΘV τ V)) × IdxΘ ι V =>
    c ij.1 ij.2
  have hval : ∀ i, ∃ D : Divisor, 0 ≤ D ∧ (∀ v e, (bΩ i).1.1 v e ∈ L D) ∧
      ∀ w e, (bΩ i).1.2 w e ∈ L D := by
    intro i
    have ha : ∀ e, ∃ D : Divisor, 0 ≤ D ∧ ∀ v, (bΩ i).1.1 v e ∈ L D := fun e =>
      exists_bound_linearMap (LinearMap.proj e ∘ₗ (bΩ i).1.1)
    have hb : ∀ e, ∃ D : Divisor, 0 ≤ D ∧ ∀ w, (bΩ i).1.2 w e ∈ L D := fun e =>
      exists_bound_linearMap (LinearMap.proj e ∘ₗ (bΩ i).1.2)
    choose Da hDa ha using ha
    choose Db hDb hb using hb
    refine ⟨∑ e, Da e + ∑ e, Db e,
      add_nonneg (Finset.sum_nonneg fun e _ => hDa e) (Finset.sum_nonneg fun e _ => hDb e),
      fun v e => L_mono ?_ (ha e v), fun w e => L_mono ?_ (hb e w)⟩
    · exact (Finset.single_le_sum (f := Da) (fun e _ => hDa e) (Finset.mem_univ e)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hDb e))
    · exact (Finset.single_le_sum (f := Db) (fun e _ => hDb e) (Finset.mem_univ e)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun e _ => hDa e))
  choose Dv hDv hva hvb using hval
  set D₂ : Divisor := ∑ i, Dv i with hD₂def
  have hD₂ : ∀ i, Dv i ≤ D₂ := fun i =>
    Finset.single_le_sum (f := Dv) (fun j _ => hDv j) (Finset.mem_univ i)
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun i _ => hDv i
  set N : ℕ := ∑ e, n e with hN
  have hNn : (0 : Divisor) ≤ N • oD := nsmul_nonneg oD_nonneg N
  set D : Divisor := D₁ + D₂ + N • oD with hDdef
  have hDvD : ∀ i, Dv i ≤ D := fun i =>
    (hD₂ i).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left hD₁) hNn)
  have hlow : ∀ i, -D + Dv i ≤ 0 := fun i => by rw [neg_add_nonpos_iff]; exact hDvD i
  have hlown : ∀ i e, -D + Dv i ≤ n e • oD := fun i e =>
    (hlow i).trans (nsmul_nonneg oD_nonneg _)
  have hup : 0 + D₁ ≤ D := by
    rw [zero_add]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hD₂0) hNn
  have hupn : ∀ e, n e • oD + D₁ ≤ D := fun e => by
    rw [hDdef, add_comm (D₁ + D₂)]
    exact add_le_add (nsmul_le_nsmul_left oD_nonneg (le_sum_n e)) (le_add_of_nonneg_right hD₂0)
  have hcoord : ∀ ω i, bΩ.equivFun ω i = ∑ j, evΘ V ω j * c i j := by
    intro ω i
    have h1 : g (evΘ V ω) = ω := by rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    have h2 : bΩ.equivFun ω i = Lc i (evΘ V ω) := by
      change bΩ.equivFun ω i = bΩ.equivFun (g (evΘ V ω)) i
      rw [h1]
    rw [h2]
    exact LinearMap.pi_apply_eq_sum_univ (Lc i) (evΘ V ω)
  have hω : ∀ ω : ΘV τ V, (∀ v e, ω.1.1 v e = ∑ i, bΩ.equivFun ω i * (bΩ i).1.1 v e) ∧
      ∀ w e, ω.1.2 w e = ∑ i, bΩ.equivFun ω i * (bΩ i).1.2 w e := by
    intro ω
    have h := bΩ.sum_equivFun ω
    constructor
    · intro v e
      conv_lhs => rw [← h]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Prod.fst_sum, Prod.smul_fst,
        LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · intro w e
      conv_lhs => rw [← h]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Prod.snd_sum, Prod.smul_snd,
        LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hevP : ∀ ω ∈ PΘ τ V, ∀ j, evΘ V ω j ∈ Paff 0 := by
    intro ω h j
    cases j with
    | inl k => exact h.1 _ _
    | inr k => exact h.2 _ _
  have hevΛ : ∀ ω ∈ ΛΘ n τ V, ∀ j, ∃ e, evΘ V ω j ∈ Λinf (n e • oD) := by
    intro ω h j
    cases j with
    | inl k => exact ⟨k.2, h.1 _ _⟩
    | inr k => exact ⟨k.2, h.2 _ _⟩
  refine ⟨D, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ω hω'
    refine ⟨fun v e => ?_, fun w e => ?_⟩
    · rw [(hω ω).1 v e]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hva i v e)))
    · rw [(hω ω).2 w e]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlow i) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hvb i w e)))
  · intro ω hω' i
    rw [hcoord ω i]
    exact Submodule.sum_mem _ fun j _ =>
      LS_mono _ hup (mul_mem_LS (hevP ω hω' j) (mem_LS_of_mem_L (h₁ (i, j))))
  · intro ω hω'
    refine ⟨fun v e => ?_, fun w e => ?_⟩
    · rw [(hω ω).1 v e]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlown i e) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hva i v e)))
    · rw [(hω ω).2 w e]
      exact Submodule.sum_mem _ fun i _ =>
        LS_mono _ (hlown i e) (mul_mem_LS (hω' i) (mem_LS_of_mem_L (hvb i w e)))
  · intro ω hω' i
    rw [hcoord ω i]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨e, he⟩ := hevΛ ω hω' j
    exact LS_mono _ (hupn e) (mul_mem_LS he (mem_LS_of_mem_L (h₁ (i, j))))

variable (n τ)

def ThetaLP (V : KMod) : LPair (ΘV τ V) := (exists_boundsΘ (n := n) V).choose_spec.toLPair

def χΘ (V : KMod) : ℤ := (ThetaLP n τ V).χ

variable {n τ}

variable {U V W : KMod}

omit [Fintype ι] [DecidableEq ι] in
theorem ΘMap_exact (s : SES U V W) : Exact (ΘMap τ s.p) (ΘMap τ s.i) := by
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
        LinearMap.comp_assoc, ha]
    · apply Subtype.ext
      apply Prod.ext
      · exact ha
      · exact hb
  · rintro ⟨ω', rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · refine LinearMap.ext fun u => ?_
      change ω'.1.1 (s.p.f₀ (s.i.f₀ u)) = 0
      rw [(s.exact₀ _).mpr ⟨u, rfl⟩, map_zero]
    · refine LinearMap.ext fun u => ?_
      change ω'.1.2 (s.p.f₁ (s.i.f₁ u)) = 0
      rw [(s.exact₁ _).mpr ⟨u, rfl⟩, map_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma comap_PΘ (s : SES U V W) :
    (PΘ τ V).comap ((ΘMap τ s.p).restrictScalars ℂ) = PΘ τ W := by
  ext ω
  exact ⟨fun h => mem_PΘ_of_surjective s.p s.surj₀ s.surj₁ h, fun h => ΘMap_PΘ s.p h⟩

omit [Fintype ι] [DecidableEq ι] in
lemma comap_ΛΘ (s : SES U V W) :
    (ΛΘ n τ V).comap ((ΘMap τ s.p).restrictScalars ℂ) = ΛΘ n τ W := by
  ext ω
  exact ⟨fun h => mem_ΛΘ_of_surjective s.p s.surj₀ s.surj₁ h, fun h => ΘMap_ΛΘ s.p h⟩

variable (n τ) in
structure ΘCompatible (s : SES U V W) : Prop where
  surj : Surjective (ΘMap τ s.i)
  mapP : (PΘ τ V).map ((ΘMap τ s.i).restrictScalars ℂ) = PΘ τ U
  mapΛ : (ΛΘ n τ V).map ((ΘMap τ s.i).restrictScalars ℂ) = ΛΘ n τ U

omit [DecidableEq ι] in
theorem finrank_ΘV_add (s : SES U V W) (hs : Surjective (ΘMap τ s.i)) :
    finrank K (ΘV τ V) = finrank K (ΘV τ W) + finrank K (ΘV τ U) := by
  have h := LinearMap.finrank_range_add_finrank_ker (ΘMap τ s.i)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, LinearMap.exact_iff.mp (ΘMap_exact s),
    LinearMap.finrank_range_of_inj (ΘMap_injective s.p s.surj₀ s.surj₁)] at h
  omega

theorem χΘ_add (s : SES U V W) (hs : ΘCompatible n τ s) : χΘ n τ V = χΘ n τ W + χΘ n τ U :=
  LPair.χ_add ((ΘMap τ s.p).restrictScalars ℂ) ((ΘMap τ s.i).restrictScalars ℂ)
    (ΘMap_injective s.p s.surj₀ s.surj₁) hs.surj (ΘMap_exact s) (ThetaLP n τ W)
    (ThetaLP n τ V) (ThetaLP n τ U) (comap_PΘ s) (comap_ΛΘ s) hs.mapP hs.mapΛ

omit [Fintype ι] [DecidableEq ι] in
theorem ΘCompatible_of_retraction (s : SES U V W) (r : Mor V U)
    (hr₀ : r.f₀ ∘ₗ s.i.f₀ = LinearMap.id) (hr₁ : r.f₁ ∘ₗ s.i.f₁ = LinearMap.id) :
    ΘCompatible n τ s := by
  have hsec : ∀ ω, ΘMap τ s.i (ΘMap τ r ω) = ω := by
    intro ω
    apply Subtype.ext
    apply Prod.ext
    · change ω.1.1 ∘ₗ r.f₀ ∘ₗ s.i.f₀ = ω.1.1
      rw [hr₀, LinearMap.comp_id]
    · change ω.1.2 ∘ₗ r.f₁ ∘ₗ s.i.f₁ = ω.1.2
      rw [hr₁, LinearMap.comp_id]
  refine ⟨fun ω => ⟨ΘMap τ r ω, hsec ω⟩, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨ω, hω, rfl⟩
      exact ΘMap_PΘ s.i hω
    · intro ω hω
      exact ⟨ΘMap τ r ω, ΘMap_PΘ r hω, hsec ω⟩
  · apply le_antisymm
    · rintro _ ⟨ω, hω, rfl⟩
      exact ΘMap_ΛΘ s.i hω
    · intro ω hω
      exact ⟨ΘMap τ r ω, ΘMap_ΛΘ r hω, hsec ω⟩

theorem ΘCompatible_of_finrank_χ (s : SES U V W)
    (hr : finrank K (ΘV τ V) = finrank K (ΘV τ W) + finrank K (ΘV τ U))
    (hχ : χΘ n τ V = χΘ n τ W + χΘ n τ U) : ΘCompatible n τ s := by
  have hsurj : Surjective (ΘMap τ s.i) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h := LinearMap.finrank_range_add_finrank_ker (ΘMap τ s.i)
    rw [LinearMap.exact_iff.mp (ΘMap_exact s),
      LinearMap.finrank_range_of_inj (ΘMap_injective s.p s.surj₀ s.surj₁)] at h
    omega
  have hPle : (ThetaLP n τ V).P.map ((ΘMap τ s.i).restrictScalars ℂ) ≤ (ThetaLP n τ U).P := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ΘMap_PΘ s.i hω
  have hΛle : (ThetaLP n τ V).Λ.map ((ΘMap τ s.i).restrictScalars ℂ) ≤ (ThetaLP n τ U).Λ := by
    rintro _ ⟨ω, hω, rfl⟩
    exact ΘMap_ΛΘ s.i hω
  obtain ⟨h1, h2⟩ := LPair.map_eq_of_χ ((ΘMap τ s.p).restrictScalars ℂ)
    ((ΘMap τ s.i).restrictScalars ℂ) (ΘMap_injective s.p s.surj₀ s.surj₁) hsurj (ΘMap_exact s)
    (ThetaLP n τ W) (ThetaLP n τ V) (ThetaLP n τ U) (comap_PΘ s) (comap_ΛΘ s) hPle hΛle hχ
  exact ⟨hsurj, h1, h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sumSES_ΘCompatible (V W : KMod) : ΘCompatible n τ (sumSES V W) :=
  ΘCompatible_of_retraction _ (fstMor V W) (LinearMap.fst_comp_inl ℂ _ _)
    (LinearMap.fst_comp_inl ℂ _ _)

theorem χΘ_sum (V W : KMod) : χΘ n τ (sum V W) = χΘ n τ W + χΘ n τ V :=
  χΘ_add (sumSES V W) (sumSES_ΘCompatible V W)

omit [DecidableEq ι] in
theorem finrank_ΘV_sum (V W : KMod) :
    finrank K (ΘV τ (sum V W)) = finrank K (ΘV τ W) + finrank K (ΘV τ V) :=
  finrank_ΘV_add (sumSES V W) (sumSES_ΘCompatible (n := fun _ => 0) V W).surj

lemma algebraMap_mul_mem_Paff_zero (r : R) {f : K} (hf : f ∈ Paff 0) :
    algebraMap R K r * f ∈ Paff 0 := by
  simpa using mul_mem_LS (algebraMap_mem_Paff_zero r) hf

def PRΘ (V : KMod) : Submodule R (ΘV τ V) where
  carrier := PΘ τ V
  add_mem' := (PΘ τ V).add_mem
  zero_mem' := (PΘ τ V).zero_mem
  smul_mem' r ω h := by
    refine ⟨fun v c => ?_, fun w c => ?_⟩
    · change r • ω.1.1 v c ∈ Paff 0
      rw [Algebra.smul_def]
      exact algebraMap_mul_mem_Paff_zero r (h.1 v c)
    · change r • ω.1.2 w c ∈ Paff 0
      rw [Algebra.smul_def]
      exact algebraMap_mul_mem_Paff_zero r (h.2 w c)

omit [Fintype ι] [DecidableEq ι] in
lemma mem_PRΘ {V : KMod} {ω : ΘV τ V} : ω ∈ PRΘ V ↔ ω ∈ PΘ τ V := Iff.rfl

theorem isLat_PRΘ (V : KMod) : IsLat (Module.finBasis K (ΘV τ V)) (PRΘ (τ := τ) V) := by
  obtain ⟨D, hS⟩ := exists_boundsΘ (n := fun _ => 0) (τ := τ) V
  obtain ⟨a, ha0, ha⟩ := exists_mem_Paff_neg D
  refine ⟨⟨a, ha0, fun p hp i => ?_⟩, ⟨a, ha0, fun i => ?_⟩⟩
  · have h1 := hS.upP p hp i
    rw [Basis.equivFun_apply] at h1
    have h2 := mul_mem_LS ha h1
    rw [neg_add_cancel] at h2
    exact mem_range_of_mem_Paff_zero h2
  · apply hS.lowP
    intro j
    rw [Basis.equivFun_apply, map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [Finsupp.single_eq_same, mul_one]; exact ha
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]; exact Submodule.zero_mem _

variable (τ) in
def cΘ (V : KMod) : ClassGroup R := clsOf (Module.finBasis K (ΘV τ V)) (PRΘ V) (isLat_PRΘ V)

theorem cΘ_mul (s : SES U V W) (hs : ΘCompatible n τ s) : cΘ τ V = cΘ τ W * cΘ τ U :=
  clsOf_ses (ΘMap τ s.p) (ΘMap τ s.i) (ΘMap_injective s.p s.surj₀ s.surj₁) hs.surj
    (ΘMap_exact s) (P₁ := PRΘ W) (P₂ := PRΘ V) (P₃ := PRΘ U)
    (fun x => by
      rw [mem_PRΘ, mem_PRΘ, ← comap_PΘ s]
      rfl)
    (fun y => by
      rw [mem_PRΘ, ← hs.mapP]
      rfl)
    _ _ _ (isLat_PRΘ W) (isLat_PRΘ V) (isLat_PRΘ U)

theorem cΘ_sum (V W : KMod) : cΘ τ (sum V W) = cΘ τ W * cΘ τ V :=
  cΘ_mul (sumSES V W) (sumSES_ΘCompatible (n := fun _ => 0) V W)

theorem Θ_transfer {V : KMod} {Y : KMod} (e : ΘV τ V ≃ₗ[K] ΩV Y)
    (hP : ∀ x, x ∈ PΘ τ V ↔ e x ∈ PV Y) (hΛ : ∀ x, x ∈ ΛΘ n τ V ↔ e x ∈ ΛV Y) :
    finrank K (ΘV τ V) = finrank K (ΩV Y) ∧ χΘ n τ V = χΦ Y ∧ cΘ τ V = cΦ Y := by
  refine ⟨e.finrank_eq, ?_, ?_⟩
  · refine LPair.χ_congr (ThetaLP n τ V) (PhiLP Y) (e.restrictScalars ℂ) ?_ ?_
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hP x).mp hx
      · intro hy
        exact ⟨e.symm y, (hP _).mpr (by rw [e.apply_symm_apply]; exact hy), e.apply_symm_apply y⟩
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hΛ x).mp hx
      · intro hy
        exact ⟨e.symm y, (hΛ _).mpr (by rw [e.apply_symm_apply]; exact hy), e.apply_symm_apply y⟩
  · have hP' : ∀ x, x ∈ PRΘ V ↔ e x ∈ PR Y := hP
    have h1 := clsOf_map (Module.finBasis K (ΘV τ V)) e hP' (isLat_PRΘ V)
    let σ : Fin (finrank K (ΘV τ V)) ≃ Fin (finrank K (ΩV Y)) := finCongr e.finrank_eq
    have h2 := clsOf_reindex ((Module.finBasis K (ΘV τ V)).map e) σ ((isLat_PRΘ V).map e hP')
    unfold cΘ cΦ
    rw [← h1, ← h2]
    exact clsOf_eq _ _ _ _

omit [Fintype ι] [DecidableEq ι] in
lemma subsingleton_ΘV_zero : Subsingleton (ΘV τ KMod.zero) :=
  ⟨fun a b => Subtype.ext (Prod.ext
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]))⟩

lemma subsingleton_ΩV_zero : Subsingleton (ΩV KMod.zero) :=
  ⟨fun a b => Subtype.ext (Prod.ext
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]))⟩

theorem χΘ_zero_cΘ_zero : χΘ n τ KMod.zero = 0 ∧ cΘ τ KMod.zero = 1 := by
  have := subsingleton_ΘV_zero (τ := τ)
  have := subsingleton_ΩV_zero
  let e : ΘV τ KMod.zero ≃ₗ[K] ΩV KMod.zero := LinearEquiv.ofSubsingleton _ _
  have he : ∀ x, e x = 0 := fun _ => Subsingleton.elim _ _
  have hx : ∀ x : ΘV τ KMod.zero, x = 0 := fun _ => Subsingleton.elim _ _
  obtain ⟨-, h2, h3⟩ := Θ_transfer (n := n) e
    (fun x => by rw [he, hx x]; exact iff_of_true (zero_mem _) (zero_mem _))
    (fun x => by rw [he, hx x]; exact iff_of_true (zero_mem _) (zero_mem _))
  exact ⟨h2.trans χΦ_zero, h3.trans cΦ_zero⟩

omit [DecidableEq ι] in
theorem finrank_ΘV_copies (k : ℕ) (V : KMod) :
    finrank K (ΘV τ (copies (k + 1) V)) = (k + 1) * finrank K (ΘV τ V) := by
  induction k with
  | zero =>
    have := subsingleton_ΘV_zero (τ := τ)
    have hz : finrank K (ΘV τ KMod.zero) = 0 := Module.finrank_zero_of_subsingleton
    change finrank K (ΘV τ (sum KMod.zero V)) = _
    rw [finrank_ΘV_sum, hz]; ring
  | succ k ih =>
    change finrank K (ΘV τ (sum (copies (k + 1) V) V)) = _
    rw [finrank_ΘV_sum, ih]; ring

theorem χΘ_copies (k : ℕ) (V : KMod) : χΘ n τ (copies (k + 1) V) = (k + 1) * χΘ n τ V := by
  induction k with
  | zero =>
    change χΘ n τ (sum KMod.zero V) = _
    rw [χΘ_sum, (χΘ_zero_cΘ_zero (n := n)).1]; push_cast; ring
  | succ k ih =>
    change χΘ n τ (sum (copies (k + 1) V) V) = _
    rw [χΘ_sum, ih]; push_cast; ring

theorem cΘ_copies (k : ℕ) (V : KMod) : cΘ τ (copies (k + 1) V) = cΘ τ V ^ (k + 1) := by
  induction k with
  | zero =>
    change cΘ τ (sum KMod.zero V) = _
    rw [cΘ_sum, (χΘ_zero_cΘ_zero (n := fun _ : ι => 0)).2, mul_one, zero_add, pow_one]
  | succ k ih =>
    change cΘ τ (sum (copies (k + 1) V) V) = _
    rw [cΘ_sum, ih, pow_succ (cΘ τ V) (k + 1)]
    exact mul_comm _ _

end Curve

end

end B0078
