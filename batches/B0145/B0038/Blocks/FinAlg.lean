module

public import B0038.Blocks.Free

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem comm_shear (A B : Module.End k V) (D : ℕ) : comm (A - B ^ D) B = comm A B := by
  simp only [comm, sub_mul, mul_sub, ← pow_succ, ← pow_succ']
  abel

theorem coe_pow_apply_of_intertwine {W : Submodule k V} {F : Module.End k V}
    {G : Module.End k W} (hG : ∀ w, (G w : V) = F w) (D : ℕ) (w : W) :
    ((G ^ D) w : V) = (F ^ D) w := by
  induction D generalizing w with
  | zero => rfl
  | succ D ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hG]

theorem exists_commApprox_of_invariant [FiniteDimensional k V] (A B : Module.End k V)
    (Z : Submodule k V) (hAZ : ∀ z ∈ Z, A z ∈ Z) (hBZ : ∀ z ∈ Z, B z ∈ Z)
    (hcomm : ∀ z ∈ Z, A (B z) = B (A z))
    (α β : Prop) (hα : α → ∀ z ∈ Z, A z = 0 → z = 0) (hβ : β → ∀ z ∈ Z, B z = 0 → z = 0) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      rk (A - A') ≤ finrank k V - finrank k Z ∧ rk (B - B') ≤ finrank k V - finrank k Z := by
  classical
  obtain ⟨C, hZC⟩ := Submodule.exists_isCompl Z
  have hdimC := Submodule.finrank_add_eq_of_isCompl hZC
  have h₁ : IsCompl Z (⊥ ⊔ C) := by rwa [bot_sup_eq]
  have h₂ : IsCompl (⊥ : Submodule k V) (Z ⊔ C) := by
    rw [hZC.sup_eq_top]; exact isCompl_bot_top
  have hC : IsCompl C (Z ⊔ ⊥) := by rw [sup_bot_eq]; exact hZC.symm
  have hc : A.restrict hAZ * B.restrict hBZ = B.restrict hBZ * A.restrict hAZ :=
    LinearMap.ext fun z => Subtype.ext (hcomm z z.2)
  have hunit : ∀ (F : Module.End k V) (hF : ∀ z ∈ Z, F z ∈ Z),
      (∀ z ∈ Z, F z = 0 → z = 0) → IsUnit (F.restrict hF) := by
    intro F hF hinj
    rw [Module.End.isUnit_iff]
    have hi : Function.Injective (F.restrict hF) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have := hinj z z.2 (congrArg Subtype.val hz)
      exact (Submodule.mem_bot k).2 (Subtype.ext this)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have g2 : ∀ F : Module.End k V, rk (F ∘ₗ (⊥ : Submodule k V).subtype -
      (⊥ : Submodule k V).subtype ∘ₗ (1 : Module.End k (⊥ : Submodule k V))) = 0 :=
    fun F => Nat.le_zero.1 ((rk_le_finrank_dom _).trans_eq (finrank_bot k V))
  have g3 : ∀ (F : Module.End k V) (hF : ∀ z ∈ Z, F z ∈ Z),
      rk (F ∘ₗ Z.subtype - Z.subtype ∘ₗ F.restrict hF) = 0 := by
    intro F hF
    have e : F ∘ₗ Z.subtype - Z.subtype ∘ₗ F.restrict hF = 0 :=
      LinearMap.ext fun z => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.zero_apply]
        exact sub_eq_zero.2 rfl
    rw [e]
    exact rk_zero
  refine ⟨dsum h₁ h₂ hC (A.restrict hAZ) 1, dsum h₁ h₂ hC (B.restrict hBZ) 1,
    dsum_mul_comm h₁ h₂ hC hc rfl,
    fun h => isUnit_dsum h₁ h₂ hC (hunit A hAZ (hα h)) isUnit_one,
    fun h => isUnit_dsum h₁ h₂ hC (hunit B hBZ (hβ h)) isUnit_one, ?_, ?_⟩
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC A (A.restrict hAZ) 1
    have := g2 A
    have := g3 A hAZ
    omega
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC B (B.restrict hBZ) 1
    have := g2 B
    have := g3 B hBZ
    omega

theorem finAlg_level [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) (g : k[X])
    (hg : g.Monic) (h J : ℕ) (hh : 1 ≤ h) (P : k[X][X]) (hP : P.Monic)
    (hJ : 2 ≤ P.natDegree * J) (hT : aeval (A - B ^ D) (g ^ h) = 0) (α β : Prop) (ka kb : ℕ)
    (hka : α → finrank k (LinearMap.ker A) ≤ ka) (hkb : β → finrank k (LinearMap.ker B) ≤ kb) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      rk (A - A') ≤ (g.natDegree * h * (P.natDegree * J)) ^ 2 *
          (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (comm A B) +
            rk (ev2 (A - B ^ D) B P ^ J)) + g.natDegree * h * (P.natDegree * J) * (ka + kb) ∧
      rk (B - B') ≤ (g.natDegree * h * (P.natDegree * J)) ^ 2 *
          (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (comm A B) +
            rk (ev2 (A - B ^ D) B P ^ J)) + g.natDegree * h * (P.natDegree * J) * (ka + kb) := by
  classical
  by_cases hg0 : g.natDegree = 0
  · have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hg hg0
    rw [hg1, one_pow, map_one] at hT
    have hv : ∀ v : V, v = 0 := fun v => by simpa using LinearMap.congr_fun hT v
    have hzero : ∀ F : Module.End k V, F = 0 := fun F =>
      LinearMap.ext fun v => by rw [hv v, map_zero, LinearMap.zero_apply]
    refine ⟨1, 1, rfl, fun _ => isUnit_one, fun _ => isUnit_one, ?_, ?_⟩
    · rw [hzero (A - 1), rk_zero]; exact Nat.zero_le _
    · rw [hzero (B - 1), rk_zero]; exact Nat.zero_le _
  have hg1 : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
  have := finite_finAlg g hg h P hP J
  have hR := finrank_finAlg g hg hg1 h hh P hP J
  obtain ⟨W, ρ, hdimW, hρT, hρU⟩ :=
    exists_invariant_rep (A - B ^ D) B g hg hg1 h J hh P hP hJ hT
  rw [comm_shear, hR] at hdimW
  obtain ⟨x, hx⟩ : ∃ x : FinAlg g h P J, ∀ w : W, (ρ x w : V) = A w := by
    refine ⟨algebraMap _ _ (AdjoinRoot.root (g ^ h)) + AdjoinRoot.root _ ^ D, fun w => ?_⟩
    rw [map_add, map_pow, LinearMap.add_apply, Submodule.coe_add, hρT,
      coe_pow_apply_of_intertwine hρU, LinearMap.sub_apply, sub_add_cancel]
  obtain ⟨y, hy⟩ : ∃ y : FinAlg g h P J, ∀ w : W, (ρ y w : V) = B w := ⟨_, hρU⟩
  obtain ⟨W₁, hW₁inv, hW₁inj, hW₁dim⟩ : ∃ W₁ : Submodule k W,
      (∀ r, ∀ w ∈ W₁, ρ r w ∈ W₁) ∧ (α → Set.InjOn (ρ x) (W₁ : Set W)) ∧
      finrank k W ≤ finrank k W₁ + g.natDegree * h * (P.natDegree * J) * ka := by
    by_cases hα : α
    · obtain ⟨W₁, h1, h2, h3⟩ := exists_invertible_part W.subtype W.injective_subtype ρ x A
      refine ⟨W₁, h1, fun _ => h2.injOn, ?_⟩
      have e : A ∘ₗ W.subtype - W.subtype ∘ₗ ρ x = 0 :=
        LinearMap.ext fun w => by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
            LinearMap.zero_apply, hx, sub_self]
      rw [e, rk_zero, add_zero, hR] at h3
      exact h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hka hα)) _)
    · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, fun h => absurd h hα, by
        rw [finrank_top]; exact Nat.le_add_right _ _⟩
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : FinAlg g h P J →ₐ[k] Module.End k W₁,
      ∀ r (w : W₁), (ρ₁ r w : W) = ρ r w :=
    ⟨restrictRep ρ W₁ hW₁inv, restrictRep_apply ρ W₁ hW₁inv⟩
  obtain ⟨W₂, hW₂inv, hW₂inj, hW₂dim⟩ : ∃ W₂ : Submodule k W₁,
      (∀ r, ∀ w ∈ W₂, ρ₁ r w ∈ W₂) ∧ (β → Set.InjOn (ρ₁ y) (W₂ : Set W₁)) ∧
      finrank k W₁ ≤ finrank k W₂ + g.natDegree * h * (P.natDegree * J) * kb := by
    by_cases hβ : β
    · obtain ⟨W₂, h1, h2, h3⟩ := exists_invertible_part (W.subtype ∘ₗ W₁.subtype)
        (W.injective_subtype.comp W₁.injective_subtype) ρ₁ y B
      refine ⟨W₂, h1, fun _ => h2.injOn, ?_⟩
      have e : B ∘ₗ (W.subtype ∘ₗ W₁.subtype) - (W.subtype ∘ₗ W₁.subtype) ∘ₗ ρ₁ y = 0 :=
        LinearMap.ext fun w => by
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
            LinearMap.zero_apply, hρ₁, hy, sub_self]
      rw [e, rk_zero, add_zero, hR] at h3
      exact h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hkb hβ)) _)
    · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, fun h => absurd h hβ, by
        rw [finrank_top]; exact Nat.le_add_right _ _⟩
  have hxA : ∀ w : W₁, ((ρ₁ x w : W) : V) = A ((w : W) : V) := fun w => by rw [hρ₁, hx]
  have hyB : ∀ w : W₁, ((ρ₁ y w : W) : V) = B ((w : W) : V) := fun w => by rw [hρ₁, hy]
  have hmem : ∀ z ∈ W₂.map (W.subtype ∘ₗ W₁.subtype), ∃ w ∈ W₂, z = ((w : W) : V) := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  have hin : ∀ w ∈ W₂, ((w : W) : V) ∈ W₂.map (W.subtype ∘ₗ W₁.subtype) :=
    fun w hw => ⟨w, hw, rfl⟩
  obtain ⟨A', B', hc, uA, uB, hA', hB'⟩ :=
    exists_commApprox_of_invariant A B (W₂.map (W.subtype ∘ₗ W₁.subtype))
      (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hmem z hz
        rw [← hxA]
        exact hin _ (hW₂inv x w hw))
      (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hmem z hz
        rw [← hyB]
        exact hin _ (hW₂inv y w hw))
      (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hmem z hz
        have hxy : ρ₁ x * ρ₁ y = ρ₁ y * ρ₁ x := by rw [← map_mul, ← map_mul, mul_comm]
        rw [← hyB, ← hxA, ← hxA, ← hyB]
        exact congrArg (fun v : W₁ => ((v : W) : V)) (LinearMap.congr_fun hxy w))
      α β
      (fun hα z hz hz0 => by
        obtain ⟨w, hw, rfl⟩ := hmem z hz
        rw [← hxA] at hz0
        have h1 : ρ x (w : W) = 0 := by
          rw [← hρ₁]
          exact_mod_cast hz0
        have h2 := hW₁inj hα w.2 (W₁.zero_mem) (h1.trans (map_zero _).symm)
        simp [h2])
      (fun hβ z hz hz0 => by
        obtain ⟨w, hw, rfl⟩ := hmem z hz
        rw [← hyB] at hz0
        have h1 : ρ₁ y w = 0 := by exact_mod_cast hz0
        have h2 := hW₂inj hβ hw (W₂.zero_mem) (h1.trans (map_zero _).symm)
        simp [h2])
  have hdimZ : finrank k (W₂.map (W.subtype ∘ₗ W₁.subtype)) = finrank k W₂ :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (W.subtype ∘ₗ W₁.subtype)
      (W.injective_subtype.comp W₁.injective_subtype) W₂)).symm
  refine ⟨A', B', hc, uA, uB, ?_, ?_⟩
  · rw [hdimZ] at hA'
    have := mul_add (g.natDegree * h * (P.natDegree * J)) ka kb
    omega
  · rw [hdimZ] at hB'
    have := mul_add (g.natDegree * h * (P.natDegree * J)) ka kb
    omega

theorem finAlgBound_mono {Nt Nt' Nu Nu' J : ℕ} (ht : Nt ≤ Nt') (hu : Nu ≤ Nu') :
    finAlgBound Nt Nu J ≤ finAlgBound Nt' Nu' J := by
  unfold finAlgBound
  refine Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
    (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul ht ht)
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hu) _
  · exact Nat.pow_le_pow_left (Nat.add_le_add_right hu _) _

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem finAlg_blocks (hS : S.Admissible) (D N h J : ℕ) (hh : 1 ≤ h)
    (g : ∀ i, (σ.k i)[X]) (P : ∀ i, (σ.k i)[X][X])
    (hgP : ∀ᶠ i in (σ.ω : Filter ℕ), (g i).Monic ∧ (g i).natDegree ≤ N ∧ (P i).Monic ∧
      1 ≤ (P i).natDegree ∧ (P i).natDegree ≤ N ∧
      Polynomial.aeval (S.A i - S.B i ^ D) (g i ^ h) = 0)
    (hPJ : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) : ℝ)) :
    S.IsRankStable := by
  classical
  have hPJ' : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ (J + 2)) : ℝ) :=
    hPJ.mono (Eventually.of_forall fun i => by
      rw [pow_add]
      exact_mod_cast rk_mul_le_left _ _)
  have hka : σ.Negl fun i =>
      ((if σ.α then finrank (σ.k i) (LinearMap.ker (S.A i)) else 0 : ℕ) : ℝ) := by
    by_cases hα : σ.α
    · simpa [hα] using hS.1 hα
    · simpa [hα] using (Setting.negl_zero (σ := σ))
  have hkb : σ.Negl fun i =>
      ((if σ.β then finrank (σ.k i) (LinearMap.ker (S.B i)) else 0 : ℕ) : ℝ) := by
    by_cases hβ : σ.β
    · simpa [hβ] using hS.2 hβ
    · simpa [hβ] using (Setting.negl_zero (σ := σ))
  have hneg := (((S.comm_negl.const_mul
    ((N * h * (N * (J + 2))) ^ 2 * finAlgBound (N * h) (N * (J + 2)) (J + 2) : ℕ)
      (Nat.cast_nonneg _)).add_fun
    (hPJ'.const_mul ((N * h * (N * (J + 2))) ^ 2 : ℕ) (Nat.cast_nonneg _))).add_fun
    (hka.const_mul (N * h * (N * (J + 2)) : ℕ) (Nat.cast_nonneg _))).add_fun
    (hkb.const_mul (N * h * (N * (J + 2)) : ℕ) (Nat.cast_nonneg _))
  intro τ hτ
  filter_upwards [hgP, hneg τ hτ] with i hi he
  obtain ⟨hg, hgN, hP, hP1, hPN, hT⟩ := hi
  obtain ⟨A', B', hc, uA, uB, hA', hB'⟩ := finAlg_level (S.A i) (S.B i) D (g i) hg h (J + 2) hh
    (P i) hP ((Nat.le_add_left 2 J).trans (Nat.le_mul_of_pos_left _ hP1)) hT σ.α σ.β
    (if σ.α then finrank (σ.k i) (LinearMap.ker (S.A i)) else 0)
    (if σ.β then finrank (σ.k i) (LinearMap.ker (S.B i)) else 0)
    (fun hα => by simp [hα]) (fun hβ => by simp [hβ])
  have hR : (g i).natDegree * h * ((P i).natDegree * (J + 2)) ≤ N * h * (N * (J + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hgN) (Nat.mul_le_mul_right _ hPN)
  have hK : finAlgBound ((g i).natDegree * h) ((P i).natDegree * (J + 2)) (J + 2) ≤
      finAlgBound (N * h) (N * (J + 2)) (J + 2) :=
    finAlgBound_mono (Nat.mul_le_mul_right _ hgN) (Nat.mul_le_mul_right _ hPN)
  have hbound : ((g i).natDegree * h * ((P i).natDegree * (J + 2))) ^ 2 *
      (finAlgBound ((g i).natDegree * h) ((P i).natDegree * (J + 2)) (J + 2) *
          rk (comm (S.A i) (S.B i)) +
        rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ (J + 2))) +
      (g i).natDegree * h * ((P i).natDegree * (J + 2)) *
        ((if σ.α then finrank (σ.k i) (LinearMap.ker (S.A i)) else 0) +
          (if σ.β then finrank (σ.k i) (LinearMap.ker (S.B i)) else 0)) ≤
      (N * h * (N * (J + 2))) ^ 2 * finAlgBound (N * h) (N * (J + 2)) (J + 2) *
          rk (comm (S.A i) (S.B i)) +
        (N * h * (N * (J + 2))) ^ 2 * rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ (J + 2)) +
        N * h * (N * (J + 2)) * (if σ.α then finrank (σ.k i) (LinearMap.ker (S.A i)) else 0) +
        N * h * (N * (J + 2)) * (if σ.β then finrank (σ.k i) (LinearMap.ker (S.B i)) else 0) := by
    have h1 := Nat.pow_le_pow_left hR 2
    calc _ ≤ (N * h * (N * (J + 2))) ^ 2 *
          (finAlgBound (N * h) (N * (J + 2)) (J + 2) * rk (comm (S.A i) (S.B i)) +
            rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ (J + 2))) +
          N * h * (N * (J + 2)) *
            ((if σ.α then finrank (σ.k i) (LinearMap.ker (S.A i)) else 0) +
              (if σ.β then finrank (σ.k i) (LinearMap.ker (S.B i)) else 0)) :=
          Nat.add_le_add (Nat.mul_le_mul h1 (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ hK) _)) (Nat.mul_le_mul_right _ hR)
      _ = _ := by ring
  refine ⟨A', B', hc, ?_, ?_, uA, uB⟩
  · have := hA'.trans hbound
    have h2 : ((rk (S.A i - A') : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 this
    push_cast at h2 he ⊢
    linarith
  · have := hB'.trans hbound
    have h2 : ((rk (S.B i - B') : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 this
    push_cast at h2 he ⊢
    linarith

end System

end

end B0038
