module

public import B0078.Twist.Perturbation

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace KMod

variable {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']

lemma pmap_dg_apply (f : Y →ₗ[ℂ] Y') (u : Fin 3 → Y) : pmap f (dg Y u) = dg Y' (pmap f u) :=
  LinearMap.congr_fun (pmap_dg f) u

lemma pmap_qm_apply (Q : Matrix (Fin 3) (Fin 3) ℂ) (f : Y →ₗ[ℂ] Y') (u : Fin 3 → Y) :
    pmap f (qm Q Y u) = qm Q Y' (pmap f u) :=
  LinearMap.congr_fun (pmap_qm Q f) u

lemma comp_eq_zero_iff_of_injective {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] {f : B →ₗ[ℂ] C}
    (hf : Function.Injective f) (g : A →ₗ[ℂ] B) : f ∘ₗ g = 0 ↔ g = 0 :=
  ⟨fun h => LinearMap.ext fun x => hf (by simpa using LinearMap.congr_fun h x),
    by rintro rfl; exact LinearMap.comp_zero f⟩

lemma comp_eq_zero_iff_of_surjective {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] {f : A →ₗ[ℂ] B}
    (hf : Function.Surjective f) (g : B →ₗ[ℂ] C) : g ∘ₗ f = 0 ↔ g = 0 :=
  ⟨fun h => LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := hf x
      simpa using LinearMap.congr_fun h y,
    by rintro rfl; exact LinearMap.zero_comp f⟩

lemma finrank_ker_eq_of_equiv {A A' B B' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B] [Module ℂ B] [AddCommGroup B']
    [Module ℂ B'] (Φ : A ≃ₗ[ℂ] A') (L : A →ₗ[ℂ] B) (L' : A' →ₗ[ℂ] B')
    (h : ∀ a, L' (Φ a) = 0 ↔ L a = 0) :
    finrank ℂ (LinearMap.ker L) = finrank ℂ (LinearMap.ker L') := by
  have hmap : (LinearMap.ker L).map (Φ : A →ₗ[ℂ] A') = LinearMap.ker L' := by
    ext a'
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, ← h,
      LinearEquiv.apply_symm_apply]
  rw [← hmap, LinearEquiv.finrank_map_eq]

lemma hdim_eq_add_of_range {T W : KMod} {A D : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommMonoid D] [Module ℂ D] (π : homSpace T W →ₗ[ℂ] A) (S : Submodule ℂ A)
    (ι : D →ₗ[ℂ] homSpace T W) (hS : LinearMap.range π = S) (hι : Function.Injective ι)
    (h : LinearMap.range ι = LinearMap.ker π) : hdim T W = finrank ℂ S + finrank ℂ D := by
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [hS, ← h, LinearMap.finrank_range_of_inj hι] at h1
  exact h1.symm

variable (T : KMod) (X Z : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z] (Q : Matrix (Fin 3) (Fin 3) ℂ)

def Lmap : (T.V₁ →ₗ[ℂ] (Fin 3 → X)) →ₗ[ℂ]
    (T.V₀ →ₗ[ℂ] (Fin 3 → X)) × (T.V₀ →ₗ[ℂ] (Fin 3 → X)) :=
  LinearMap.prod
    (LinearMap.lcomp ℂ _ (T.arr 1) -
      LinearMap.llcomp ℂ T.V₀ _ _ (dg X) ∘ₗ LinearMap.lcomp ℂ _ (T.arr 0))
    (LinearMap.lcomp ℂ _ (T.arr 2) -
      LinearMap.llcomp ℂ T.V₀ _ _ (qm Q X) ∘ₗ LinearMap.lcomp ℂ _ (T.arr 0))

def DL (S : Matrix (Fin 3) (Fin 3) ℂ) : (T.V₁ →ₗ[ℂ] (Fin 3 → X)) →ₗ[ℂ]
    (T.V₀ →ₗ[ℂ] (Fin 3 → X)) × (T.V₀ →ₗ[ℂ] (Fin 3 → X)) :=
  LinearMap.prod 0 (LinearMap.llcomp ℂ T.V₀ _ _ (qm S X) ∘ₗ LinearMap.lcomp ℂ _ (T.arr 0))

def Rmap : ((Fin 3 → X) →ₗ[ℂ] T.V₀) →ₗ[ℂ]
    ((Fin 3 → X) →ₗ[ℂ] T.V₁) × ((Fin 3 → X) →ₗ[ℂ] T.V₁) :=
  LinearMap.prod
    (LinearMap.llcomp ℂ (Fin 3 → X) T.V₀ T.V₁ (T.arr 1) -
      LinearMap.lcomp ℂ T.V₁ (dg X) ∘ₗ LinearMap.llcomp ℂ (Fin 3 → X) T.V₀ T.V₁ (T.arr 0))
    (LinearMap.llcomp ℂ (Fin 3 → X) T.V₀ T.V₁ (T.arr 2) -
      LinearMap.lcomp ℂ T.V₁ (qm Q X) ∘ₗ LinearMap.llcomp ℂ (Fin 3 → X) T.V₀ T.V₁ (T.arr 0))

def DR (S : Matrix (Fin 3) (Fin 3) ℂ) : ((Fin 3 → X) →ₗ[ℂ] T.V₀) →ₗ[ℂ]
    ((Fin 3 → X) →ₗ[ℂ] T.V₁) × ((Fin 3 → X) →ₗ[ℂ] T.V₁) :=
  LinearMap.prod 0
    (LinearMap.lcomp ℂ T.V₁ (qm S X) ∘ₗ LinearMap.llcomp ℂ (Fin 3 → X) T.V₀ T.V₁ (T.arr 0))

variable {T X Z Q}

omit [FiniteDimensional ℂ X] in
lemma Lmap_fst (g : T.V₁ →ₗ[ℂ] (Fin 3 → X)) (x : T.V₀) :
    (Lmap T X Q g).1 x = g (T.arr 1 x) - dg X (g (T.arr 0 x)) := rfl

omit [FiniteDimensional ℂ X] in
lemma Lmap_snd (g : T.V₁ →ₗ[ℂ] (Fin 3 → X)) (x : T.V₀) :
    (Lmap T X Q g).2 x = g (T.arr 2 x) - qm Q X (g (T.arr 0 x)) := rfl

omit [FiniteDimensional ℂ X] in
lemma DL_fst (S : Matrix (Fin 3) (Fin 3) ℂ) (g : T.V₁ →ₗ[ℂ] (Fin 3 → X)) :
    (DL T X S g).1 = 0 := rfl

omit [FiniteDimensional ℂ X] in
lemma DL_snd (S : Matrix (Fin 3) (Fin 3) ℂ) (g : T.V₁ →ₗ[ℂ] (Fin 3 → X)) (x : T.V₀) :
    (DL T X S g).2 x = qm S X (g (T.arr 0 x)) := rfl

omit [FiniteDimensional ℂ X] in
lemma Rmap_fst (g : (Fin 3 → X) →ₗ[ℂ] T.V₀) (u : Fin 3 → X) :
    (Rmap T X Q g).1 u = T.arr 1 (g u) - T.arr 0 (g (dg X u)) := rfl

omit [FiniteDimensional ℂ X] in
lemma Rmap_snd (g : (Fin 3 → X) →ₗ[ℂ] T.V₀) (u : Fin 3 → X) :
    (Rmap T X Q g).2 u = T.arr 2 (g u) - T.arr 0 (g (qm Q X u)) := rfl

omit [FiniteDimensional ℂ X] in
lemma DR_fst (S : Matrix (Fin 3) (Fin 3) ℂ) (g : (Fin 3 → X) →ₗ[ℂ] T.V₀) :
    (DR T X S g).1 = 0 := rfl

omit [FiniteDimensional ℂ X] in
lemma DR_snd (S : Matrix (Fin 3) (Fin 3) ℂ) (g : (Fin 3 → X) →ₗ[ℂ] T.V₀) (u : Fin 3 → X) :
    (DR T X S g).2 u = T.arr 0 (g (qm S X u)) := rfl

omit [FiniteDimensional ℂ X] in
lemma Lmap_add_smul (S : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℂ) :
    Lmap T X (Q + ε • S) = Lmap T X Q - ε • DL T X S := by
  refine LinearMap.ext fun g => Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · simp [Lmap_fst, DL_fst]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Prod.snd_sub, Prod.smul_snd,
      Lmap_snd, DL_snd, qm_add, qm_smul, LinearMap.add_apply]
    abel

omit [FiniteDimensional ℂ X] in
lemma Rmap_add_smul (S : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℂ) :
    Rmap T X (Q + ε • S) = Rmap T X Q - ε • DR T X S := by
  refine LinearMap.ext fun g => Prod.ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_)
  · simp [Rmap_fst, DR_fst]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Prod.snd_sub, Prod.smul_snd,
      Rmap_snd, DR_snd, qm_add, qm_smul, LinearMap.add_apply, map_add, map_smul]
    abel

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] in
lemma Lmap_pmap (α : X →ₗ[ℂ] Z) (g : T.V₁ →ₗ[ℂ] (Fin 3 → X)) :
    Lmap T Z Q (pmap α ∘ₗ g) =
      (pmap α ∘ₗ (Lmap T X Q g).1, pmap α ∘ₗ (Lmap T X Q g).2) := by
  refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · simp only [Lmap_fst, LinearMap.comp_apply, map_sub, pmap_dg_apply]
  · simp only [Lmap_snd, LinearMap.comp_apply, map_sub, pmap_qm_apply]

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] in
lemma Rmap_pmap (α : X →ₗ[ℂ] Z) (g : (Fin 3 → Z) →ₗ[ℂ] T.V₀) :
    Rmap T X Q (g ∘ₗ pmap α) =
      ((Rmap T Z Q g).1 ∘ₗ pmap α, (Rmap T Z Q g).2 ∘ₗ pmap α) := by
  refine Prod.ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_)
  · simp only [Rmap_fst, LinearMap.comp_apply, pmap_dg_apply]
  · simp only [Rmap_snd, LinearMap.comp_apply, pmap_qm_apply]

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] in
lemma finrank_ker_Lmap (e : X ≃ₗ[ℂ] Z) :
    finrank ℂ (LinearMap.ker (Lmap T X Q)) = finrank ℂ (LinearMap.ker (Lmap T Z Q)) := by
  refine finrank_ker_eq_of_equiv (LinearEquiv.congrRight (LinearEquiv.piCongrRight fun _ => e))
    _ _ fun g => ?_
  have hinj : Function.Injective (pmap (e : X →ₗ[ℂ] Z)) := pmap_injective e.injective
  change Lmap T Z Q (pmap (e : X →ₗ[ℂ] Z) ∘ₗ g) = 0 ↔ _
  rw [Lmap_pmap, Prod.mk_eq_zero, comp_eq_zero_iff_of_injective hinj,
    comp_eq_zero_iff_of_injective hinj, ← Prod.mk_eq_zero]

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] in
lemma finrank_ker_Rmap (e : X ≃ₗ[ℂ] Z) :
    finrank ℂ (LinearMap.ker (Rmap T X Q)) = finrank ℂ (LinearMap.ker (Rmap T Z Q)) := by
  refine finrank_ker_eq_of_equiv
    (LinearEquiv.arrowCongr (LinearEquiv.piCongrRight fun _ => e) (LinearEquiv.refl ℂ T.V₀))
    _ _ fun g => ?_
  have hsurj : Function.Surjective (pmap (e.symm : Z →ₗ[ℂ] X)) :=
    pmap_surjective e.symm.surjective
  change Rmap T Z Q (g ∘ₗ pmap (e.symm : Z →ₗ[ℂ] X)) = 0 ↔ _
  rw [Rmap_pmap, Prod.mk_eq_zero, comp_eq_zero_iff_of_surjective hsurj,
    comp_eq_zero_iff_of_surjective hsurj, ← Prod.mk_eq_zero]

theorem diagonal_stable_left (V : KMod)
    (hD : ∀ i, ∀ g ∈ LinearMap.ker (Lmap T V.V₀ Q),
      DL T V.V₀ (Matrix.single i i 1) g ∈ LinearMap.range (Lmap T V.V₀ Q))
    (g : T.V₁ →ₗ[ℂ] (Fin 3 → V.V₀)) (hg : g ∈ LinearMap.ker (Lmap T V.V₀ Q)) :
    ((0 : T.V₀ →ₗ[ℂ] (Fin 3 → V.V₁)), nm V.arr ∘ₗ g ∘ₗ T.arr 0) ∈
      LinearMap.range (Lmap T V.V₁ Q) := by
  choose k hk using fun i => hD i g hg
  refine ⟨∑ i, pmap (V.arr i) ∘ₗ k i, ?_⟩
  have key : ∀ i, Lmap T V.V₁ Q (pmap (V.arr i) ∘ₗ k i) =
      (0, pmap (V.arr i) ∘ₗ qm (Matrix.single i i 1) V.V₀ ∘ₗ g ∘ₗ T.arr 0) := by
    intro i
    rw [Lmap_pmap, hk i]
    exact Prod.ext (LinearMap.comp_zero _) rfl
  rw [map_sum, Finset.sum_congr rfl fun i _ => key i]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun i _ => rfl
  · rw [Prod.snd_sum, nm_eq_sum]
    refine LinearMap.ext fun x => ?_
    simp [LinearMap.sum_apply]

theorem diagonal_stable_right (V : KMod)
    (hD : ∀ i, ∀ g ∈ LinearMap.ker (Rmap T V.V₀ Q),
      DR T V.V₀ (Matrix.single i i 1) g ∈ LinearMap.range (Rmap T V.V₀ Q))
    (h : (Fin 3 → V.V₁) →ₗ[ℂ] T.V₀) (hh : h ∈ LinearMap.ker (Rmap T V.V₁ Q)) :
    ((0 : (Fin 3 → V.V₀) →ₗ[ℂ] T.V₁), T.arr 0 ∘ₗ h ∘ₗ nm V.arr) ∈
      LinearMap.range (Rmap T V.V₀ Q) := by
  have hmem : ∀ i, h ∘ₗ pmap (V.arr i) ∈ LinearMap.ker (Rmap T V.V₀ Q) := by
    intro i
    rw [LinearMap.mem_ker, Rmap_pmap]
    rw [LinearMap.mem_ker] at hh
    rw [hh]
    exact Prod.ext (LinearMap.zero_comp _) (LinearMap.zero_comp _)
  choose k hk using fun i => hD i _ (hmem i)
  refine ⟨∑ i, k i, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun i _ => hk i]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun i _ => rfl
  · rw [Prod.snd_sum, nm_eq_sum]
    refine LinearMap.ext fun u => ?_
    simp [LinearMap.sum_apply, DR_snd, map_sum]

theorem hdim_twist_left (V : KMod)
    (hc : ∀ g ∈ LinearMap.ker (Lmap T V.V₀ Q),
      ((0 : T.V₀ →ₗ[ℂ] (Fin 3 → V.V₁)), nm V.arr ∘ₗ g ∘ₗ T.arr 0) ∈
        LinearMap.range (Lmap T V.V₁ Q)) :
    hdim T (twist Q V) = finrank ℂ (LinearMap.ker (Lmap T V.V₀ Q)) +
      finrank ℂ (LinearMap.ker (Lmap T V.V₁ Q)) := by
  set H := homSpace T (twist Q V)
  have hf0 : ∀ f : H, ∀ x, f.1.2 (T.arr 0 x) = f.1.1 x := fun f x =>
    LinearMap.congr_fun (f.2 0) x
  have hf1 : ∀ f : H, ∀ x, f.1.2 (T.arr 1 x) = (dg _ (f.1.1 x).1, dg _ (f.1.1 x).2) :=
    fun f x => LinearMap.congr_fun (f.2 1) x
  have hf2 : ∀ f : H, ∀ x, f.1.2 (T.arr 2 x) =
      (qm Q _ (f.1.1 x).1, qm Q _ (f.1.1 x).2 + nm V.arr (f.1.1 x).1) :=
    fun f x => LinearMap.congr_fun (f.2 2) x
  let lin : H →ₗ[ℂ] (T.V₁ →ₗ[ℂ] (Fin 3 → V.V₀)) :=
    LinearMap.llcomp ℂ T.V₁ _ _ (LinearMap.fst ℂ _ _) ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ H.subtype
  have hlin : ∀ f, lin f ∈ LinearMap.ker (Lmap T V.V₀ Q) := by
    intro f
    rw [LinearMap.mem_ker]
    refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    · change (f.1.2 (T.arr 1 x)).1 - dg _ (f.1.2 (T.arr 0 x)).1 = 0
      simp only [hf1, hf0, sub_self]
    · change (f.1.2 (T.arr 2 x)).1 - qm Q _ (f.1.2 (T.arr 0 x)).1 = 0
      simp only [hf2, hf0, sub_self]
  have hrange₀ : LinearMap.range lin = LinearMap.ker (Lmap T V.V₀ Q) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      exact hlin f
    intro g hg
    obtain ⟨h₀, hh₀⟩ := hc g hg
    have hg' := LinearMap.mem_ker.mp hg
    have e1 : ∀ x, g (T.arr 1 x) = dg _ (g (T.arr 0 x)) := fun x =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hg') x)
    have e2 : ∀ x, g (T.arr 2 x) = qm Q _ (g (T.arr 0 x)) := fun x =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.snd hg') x)
    have e3 : ∀ x, h₀ (T.arr 1 x) = dg _ (h₀ (T.arr 0 x)) := fun x =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hh₀) x)
    have e4 : ∀ x, h₀ (T.arr 2 x) = qm Q _ (h₀ (T.arr 0 x)) + nm V.arr (g (T.arr 0 x)) :=
      fun x => by
        have := LinearMap.congr_fun (congrArg Prod.snd hh₀) x
        rw [Lmap_snd] at this
        rw [← sub_eq_iff_eq_add']
        exact this
    let f1 : T.V₁ →ₗ[ℂ] (twist Q V).V₁ := LinearMap.prod g h₀
    refine ⟨⟨(f1 ∘ₗ T.arr 0, f1), fun j => LinearMap.ext fun x => ?_⟩, ?_⟩
    · rcases fin3_cases j with rfl | rfl | rfl
      · rfl
      · exact Prod.ext (e1 x) (e3 x)
      · exact Prod.ext (e2 x) (e4 x)
    · exact LinearMap.fst_prod g h₀
  let lin' : LinearMap.ker (Lmap T V.V₁ Q) →ₗ[ℂ]
      (T.V₀ →ₗ[ℂ] (twist Q V).V₀) × (T.V₁ →ₗ[ℂ] (twist Q V).V₁) :=
    LinearMap.prod (LinearMap.llcomp ℂ T.V₀ _ _ (LinearMap.inr ℂ _ _) ∘ₗ
        LinearMap.lcomp ℂ _ (T.arr 0))
      (LinearMap.llcomp ℂ T.V₁ _ _ (LinearMap.inr ℂ _ _)) ∘ₗ
      (LinearMap.ker (Lmap T V.V₁ Q)).subtype
  have hlin' : ∀ h, lin' h ∈ H := by
    rintro ⟨h, hh⟩ j
    have hh' := LinearMap.mem_ker.mp hh
    refine LinearMap.ext fun x => ?_
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · refine Prod.ext (map_zero (dg V.V₀)).symm ?_
      exact sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hh') x)
    · refine Prod.ext (map_zero (qm Q V.V₀)).symm ?_
      change h (T.arr 2 x) = qm Q _ (h (T.arr 0 x)) + nm V.arr 0
      rw [map_zero, add_zero]
      exact sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.snd hh') x)
  let ι : LinearMap.ker (Lmap T V.V₁ Q) →ₗ[ℂ] H := LinearMap.codRestrict _ lin' hlin'
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨h, hh⟩ h0
    apply Subtype.ext
    refine LinearMap.ext fun y => ?_
    have := LinearMap.congr_fun (congrArg (fun f : H => f.1.2) h0) y
    exact congrArg Prod.snd this
  have hrange : LinearMap.range ι = LinearMap.ker lin := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun y => rfl
    · intro f hf
      have hf' : ∀ y, (f.1.2 y).1 = 0 := fun y =>
        LinearMap.congr_fun (LinearMap.mem_ker.mp hf) y
      let h : T.V₁ →ₗ[ℂ] (Fin 3 → V.V₁) := LinearMap.snd ℂ _ _ ∘ₗ f.1.2
      have hh : h ∈ LinearMap.ker (Lmap T V.V₁ Q) := by
        rw [LinearMap.mem_ker]
        refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
        · change (f.1.2 (T.arr 1 x)).2 - dg _ (f.1.2 (T.arr 0 x)).2 = 0
          simp only [hf1, hf0, sub_self]
        · change (f.1.2 (T.arr 2 x)).2 - qm Q _ (f.1.2 (T.arr 0 x)).2 = 0
          have h0 : (f.1.1 x).1 = 0 := by rw [← hf0]; exact hf' _
          simp only [hf2, hf0, h0, map_zero, add_zero, sub_self]
      refine ⟨⟨h, hh⟩, Subtype.ext (Prod.ext (LinearMap.ext fun x => ?_)
        (LinearMap.ext fun y => ?_))⟩
      · change ((0 : Fin 3 → V.V₀), (f.1.2 (T.arr 0 x)).2) = f.1.1 x
        rw [hf0]
        refine Prod.ext ?_ rfl
        rw [← hf0]; exact (hf' _).symm
      · change ((0 : Fin 3 → V.V₀), (f.1.2 y).2) = f.1.2 y
        exact Prod.ext (hf' y).symm rfl
  exact hdim_eq_add_of_range lin _ ι hrange₀ hι hrange

theorem hdim_twist_right (V : KMod)
    (hc : ∀ h ∈ LinearMap.ker (Rmap T V.V₁ Q),
      ((0 : (Fin 3 → V.V₀) →ₗ[ℂ] T.V₁), T.arr 0 ∘ₗ h ∘ₗ nm V.arr) ∈
        LinearMap.range (Rmap T V.V₀ Q)) :
    hdim (twist Q V) T = finrank ℂ (LinearMap.ker (Rmap T V.V₀ Q)) +
      finrank ℂ (LinearMap.ker (Rmap T V.V₁ Q)) := by
  set H := homSpace (twist Q V) T
  have hf0 : ∀ f : H, ∀ y, f.1.2 y = T.arr 0 (f.1.1 y) := fun f y =>
    LinearMap.congr_fun (f.2 0) y
  have hf1 : ∀ f : H, ∀ y : (twist Q V).V₀,
      f.1.2 (dg _ y.1, dg _ y.2) = T.arr 1 (f.1.1 y) :=
    fun f y => LinearMap.congr_fun (f.2 1) y
  have hf2 : ∀ f : H, ∀ y : (twist Q V).V₀,
      f.1.2 (qm Q _ y.1, qm Q _ y.2 + nm V.arr y.1) = T.arr 2 (f.1.1 y) :=
    fun f y => LinearMap.congr_fun (f.2 2) y
  let lin : H →ₗ[ℂ] ((Fin 3 → V.V₁) →ₗ[ℂ] T.V₀) :=
    LinearMap.lcomp ℂ T.V₀ (LinearMap.inr ℂ _ _) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ H.subtype
  have hlin : ∀ f, lin f ∈ LinearMap.ker (Rmap T V.V₁ Q) := by
    intro f
    rw [LinearMap.mem_ker]
    refine Prod.ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_)
    · change T.arr 1 (f.1.1 (0, u)) - T.arr 0 (f.1.1 (0, dg _ u)) = 0
      have e := hf1 f (0, u)
      rw [hf0] at e
      simp only [map_zero] at e
      rw [← e, sub_self]
    · change T.arr 2 (f.1.1 (0, u)) - T.arr 0 (f.1.1 (0, qm Q _ u)) = 0
      have e := hf2 f (0, u)
      rw [hf0] at e
      simp only [map_zero, add_zero] at e
      rw [← e, sub_self]
  let π : H →ₗ[ℂ] LinearMap.ker (Rmap T V.V₁ Q) := LinearMap.codRestrict _ lin hlin
  have hπ : Function.Surjective π := by
    rintro ⟨h, hh⟩
    obtain ⟨g₀, hg₀⟩ := hc h hh
    have hh' := LinearMap.mem_ker.mp hh
    have e1 : ∀ u, T.arr 1 (g₀ u) = T.arr 0 (g₀ (dg _ u)) := fun u =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hg₀) u)
    have e2 : ∀ u, T.arr 2 (g₀ u) = T.arr 0 (g₀ (qm Q _ u)) + T.arr 0 (h (nm V.arr u)) :=
      fun u => by
        have := LinearMap.congr_fun (congrArg Prod.snd hg₀) u
        rw [Rmap_snd] at this
        rw [← sub_eq_iff_eq_add']
        exact this
    have e3 : ∀ u, T.arr 1 (h u) = T.arr 0 (h (dg _ u)) := fun u =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hh') u)
    have e4 : ∀ u, T.arr 2 (h u) = T.arr 0 (h (qm Q _ u)) := fun u =>
      sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.snd hh') u)
    let f0 : (twist Q V).V₀ →ₗ[ℂ] T.V₀ := LinearMap.coprod g₀ h
    refine ⟨⟨(f0, T.arr 0 ∘ₗ f0), fun j => LinearMap.ext fun y => ?_⟩, ?_⟩
    · rcases fin3_cases j with rfl | rfl | rfl
      · rfl
      · change T.arr 0 (g₀ (dg _ y.1) + h (dg _ y.2)) = T.arr 1 (g₀ y.1 + h y.2)
        simp only [map_add, e1, e3]
      · change T.arr 0 (g₀ (qm Q _ y.1) + h (qm Q _ y.2 + nm V.arr y.1)) =
          T.arr 2 (g₀ y.1 + h y.2)
        simp only [map_add, e2, e4]
        abel
    · refine Subtype.ext (LinearMap.ext fun u => ?_)
      change g₀ 0 + h u = h u
      rw [map_zero, zero_add]
  let lin' : LinearMap.ker (Rmap T V.V₀ Q) →ₗ[ℂ]
      ((twist Q V).V₀ →ₗ[ℂ] T.V₀) × ((twist Q V).V₁ →ₗ[ℂ] T.V₁) :=
    LinearMap.prod (LinearMap.lcomp ℂ T.V₀ (LinearMap.fst ℂ _ _))
      (LinearMap.llcomp ℂ _ T.V₀ T.V₁ (T.arr 0) ∘ₗ LinearMap.lcomp ℂ T.V₀ (LinearMap.fst ℂ _ _)) ∘ₗ
      (LinearMap.ker (Rmap T V.V₀ Q)).subtype
  have hlin' : ∀ g, lin' g ∈ H := by
    rintro ⟨g, hg⟩ j
    have hg' := LinearMap.mem_ker.mp hg
    refine LinearMap.ext fun y => ?_
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · exact (sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst hg') y.1)).symm
    · exact (sub_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.snd hg') y.1)).symm
  let ι : LinearMap.ker (Rmap T V.V₀ Q) →ₗ[ℂ] H := LinearMap.codRestrict _ lin' hlin'
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, hg⟩ h0
    apply Subtype.ext
    refine LinearMap.ext fun u => ?_
    exact LinearMap.congr_fun (congrArg (fun f : H => f.1.1) h0) (u, 0)
  have hrange : LinearMap.range ι = LinearMap.ker π := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      exact Subtype.ext (LinearMap.ext fun u => map_zero (g.1 : (Fin 3 → V.V₀) →ₗ[ℂ] T.V₀))
    · intro f hf
      have hf' : ∀ u, f.1.1 (0, u) = 0 := fun u =>
        LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hf)) u
      have hsplit : ∀ y : (twist Q V).V₀, f.1.1 y = f.1.1 (y.1, 0) := fun y => by
        have : y = (y.1, 0) + (0, y.2) := by simp
        conv_lhs => rw [this]
        rw [map_add, hf', add_zero]
      let g : (Fin 3 → V.V₀) →ₗ[ℂ] T.V₀ := f.1.1 ∘ₗ LinearMap.inl ℂ _ _
      have hg : g ∈ LinearMap.ker (Rmap T V.V₀ Q) := by
        rw [LinearMap.mem_ker]
        refine Prod.ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_)
        · change T.arr 1 (f.1.1 (u, 0)) - T.arr 0 (f.1.1 (dg _ u, 0)) = 0
          have e := hf1 f (u, 0)
          rw [hf0] at e
          simp only [map_zero] at e
          rw [← e, sub_self]
        · change T.arr 2 (f.1.1 (u, 0)) - T.arr 0 (f.1.1 (qm Q _ u, 0)) = 0
          have e := hf2 f (u, 0)
          rw [hf0] at e
          simp only [map_zero, zero_add] at e
          rw [hsplit (qm Q _ u, nm V.arr u)] at e
          exact sub_eq_zero.mpr e.symm
      refine ⟨⟨g, hg⟩, Subtype.ext (Prod.ext (LinearMap.ext fun y => ?_)
        (LinearMap.ext fun y => ?_))⟩
      · change f.1.1 (y.1, 0) = f.1.1 y
        rw [← hsplit]
      · change T.arr 0 (f.1.1 (y.1, 0)) = f.1.2 y
        rw [hf0, ← hsplit]
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := ℂ) π
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, ← hrange,
    LinearMap.finrank_range_of_inj hι] at h1
  change finrank ℂ H = _
  omega

end KMod

end

end B0078
