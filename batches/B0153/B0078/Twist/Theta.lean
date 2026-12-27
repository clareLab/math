module

public import B0078.Bundles.Theta
public import B0078.Twist.Choice

@[expose] public section

open Module Function

namespace B0078

noncomputable section

namespace Curve

open KMod

abbrev ιM : Type := Fin 3 ⊕ Fin 3

def nM : ιM → ℕ := Sum.elim (fun _ => 6) (fun _ => 9)

def idxM : ιM → Fin 3 := Sum.elim id id

def τd : (ιM → K) →ₗ[K] (ιM → K) where
  toFun u c := ((idxM c : ℕ) : ℂ) • u c
  map_add' _u _v := funext fun _c => smul_add _ _ _
  map_smul' a _u := funext fun _c => smul_comm _ a _

def τq (Q : Matrix (Fin 3) (Fin 3) ℂ) : (ιM → K) →ₗ[K] (ιM → K) where
  toFun u := Sum.elim (fun i => ∑ j, Q i j • u (Sum.inl j))
    (fun i => ∑ j, Q i j • u (Sum.inr j) + sec i * u (Sum.inl i))
  map_add' u v := by
    funext c
    cases c with
    | inl i => simp [smul_add, Finset.sum_add_distrib]
    | inr i => simp [smul_add, Finset.sum_add_distrib, mul_add]; abel
  map_smul' a u := by
    funext c
    cases c with
    | inl i => simp [Finset.mul_sum]
    | inr i => simp [Finset.mul_sum, mul_add, mul_left_comm]

def τM (Q : Matrix (Fin 3) (Fin 3) ℂ) : Fin 3 → (ιM → K) →ₗ[K] (ιM → K) :=
  ![LinearMap.id, τd, τq Q]

lemma τq_inl (Q : Matrix (Fin 3) (Fin 3) ℂ) (u : ιM → K) (i : Fin 3) :
    τq Q u (Sum.inl i) = ∑ j, Q i j • u (Sum.inl j) := rfl

lemma τq_inr (Q : Matrix (Fin 3) (Fin 3) ℂ) (u : ιM → K) (i : Fin 3) :
    τq Q u (Sum.inr i) = ∑ j, Q i j • u (Sum.inr j) + sec i * u (Sum.inl i) := rfl

lemma sec_zero : sec 0 = 1 := rfl

abbrev zeroSource (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] : KMod where
  V₀ := Fin 0 → ℂ
  V₁ := A
  arr _ := 0

abbrev sumZeroSource (X : KMod) : KMod := sum X (zeroSource X.V₀)

variable (Q : Matrix (Fin 3) (Fin 3) ℂ) {X : KMod}

lemma dg_single {Y : Type} [AddCommGroup Y] [Module ℂ Y] (k : Fin 3) (x : Y) :
    dg Y (Pi.single k x) = ((k : ℕ) : ℂ) • Pi.single k x := by
  funext i
  by_cases h : i = k
  · subst h; simp [dg_apply]
  · simp [dg_apply, h]

lemma qm_single' {Y : Type} [AddCommGroup Y] [Module ℂ Y] (k : Fin 3) (x : Y) :
    qm Q Y (Pi.single k x) = fun i => Q i k • x := by
  funext i
  rw [qm_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma nm_single {Y Y' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
    (a : Fin 3 → Y →ₗ[ℂ] Y') (k : Fin 3) (x : Y) :
    nm a (Pi.single k x) = Pi.single k (a k x) := by
  funext i
  by_cases h : i = k
  · subst h; simp [nm_apply]
  · simp [nm_apply, h]

lemma cast_fin_ne {i k : Fin 3} (h : i ≠ k) : ((i : ℕ) : ℂ) ≠ ((k : ℕ) : ℂ) := by
  intro h'
  exact h (Fin.val_injective (Nat.cast_injective h'))

lemma sum_smul_at_inl (f : Fin 3 → (ιM → K)) (hf : ∀ i c, idxM c ≠ i → f i c = 0)
    (k i₀ : Fin 3) : (∑ i, Q i k • f i) (Sum.inl i₀) = Q i₀ k • f i₀ (Sum.inl i₀) := by
  rw [Finset.sum_apply, Finset.sum_eq_single i₀]
  · rfl
  · intro b _ hb
    rw [Pi.smul_apply, hf b (Sum.inl i₀) (Ne.symm hb), smul_zero]
  · simp

lemma sum_smul_at_inr (f : Fin 3 → (ιM → K)) (hf : ∀ i c, idxM c ≠ i → f i c = 0)
    (k i₀ : Fin 3) : (∑ i, Q i k • f i) (Sum.inr i₀) = Q i₀ k • f i₀ (Sum.inr i₀) := by
  rw [Finset.sum_apply, Finset.sum_eq_single i₀]
  · rfl
  · intro b _ hb
    rw [Pi.smul_apply, hf b (Sum.inr i₀) (Ne.symm hb), smul_zero]
  · simp

lemma τq_inl_van (v : ιM → K) (k : Fin 3) (hv : ∀ c, idxM c ≠ k → v c = 0) (i₀ : Fin 3) :
    τq Q v (Sum.inl i₀) = Q i₀ k • v (Sum.inl k) := by
  rw [τq_inl, Finset.sum_eq_single k]
  · intro b _ hb; rw [hv (Sum.inl b) hb, smul_zero]
  · simp

lemma τq_inr_van (v : ιM → K) (k : Fin 3) (hv : ∀ c, idxM c ≠ k → v c = 0) (i₀ : Fin 3) :
    τq Q v (Sum.inr i₀) = Q i₀ k • v (Sum.inr k) + sec i₀ * v (Sum.inl i₀) := by
  rw [τq_inr, Finset.sum_eq_single k]
  · intro b _ hb; rw [hv (Sum.inr b) hb, smul_zero]
  · simp

section Formula

variable {Q} (ω : ΘV (τM Q) (twist Q X))

def cA (k : Fin 3) : X.V₀ →ₗ[ℂ] (ιM → K) :=
  ω.1.1 ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ LinearMap.single ℂ (fun _ : Fin 3 => X.V₀) k

def cB (k : Fin 3) : X.V₁ →ₗ[ℂ] (ιM → K) :=
  ω.1.1 ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.single ℂ (fun _ : Fin 3 => X.V₁) k

lemma Θ_zero (y : (twist Q X).V₀) : ω.1.2 y = ω.1.1 y := LinearMap.congr_fun (ω.2 0) y

lemma Θ_one (y : (twist Q X).V₀) : ω.1.1 (dg _ y.1, dg _ y.2) = τd (ω.1.1 y) := by
  rw [← Θ_zero]
  exact LinearMap.congr_fun (ω.2 1) y

lemma Θ_two (y : (twist Q X).V₀) :
    ω.1.1 (qm Q _ y.1, qm Q _ y.2 + nm X.arr y.1) = τq Q (ω.1.1 y) := by
  rw [← Θ_zero]
  exact LinearMap.congr_fun (ω.2 2) y

lemma Θ_dec (y : (twist Q X).V₀) :
    ω.1.1 y = ∑ k, cA ω k (y.1 k) + ∑ k, cB ω k (y.2 k) := by
  have h1 : ω.1.1 y = (ω.1.1 ∘ₗ LinearMap.inl ℂ _ _) y.1 + (ω.1.1 ∘ₗ LinearMap.inr ℂ _ _) y.2 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have h2 : (ω.1.1 ∘ₗ LinearMap.inl ℂ (Fin 3 → X.V₀) (Fin 3 → X.V₁)) y.1 =
      ∑ k, cA ω k (y.1 k) := by
    conv_lhs => rw [← Finset.univ_sum_single y.1]
    rw [map_sum]
    rfl
  have h3 : (ω.1.1 ∘ₗ LinearMap.inr ℂ (Fin 3 → X.V₀) (Fin 3 → X.V₁)) y.2 =
      ∑ k, cB ω k (y.2 k) := by
    conv_lhs => rw [← Finset.univ_sum_single y.2]
    rw [map_sum]
    rfl
  rw [h1, h2, h3]

lemma cA_van {k : Fin 3} (x : X.V₀) {c : ιM} (hc : idxM c ≠ k) : cA ω k x c = 0 := by
  have h := congrFun (Θ_one ω (Pi.single k x, 0)) c
  simp only [dg_single, map_zero] at h
  rw [show ((((k : ℕ) : ℂ) • Pi.single k x, (0 : Fin 3 → X.V₁)) : (twist Q X).V₀) =
    ((k : ℕ) : ℂ) • ((Pi.single k x, 0) : (twist Q X).V₀) by simp, map_smul] at h
  change ((k : ℕ) : ℂ) • cA ω k x c = ((idxM c : ℕ) : ℂ) • cA ω k x c at h
  have h2 : (((k : ℕ) : ℂ) - ((idxM c : ℕ) : ℂ)) • cA ω k x c = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (cast_fin_ne (Ne.symm hc)))

lemma cB_van {k : Fin 3} (y : X.V₁) {c : ιM} (hc : idxM c ≠ k) : cB ω k y c = 0 := by
  have h := congrFun (Θ_one ω (0, Pi.single k y)) c
  simp only [dg_single, map_zero] at h
  rw [show (((0 : Fin 3 → X.V₀), ((k : ℕ) : ℂ) • Pi.single k y) : (twist Q X).V₀) =
    ((k : ℕ) : ℂ) • ((0, Pi.single k y) : (twist Q X).V₀) by simp, map_smul] at h
  change ((k : ℕ) : ℂ) • cB ω k y c = ((idxM c : ℕ) : ℂ) • cB ω k y c at h
  have h2 : (((k : ℕ) : ℂ) - ((idxM c : ℕ) : ℂ)) • cB ω k y c = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (cast_fin_ne (Ne.symm hc)))

lemma sum_cA_at (v : Fin 3 → X.V₀) (c : ιM) :
    (∑ k, cA ω k (v k)) c = cA ω (idxM c) (v (idxM c)) c := by
  rw [Finset.sum_apply, Finset.sum_eq_single (idxM c)]
  · intro k _ hk; exact cA_van ω _ (Ne.symm hk)
  · simp

lemma sum_cB_at (v : Fin 3 → X.V₁) (c : ιM) :
    (∑ k, cB ω k (v k)) c = cB ω (idxM c) (v (idxM c)) c := by
  rw [Finset.sum_apply, Finset.sum_eq_single (idxM c)]
  · intro k _ hk; exact cB_van ω _ (Ne.symm hk)
  · simp

lemma relA (k : Fin 3) (x : X.V₀) :
    (∑ i, Q i k • cA ω i x) + cB ω k (X.arr k x) = τq Q (cA ω k x) := by
  have h := Θ_two ω (Pi.single k x, 0)
  simp only [qm_single', map_zero, zero_add, nm_single] at h
  rw [Θ_dec] at h
  refine Eq.trans ?_ h
  congr 1
  · exact Finset.sum_congr rfl fun i _ => (map_smul (cA ω i) _ _).symm
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp

lemma relB (k : Fin 3) (y : X.V₁) : (∑ i, Q i k • cB ω i y) = τq Q (cB ω k y) := by
  have h := Θ_two ω (0, Pi.single k y)
  simp only [qm_single', map_zero, add_zero] at h
  rw [Θ_dec] at h
  refine Eq.trans ?_ h
  simp [map_smul]

variable (hQ : Q ∈ offDiag)
include hQ

lemma cancel_Q {i k : Fin 3} (h : i ≠ k) {a b : K} (hab : Q i k • a = Q i k • b) : a = b :=
  smul_right_injective K (hQ i k h) hab

lemma cA_inl (i : Fin 3) (x : X.V₀) : cA ω i x (Sum.inl i) = cA ω 0 x (Sum.inl 0) := by
  by_cases hi : i = 0
  · subst hi; rfl
  have h := congrFun (relA ω 0 x) (Sum.inl i)
  rw [Pi.add_apply, sum_smul_at_inl Q _ (fun i c hc => cA_van ω x hc),
    cB_van ω _ (show idxM (Sum.inl i) ≠ 0 from hi), add_zero,
    τq_inl_van Q _ 0 (fun c hc => cA_van ω x hc)] at h
  exact cancel_Q hQ hi h

omit hQ in
lemma cB_inl_zero (y : X.V₁) : cB ω 0 y (Sum.inl 0) = 0 := by
  have h := congrFun (relB ω 0 y) (Sum.inr 0)
  rw [sum_smul_at_inr Q _ (fun i c hc => cB_van ω y hc),
    τq_inr_van Q _ 0 (fun c hc => cB_van ω y hc), sec_zero, one_mul] at h
  have := congrArg (fun t => t - Q 0 0 • cB ω 0 y (Sum.inr 0)) h
  simpa using this.symm

lemma cB_inl (i : Fin 3) (y : X.V₁) : cB ω i y (Sum.inl i) = 0 := by
  by_cases hi : i = 0
  · subst hi; exact cB_inl_zero ω y
  have h := congrFun (relB ω 0 y) (Sum.inl i)
  rw [sum_smul_at_inl Q _ (fun i c hc => cB_van ω y hc),
    τq_inl_van Q _ 0 (fun c hc => cB_van ω y hc)] at h
  rw [cancel_Q hQ hi h]
  exact cB_inl_zero ω y

lemma cB_inr (i : Fin 3) (y : X.V₁) : cB ω i y (Sum.inr i) = cB ω 0 y (Sum.inr 0) := by
  by_cases hi : i = 0
  · subst hi; rfl
  have h := congrFun (relB ω 0 y) (Sum.inr i)
  rw [sum_smul_at_inr Q _ (fun i c hc => cB_van ω y hc),
    τq_inr_van Q _ 0 (fun c hc => cB_van ω y hc),
    cB_van ω y (show idxM (Sum.inl i) ≠ 0 from hi), mul_zero, add_zero] at h
  exact cancel_Q hQ hi h

lemma cA_inr (i : Fin 3) (x : X.V₀) : cA ω i x (Sum.inr i) = cA ω 0 x (Sum.inr 0) := by
  by_cases hi : i = 0
  · subst hi; rfl
  have h := congrFun (relA ω 0 x) (Sum.inr i)
  rw [Pi.add_apply, sum_smul_at_inr Q _ (fun i c hc => cA_van ω x hc),
    cB_van ω _ (show idxM (Sum.inr i) ≠ 0 from hi), add_zero,
    τq_inr_van Q _ 0 (fun c hc => cA_van ω x hc),
    cA_van ω x (show idxM (Sum.inl i) ≠ 0 from hi), mul_zero, add_zero] at h
  exact cancel_Q hQ hi h

lemma cB_arr (k : Fin 3) (x : X.V₀) :
    cB ω 0 (X.arr k x) (Sum.inr 0) = sec k * cA ω 0 x (Sum.inl 0) := by
  have h := congrFun (relA ω k x) (Sum.inr k)
  rw [Pi.add_apply, sum_smul_at_inr Q _ (fun i c hc => cA_van ω x hc),
    τq_inr_van Q _ k (fun c hc => cA_van ω x hc), add_left_cancel_iff] at h
  rw [← cB_inr ω hQ k, h, cA_inl ω hQ k]

lemma Θ_inl (y : (twist Q X).V₀) (i : Fin 3) :
    ω.1.1 y (Sum.inl i) = cA ω 0 (y.1 i) (Sum.inl 0) := by
  rw [Θ_dec, Pi.add_apply, sum_cA_at, sum_cB_at]
  change cA ω i (y.1 i) (Sum.inl i) + cB ω i (y.2 i) (Sum.inl i) = _
  rw [cA_inl ω hQ, cB_inl ω hQ, add_zero]

lemma Θ_inr (y : (twist Q X).V₀) (i : Fin 3) :
    ω.1.1 y (Sum.inr i) = cA ω 0 (y.1 i) (Sum.inr 0) + cB ω 0 (y.2 i) (Sum.inr 0) := by
  rw [Θ_dec, Pi.add_apply, sum_cA_at, sum_cB_at]
  change cA ω i (y.1 i) (Sum.inr i) + cB ω i (y.2 i) (Sum.inr i) = _
  rw [cA_inr ω hQ, cB_inr ω hQ]

end Formula

end Curve

end

end B0078
