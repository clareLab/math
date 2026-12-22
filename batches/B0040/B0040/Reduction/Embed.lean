module

public import B0040.CubeSystem.CubeTop

@[expose] public section

namespace B0040

section Embed

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {F K : Type*} [CommRing F] [Ring K]

def eMat (c : C → D) (γ : C → Kˣ) : Matrix D C K :=
  Matrix.of fun x S => if x = c S then (γ S : K) else 0

def fMat (c : C → D) (γ : C → Kˣ) : Matrix C D K :=
  Matrix.of fun S y => if y = c S then (((γ S)⁻¹ : Kˣ) : K) else 0

omit [Fintype C] in
theorem fMat_mul_eMat {c : C → D} (hc : Function.Injective c) (γ : C → Kˣ) :
    fMat c γ * eMat c γ = 1 := by
  ext S S'
  rw [Matrix.mul_apply, Finset.sum_eq_single (c S)]
  · by_cases h : S = S'
    · subst h
      simp [eMat, fMat]
    · have h' : ¬ c S = c S' := fun e => h (hc e)
      simp [eMat, fMat, h, h']
  · intro x _ hx
    simp [fMat, hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

def embMat (ι : F →+* K) (c : C → D) (γ : C → Kˣ) (g : Matrix C C F) : Matrix D D K :=
  1 + eMat c γ * ι.mapMatrix (g - 1) * fMat c γ

omit [Fintype D] in
theorem embMat_one (ι : F →+* K) (c : C → D) (γ : C → Kˣ) : embMat ι c γ 1 = 1 := by
  simp [embMat]

theorem embMat_mul (ι : F →+* K) {c : C → D} (hc : Function.Injective c) (γ : C → Kˣ)
    (g h : Matrix C C F) : embMat ι c γ (g * h) = embMat ι c γ g * embMat ι c γ h := by
  have hFE := fMat_mul_eMat hc γ
  set E := eMat c γ
  set Fm := fMat c γ
  set A := ι.mapMatrix (g - 1)
  set B := ι.mapMatrix (h - 1)
  have e : ι.mapMatrix (g * h - 1) = A + B + A * B := by
    rw [← map_mul, ← map_add, ← map_add]
    congr 1
    noncomm_ring
  have key : E * A * Fm * (E * B * Fm) = E * (A * B) * Fm := by
    calc E * A * Fm * (E * B * Fm) = E * A * (Fm * E) * B * Fm := by
          simp only [Matrix.mul_assoc]
      _ = E * (A * B) * Fm := by
          rw [hFE, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  simp only [embMat]
  rw [e]
  calc 1 + E * (A + B + A * B) * Fm = 1 + E * A * Fm + E * B * Fm + E * (A * B) * Fm := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel
    _ = (1 + E * A * Fm) * (1 + E * B * Fm) := by
        simp only [add_mul, mul_add, one_mul, mul_one, key]
        abel

def embHom (ι : F →+* K) {c : C → D} (hc : Function.Injective c) (γ : C → Kˣ) :
    Matrix C C F →* Matrix D D K where
  toFun := embMat ι c γ
  map_one' := embMat_one ι c γ
  map_mul' := embMat_mul ι hc γ

def embGL (ι : F →+* K) {c : C → D} (hc : Function.Injective c) (γ : C → Kˣ) :
    GL C F →* GL D K :=
  Units.map (embHom ι hc γ)

omit [Fintype D] in
theorem eMat_single_fMat (c : C → D) (γ : C → Kˣ) (S S' : C) (b : K) :
    eMat c γ * Matrix.single S S' b * fMat c γ =
      Matrix.single (c S) (c S') ((γ S : K) * b * (((γ S')⁻¹ : Kˣ) : K)) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single S']
  · rw [Matrix.mul_single_apply_same, Matrix.single_apply]
    simp only [eMat, fMat, Matrix.of_apply]
    by_cases hx : x = c S
    · by_cases hy : y = c S'
      · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx.symm, hy.symm⟩]
      · rw [ite_eq_right hy, mul_zero]
        have hn : ¬ (c S = x ∧ c S' = y) := fun h => hy h.2.symm
        rw [ite_eq_right hn]
    · rw [ite_eq_right hx, zero_mul, zero_mul]
      have hn : ¬ (c S = x ∧ c S' = y) := fun h => hx h.1.symm
      rw [ite_eq_right hn]
  · intro z _ hz
    rw [Matrix.mul_single_apply_of_ne (hbj := hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype D] in
theorem embMat_xm (ι : F →+* K) (c : C → D) (γ : C → Kˣ) (S S' : C) (a : F) :
    embMat ι c γ (xm S S' a) = xm (c S) (c S') ((γ S : K) * ι a * (((γ S')⁻¹ : Kˣ) : K)) := by
  have h1 : xm S S' a - 1 = Matrix.single S S' a := by simp [xm]
  have h2 : ι.mapMatrix (Matrix.single S S' a) = Matrix.single S S' (ι a) := by
    ext x y
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [embMat, h1, h2, eMat_single_fMat, xm]

theorem embGL_xg (ι : F →+* K) {c : C → D} (hc : Function.Injective c) (γ : C → Kˣ)
    {S S' : C} (h : S ≠ S') (a : F) :
    embGL ι hc γ (xg S S' a) = xg (c S) (c S') ((γ S : K) * ι a * (((γ S')⁻¹ : Kˣ) : K)) := by
  refine Units.ext ?_
  rw [embGL, Units.coe_map, coe_xg h, coe_xg (hc.ne h)]
  exact embMat_xm ι c γ S S' a

omit [Fintype D] in
theorem embMat_row (ι : F →+* K) (c : C → D) (γ : C → Kˣ) (g : Matrix C C F) (x : D)
    (hx : ∀ S, c S = x → ∀ y, g S y = if S = y then 1 else 0) (y : D) :
    embMat ι c γ g x y = if x = y then 1 else 0 := by
  have h0 : ∀ z, (eMat c γ * ι.mapMatrix (g - 1) : Matrix D C K) x z = 0 := fun z => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : x = c S
    · have := hx S hS.symm z
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, this, Matrix.one_apply]
    · simp [eMat, hS]
  rw [embMat, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Finset.sum_eq_zero (fun z _ => by rw [h0 z, zero_mul]), add_zero]

omit [Fintype D] in
theorem embMat_col (ι : F →+* K) (c : C → D) (γ : C → Kˣ) (g : Matrix C C F) (y : D)
    (hy : ∀ S, c S = y → ∀ x, g x S = if x = S then 1 else 0) (x : D) :
    embMat ι c γ g x y = if x = y then 1 else 0 := by
  have h0 : ∀ S, (ι.mapMatrix (g - 1) * fMat c γ : Matrix C D K) S y = 0 := fun S => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : y = c T
    · have := hy T hT.symm S
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, this, Matrix.one_apply]
    · simp [fMat, hT]
  rw [embMat, Matrix.add_apply, Matrix.one_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Finset.sum_eq_zero (fun S _ => by rw [h0 S, mul_zero]), add_zero]

end Embed

theorem commute_xm_of_unit {D K : Type*} [Fintype D] [DecidableEq D] [Ring K]
    (M : Matrix D D K) {s t : D} (a : K)
    (hrow : ∀ y, M t y = if t = y then 1 else 0) (hcol : ∀ x, M x s = if x = s then 1 else 0) :
    M * xm s t a = xm s t a * M := by
  have e1 : M * Matrix.single s t a = Matrix.single s t a := by
    ext x y
    rw [mul_single_apply_eq_ite, Matrix.single_apply]
    by_cases hy : t = y
    · rw [ite_eq_left hy, hcol]
      by_cases hx : x = s
      · rw [ite_eq_left hx, one_mul, ite_eq_left ⟨hx.symm, hy⟩]
      · rw [ite_eq_right hx, zero_mul]
        have hn : ¬ (s = x ∧ t = y) := fun h => hx h.1.symm
        rw [ite_eq_right hn]
    · rw [ite_eq_right hy]
      have hn : ¬ (s = x ∧ t = y) := fun h => hy h.2
      rw [ite_eq_right hn]
  have e2 : Matrix.single s t a * M = Matrix.single s t a := by
    ext x y
    rw [single_mul_apply_eq_ite, Matrix.single_apply]
    by_cases hx : s = x
    · rw [ite_eq_left hx, hrow]
      by_cases hy : t = y
      · rw [ite_eq_left hy, mul_one, ite_eq_left ⟨hx, hy⟩]
      · rw [ite_eq_right hy, mul_zero]
        have hn : ¬ (s = x ∧ t = y) := fun h => hy h.2
        rw [ite_eq_right hn]
    · rw [ite_eq_right hx]
      have hn : ¬ (s = x ∧ t = y) := fun h => hx h.1
      rw [ite_eq_right hn]
  rw [xm, mul_add, add_mul, mul_one, one_mul, e1, e2, add_comm]

end B0040
