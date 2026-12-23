module

public import B0077.States.Complement

@[expose] public section

namespace B0077

open Matrix Finset

variable {m : ℕ} {D : Fin (m + 1) → ℕ}

def siteSlice (ψ : (∀ i, Fin (D i)) → ℂ) (x : Fin (D 0)) :
    (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  fun w => ψ (Fin.cons x w)

theorem zero_notMem_map_succ (A : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ A.map (Fin.succEmb m) := by
  simp [Fin.succ_ne_zero]

theorem succ_mem_map_succ_iff (A : Finset (Fin m)) (i : Fin m) :
    i.succ ∈ A.map (Fin.succEmb m) ↔ i ∈ A :=
  Finset.mem_map' _

variable (D) in
def restrictSucc (A : Finset (Fin m))
    (y : ∀ i : {i // i ∈ A.map (Fin.succEmb m)}, Fin (D i)) :
    ∀ i : {i // i ∈ A}, Fin (D i.1.succ) :=
  fun i => y ⟨i.1.succ, (succ_mem_map_succ_iff A i.1).mpr i.2⟩

theorem restrictSucc_bijective (A : Finset (Fin m)) : Function.Bijective (restrictSucc D A) := by
  constructor
  · intro y y' h
    funext ⟨j, hj⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact congrFun h ⟨i, hi⟩
  · intro z
    refine ⟨fun j => Fin.cases (motive := fun j => j ∈ A.map (Fin.succEmb m) → Fin (D j))
      (fun h => absurd h (zero_notMem_map_succ A))
      (fun i h => z ⟨i, (succ_mem_map_succ_iff A i).mp h⟩) j.1 j.2, ?_⟩
    funext i
    rfl

variable (D) in
def splitCompl (A : Finset (Fin m))
    (p : Fin (D 0) × ∀ i : {i // i ∉ A}, Fin (D i.1.succ)) :
    ∀ i : {i // i ∉ A.map (Fin.succEmb m)}, Fin (D i) :=
  fun j => Fin.cases (motive := fun j => j ∉ A.map (Fin.succEmb m) → Fin (D j))
    (fun _ => p.1) (fun i h => p.2 ⟨i, fun hi => h ((succ_mem_map_succ_iff A i).mpr hi)⟩) j.1 j.2

theorem splitCompl_bijective (A : Finset (Fin m)) : Function.Bijective (splitCompl D A) := by
  constructor
  · intro p p' h
    have h0 := congrFun h ⟨0, zero_notMem_map_succ A⟩
    refine Prod.ext h0 ?_
    funext i
    exact congrFun h ⟨i.1.succ, fun hi => i.2 ((succ_mem_map_succ_iff A i.1).mp hi)⟩
  · intro u
    refine ⟨(u ⟨0, zero_notMem_map_succ A⟩,
      fun i => u ⟨i.1.succ, fun hi => i.2 ((succ_mem_map_succ_iff A i.1).mp hi)⟩), ?_⟩
    funext ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => rfl
    | succ i => rfl

theorem symm_splitCompl (A : Finset (Fin m)) (y : ∀ i : {i // i ∈ A.map (Fin.succEmb m)}, Fin (D i))
    (x : Fin (D 0)) (v : ∀ i : {i // i ∉ A}, Fin (D i.1.succ)) :
    (Equiv.piEquivPiSubtypeProd (· ∈ A.map (Fin.succEmb m)) (fun i => Fin (D i))).symm
        (y, splitCompl D A (x, v)) =
      Fin.cons x ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i.succ))).symm
        (restrictSucc D A y, v)) := by
  funext j
  induction j using Fin.cases with
  | zero =>
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, zero_notMem_map_succ A, splitCompl]
  | succ i =>
    by_cases hi : i ∈ A
    · have hi' : i.succ ∈ A.map (Fin.succEmb m) := (succ_mem_map_succ_iff A i).mpr hi
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hi', restrictSucc]
    · have hi' : i.succ ∉ A.map (Fin.succEmb m) := fun h => hi ((succ_mem_map_succ_iff A i).mp h)
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hi', splitCompl]

theorem reducedState_map_succ (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset (Fin m)) :
    reducedState ψ (A.map (Fin.succEmb m)) =
      (∑ x, reducedState (siteSlice ψ x) A).submatrix (restrictSucc D A) (restrictSucc D A) := by
  ext y y'
  rw [submatrix_apply, Matrix.sum_apply]
  simp only [reducedState]
  rw [← (Fintype.sum_bijective _ (splitCompl_bijective A) _ _ fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
  rw [symm_splitCompl, symm_splitCompl]
  rfl

theorem averageEntanglementEntropy_succ (ψ : (∀ i, Fin (D i)) → ℂ) :
    averageEntanglementEntropy ψ = (∑ A : Finset (Fin m),
      vonNeumannEntropy (reducedState ψ (A.map (Fin.succEmb m)))) / 2 ^ m := by
  let g : Bool × Finset (Fin m) → Finset (Fin (m + 1)) :=
    fun p => if p.1 then (p.2.map (Fin.succEmb m))ᶜ else p.2.map (Fin.succEmb m)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨b, A⟩ ⟨b', A'⟩ h
      cases b <;> cases b' <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at h
      · rw [Finset.map_injective _ h]
      · have h0 := zero_notMem_map_succ A
        rw [h] at h0
        exact absurd (Finset.mem_compl.mpr (zero_notMem_map_succ A')) h0
      · have h0 := zero_notMem_map_succ A'
        rw [← h] at h0
        exact absurd (Finset.mem_compl.mpr (zero_notMem_map_succ A)) h0
      · rw [Finset.map_injective _ (compl_injective h)]
    · intro S
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · refine ⟨(true, ({i : Fin m | i.succ ∉ S} : Finset (Fin m))), ?_⟩
        ext j
        induction j using Fin.cases with
        | zero => simp [g, h0]
        | succ i => simp [g]
      · refine ⟨(false, ({i : Fin m | i.succ ∈ S} : Finset (Fin m))), ?_⟩
        ext j
        induction j using Fin.cases with
        | zero => simp [g, h0]
        | succ i => simp [g]
  have h₁ : ∀ A, vonNeumannEntropy (reducedState ψ (g (true, A))) =
      vonNeumannEntropy (reducedState ψ (A.map (Fin.succEmb m))) :=
    fun A => vonNeumannEntropy_reducedState_compl ψ _
  have h₂ : ∀ A, vonNeumannEntropy (reducedState ψ (g (false, A))) =
      vonNeumannEntropy (reducedState ψ (A.map (Fin.succEmb m))) := fun A => rfl
  rw [averageEntanglementEntropy, ← Fintype.sum_bijective g hg _ _ fun _ => rfl,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [h₁, h₂, Fintype.card_fin]
  ring

def postMeasurementVector (ψ : (∀ i, Fin (D i)) → ℂ) (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ)
    (z : Fin (D 0)) : (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  fun w => ∑ x, star (B x z) * ψ (Fin.cons x w)

theorem sum_mul_star_of_mul_conjTranspose {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (hB : B * Bᴴ = 1) (a b : Fin d → ℂ) :
    ∑ z, (∑ x, star (B x z) * a x) * star (∑ x, star (B x z) * b x) = ∑ x, a x * star (b x) := by
  calc ∑ z, (∑ x, star (B x z) * a x) * star (∑ x, star (B x z) * b x)
      = ∑ z, ∑ x, ∑ x', star (B x z) * a x * (B x' z * star (b x')) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        simp only [star_mul', star_star]
    _ = ∑ x, ∑ x', ∑ z, star (B x z) * a x * (B x' z * star (b x')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ x', a x * star (b x') * (if x' = x then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        have h := congrFun (congrFun hB x') x
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
        rw [← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ x, a x * star (b x) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem sum_reducedState_postMeasurementVector (ψ : (∀ i, Fin (D i)) → ℂ)
    (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (hB : B * Bᴴ = 1) (A : Finset (Fin m)) :
    ∑ z, reducedState (postMeasurementVector ψ B z) A = ∑ x, reducedState (siteSlice ψ x) A := by
  ext y y'
  simp only [Matrix.sum_apply, reducedState, postMeasurementVector, siteSlice]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (D 0))]
  exact Finset.sum_congr rfl fun v _ => sum_mul_star_of_mul_conjTranspose B hB _ _

end B0077
