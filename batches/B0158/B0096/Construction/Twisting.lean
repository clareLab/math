module

public import B0096.Construction.Salvetti

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet

section FaceBoundary

variable (k : Type*) [Field k] (X : PrecubicalSet) (b : Bool)

def faceBoundary (n : ℕ) : (X.cube (n + 1) →₀ k) →ₗ[k] (X.cube n →₀ k) :=
  linearCombination k fun x => ∑ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) • single (X.face i b x) 1

variable {k X b}

theorem faceBoundary_single (n : ℕ) (x : X.cube (n + 1)) :
    faceBoundary k X b n (single x 1) =
      ∑ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) • single (X.face i b x) 1 := by
  rw [faceBoundary, linearCombination_single, one_smul]

theorem sum_sum_face (n : ℕ) (x : X.cube (n + 2)) :
    (∑ j : Fin (n + 2), ∑ i : Fin (n + 1), ((-1 : k) ^ (j : ℕ) * (-1 : k) ^ (i : ℕ)) •
      single (X.face i b (X.face j b x)) (1 : k)) = 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let T : Fin (n + 1) × Fin (n + 2) → (X.cube n →₀ k) := fun ij =>
    ((-1 : k) ^ (ij.2 : ℕ) * (-1 : k) ^ (ij.1 : ℕ)) • single (X.face ij.1 b (X.face ij.2 b x)) 1
  change ∑ ij, T ij = 0
  let s : Finset (Fin (n + 1) × Fin (n + 2)) :=
    Finset.univ.filter fun ij => (ij.2 : ℕ) ≤ (ij.1 : ℕ)
  rw [← Finset.sum_add_sum_compl s, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij hij => (Fin.castLT ij.2 (lt_of_le_of_lt
    (Finset.mem_filter.mp hij).2 ij.1.2), ij.1.succ)) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castLT, Fin.val_succ, not_le] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLT, Fin.val_succ] at h
    simp only [Prod.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  · rintro ⟨i', j'⟩ hij'
    simp only [s, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    have hj0 : (j' : ℕ) ≠ 0 := by omega
    have hne : j' ≠ 0 := fun h => hj0 (by rw [h]; rfl)
    refine ⟨(j'.pred hne, Fin.castSucc i'), ?_, ?_⟩
    · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · exact Prod.ext (Fin.castLT_castSucc _ _) (Fin.succ_pred j' hne)
  · rintro ⟨i, j⟩ hij
    have hji : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hij).2
    have hlt : (j : ℕ) < n + 1 := lt_of_le_of_lt hji i.2
    have hle : Fin.castLT j hlt ≤ i := by rw [Fin.le_def]; exact hji
    have hface : X.face (Fin.castLT j hlt) b (X.face i.succ b x) = X.face i b (X.face j b x) := by
      rw [X.face_face _ _ b b x hle, Fin.castSucc_castLT]
    simp only [T, hface, Fin.val_castLT, Fin.val_succ, pow_succ, ← neg_smul]
    congr 1
    ring

theorem faceBoundary_comp (n : ℕ) :
    (faceBoundary k X b n).comp (faceBoundary k X b (n + 1)) = 0 := by
  refine Finsupp.lhom_ext fun x c => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← smul_single_one, map_smul, map_smul,
    faceBoundary_single, map_sum]
  have e : ∀ j : Fin (n + 2), faceBoundary k X b n
      (((-1 : k) ^ (j : ℕ)) • single (X.face j b x) (1 : k)) =
      ∑ i : Fin (n + 1), ((-1 : k) ^ (j : ℕ) * (-1 : k) ^ (i : ℕ)) •
        single (X.face i b (X.face j b x)) 1 := by
    intro j
    rw [map_smul, faceBoundary_single, Finset.smul_sum]
    simp only [smul_smul]
  simp only [e, sum_sum_face, smul_zero]

end FaceBoundary

theorem prod_ofFn_eq_mul {M : Type*} [Monoid M] {n : ℕ} (f : Fin (n + 1) → M)
    (hf : ∀ i j, Commute (f i) (f j)) (i : Fin (n + 1)) :
    (List.ofFn f).prod = f i * (List.ofFn fun j => f (i.succAbove j)).prod := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero i, List.ofFn_succ, List.prod_cons]
    simp
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.succAbove_zero]
    | succ i =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun j => f j.succ) (fun a b => hf _ _) i,
        ← mul_assoc, ((hf 0 i.succ).eq), mul_assoc, List.ofFn_succ, List.prod_cons]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

theorem comp_prod_ofFn {k : Type*} [Field k] {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (F : M →ₗ[k] N) {n : ℕ} (g : Fin n → Module.End k M)
    (h : Fin n → Module.End k N) (hgh : ∀ j, F.comp (g j) = (h j).comp F) :
    F.comp (List.ofFn g).prod = ((List.ofFn h).prod).comp F := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hgh 0, LinearMap.comp_assoc,
      ih (fun j => g j.succ) (fun j => h j.succ) (fun j => hgh j.succ), LinearMap.comp_assoc]

variable {P : Type} [PartialOrder P] (Gr : SimpleGraph P)
  (hGr : ∀ a b, Gr.Adj a b ↔ a < b ∨ b < a)

local notation "𝒴" => salvettiComplex Gr hGr

def shiftCube {n : ℕ} (j : Fin n) (x : (𝒴).cube n) : (𝒴).cube n :=
  rightMulCube Gr hGr (PresentedGroup.of (x.1.2 j)) x

theorem shiftCube_comm {n : ℕ} (i j : Fin n) (x : (𝒴).cube n) :
    shiftCube Gr hGr i (shiftCube Gr hGr j x) = shiftCube Gr hGr j (shiftCube Gr hGr i x) :=
  Subtype.ext (Prod.ext (by
    change x.1.1 * PresentedGroup.of (x.1.2 j) * PresentedGroup.of (x.1.2 i) =
      x.1.1 * PresentedGroup.of (x.1.2 i) * PresentedGroup.of (x.1.2 j)
    rw [mul_assoc, mul_assoc, (commute_of_strictAnti Gr hGr x.1.2 x.2 j i).eq]) rfl)

theorem face_false_shiftCube {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (x : (𝒴).cube (n + 1)) :
    (𝒴).face i false (shiftCube Gr hGr (i.succAbove j) x) =
      shiftCube Gr hGr j ((𝒴).face i false x) :=
  Subtype.ext (Prod.ext (by
    change x.1.1 * PresentedGroup.of (x.1.2 (i.succAbove j)) * 1 =
      x.1.1 * 1 * PresentedGroup.of (x.1.2 (i.succAbove j))
    rw [mul_one, mul_one]) rfl)

theorem face_false_shiftCube_self {n : ℕ} (i : Fin (n + 1)) (x : (𝒴).cube (n + 1)) :
    (𝒴).face i false (shiftCube Gr hGr i x) = (𝒴).face i true x :=
  Subtype.ext (Prod.ext (by
    change x.1.1 * PresentedGroup.of (x.1.2 i) * 1 = x.1.1 * PresentedGroup.of (x.1.2 i)
    rw [mul_one]) rfl)

variable (k : Type) [Field k]

def shiftMap {n : ℕ} (j : Fin n) : Module.End k ((𝒴).cube n →₀ k) :=
  lmapDomain k k (shiftCube Gr hGr j)

def faceMap {n : ℕ} (i : Fin (n + 1)) : ((𝒴).cube (n + 1) →₀ k) →ₗ[k] ((𝒴).cube n →₀ k) :=
  lmapDomain k k ((𝒴).face i false)

def twistMap (n : ℕ) : Module.End k ((𝒴).cube n →₀ k) :=
  (List.ofFn fun j : Fin n => shiftMap Gr hGr k j - 1).prod

theorem commute_shiftMap {n : ℕ} (i j : Fin n) :
    Commute (shiftMap Gr hGr k i - 1) (shiftMap Gr hGr k j - 1) := by
  have h : ∀ v, shiftMap Gr hGr k i (shiftMap Gr hGr k j v) =
      shiftMap Gr hGr k j (shiftMap Gr hGr k i v) := fun v => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, shiftMap, shiftMap, ← lmapDomain_comp,
      ← lmapDomain_comp]
    congr 2
    funext x
    exact shiftCube_comm Gr hGr i j x
  change _ * _ = _ * _
  refine LinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub, h]
  abel

theorem faceMap_comp_shiftMap {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (faceMap Gr hGr k i).comp (shiftMap Gr hGr k (i.succAbove j) - 1) =
      (shiftMap Gr hGr k j - 1).comp (faceMap Gr hGr k i) := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id, Module.End.one_eq_id,
    LinearMap.comp_id, LinearMap.id_comp, faceMap, shiftMap, shiftMap, ← lmapDomain_comp,
    ← lmapDomain_comp]
  congr 2
  funext x
  exact face_false_shiftCube Gr hGr i j x

theorem cubicalBoundary_eq_sum (n : ℕ) :
    cubicalBoundary k 𝒴 n =
      ∑ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) •
        (faceMap Gr hGr k i).comp (shiftMap Gr hGr k i - 1) := by
  refine Finsupp.lhom_ext fun x c => ?_
  rw [← smul_single_one, map_smul, map_smul, cubicalBoundary_single_eq, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self,
    map_sub, faceMap, shiftMap, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply,
    mapDomain_single, mapDomain_single, mapDomain_single, face_false_shiftCube_self]

theorem faceBoundary_eq_sum (n : ℕ) :
    faceBoundary k 𝒴 false n = ∑ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) • faceMap Gr hGr k i := by
  refine Finsupp.lhom_ext fun x c => ?_
  rw [← smul_single_one, map_smul, map_smul, faceBoundary_single, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, faceMap, lmapDomain_apply, mapDomain_single]

theorem twistMap_comp_cubicalBoundary (n : ℕ) :
    (twistMap Gr hGr k n).comp (cubicalBoundary k 𝒴 n) =
      (faceBoundary k 𝒴 false n).comp (twistMap Gr hGr k (n + 1)) := by
  have key : ∀ i : Fin (n + 1), (twistMap Gr hGr k n).comp
      ((faceMap Gr hGr k i).comp (shiftMap Gr hGr k i - 1)) =
      (faceMap Gr hGr k i).comp (twistMap Gr hGr k (n + 1)) := fun i => by
    have h1 := comp_prod_ofFn (faceMap Gr hGr k i)
      (fun j => shiftMap Gr hGr k (i.succAbove j) - 1)
      (fun j => shiftMap Gr hGr k j - 1) (fun j => faceMap_comp_shiftMap Gr hGr k i j)
    have h2 := prod_ofFn_eq_mul (fun j => shiftMap Gr hGr k j - 1)
      (fun a b => commute_shiftMap Gr hGr k a b) i
    have hc : Commute (shiftMap Gr hGr k i - 1)
        (List.ofFn fun j => shiftMap Gr hGr k (i.succAbove j) - 1).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
        exact commute_shiftMap Gr hGr k _ _
    rw [twistMap, twistMap, h2, ← LinearMap.comp_assoc, ← h1, LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp, ← hc.eq]
  rw [cubicalBoundary_eq_sum, faceBoundary_eq_sum]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := DFunLike.congr_fun (key i) v
  simp only [LinearMap.comp_apply] at this
  rw [this]

end

end B0096
