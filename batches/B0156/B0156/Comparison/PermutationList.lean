module

public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0156

open Matrix
open scoped ComplexOrder

section Lists

variable {W : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsUnitaryRepresentation (ρ : Equiv.Perm W →* Matrix ι ι ℂ) : Prop :=
  ∀ g, (ρ g)ᴴ = ρ g⁻¹

noncomputable def representationSum (ρ : Equiv.Perm W →* Matrix ι ι ℂ)
    (L : List (ℤ × Equiv.Perm W)) : Matrix ι ι ℂ :=
  (L.map fun p => (p.1 : ℂ) • ρ p.2).sum

def listProduct (L K : List (ℤ × Equiv.Perm W)) : List (ℤ × Equiv.Perm W) :=
  L.flatMap fun p => K.map fun q => (p.1 * q.1, p.2 * q.2)

def listScale (k : ℤ) (L : List (ℤ × Equiv.Perm W)) : List (ℤ × Equiv.Perm W) :=
  L.map fun p => (k * p.1, p.2)

def listInverse (L : List (ℤ × Equiv.Perm W)) : List (ℤ × Equiv.Perm W) :=
  L.map fun p => (p.1, p.2⁻¹)

variable (ρ : Equiv.Perm W →* Matrix ι ι ℂ)

@[simp] lemma representationSum_nil : representationSum ρ [] = 0 := by
  simp [representationSum]

@[simp] lemma representationSum_cons (p : ℤ × Equiv.Perm W) (L : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (p :: L) = (p.1 : ℂ) • ρ p.2 + representationSum ρ L := by
  simp [representationSum]

@[simp] lemma representationSum_append (L K : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (L ++ K) = representationSum ρ L + representationSum ρ K := by
  simp [representationSum]

lemma representationSum_map_mul (p : ℤ × Equiv.Perm W) (K : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (K.map fun q => (p.1 * q.1, p.2 * q.2)) =
      ((p.1 : ℂ) • ρ p.2) * representationSum ρ K := by
  induction K with
  | nil => simp
  | cons q K ih =>
    rw [List.map_cons, representationSum_cons, ih, representationSum_cons, mul_add, map_mul,
      Int.cast_mul, smul_mul_smul_comm]

lemma representationSum_listProduct (L K : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (listProduct L K) = representationSum ρ L * representationSum ρ K := by
  induction L with
  | nil => simp [listProduct]
  | cons p L ih =>
    simp only [listProduct, List.flatMap_cons, representationSum_append] at ih ⊢
    rw [ih, representationSum_map_mul, representationSum_cons, add_mul]

lemma representationSum_listScale (k : ℤ) (L : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (listScale k L) = (k : ℂ) • representationSum ρ L := by
  induction L with
  | nil => simp [listScale]
  | cons p L ih =>
    simp only [listScale, List.map_cons] at ih ⊢
    rw [representationSum_cons, ih, representationSum_cons, smul_add, Int.cast_mul, mul_smul]

lemma representationSum_listInverse (hρ : IsUnitaryRepresentation ρ)
    (L : List (ℤ × Equiv.Perm W)) :
    representationSum ρ (listInverse L) = (representationSum ρ L)ᴴ := by
  induction L with
  | nil => simp [listInverse]
  | cons p L ih =>
    simp only [listInverse, List.map_cons] at ih ⊢
    rw [representationSum_cons, ih, representationSum_cons, conjTranspose_add,
      conjTranspose_smul, hρ, star_intCast]

omit [DecidableEq ι] in
lemma posSemidef_of_mul_self_eq_smul {X : Matrix ι ι ℂ} (hH : Xᴴ = X) {k : ℕ} (hk : 0 < k)
    (hsq : X * X = (k : ℂ) • X) : X.PosSemidef := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have e : X = (((k : ℝ)⁻¹ : ℝ) : ℂ) • (Xᴴ * X) := by
    rw [hH, hsq, smul_smul]
    have : (((k : ℝ)⁻¹ : ℝ) : ℂ) * (k : ℂ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ hk'
    rw [this, one_smul]
  rw [e]
  exact (posSemidef_conjTranspose_mul_self X).smul (Complex.zero_le_real.mpr (by positivity))

end Lists

section Coefficients

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def permCode (σ : Equiv.Perm (Fin m)) : List ℕ :=
  List.ofFn fun i => (σ i : ℕ)

lemma permCode_injective : Function.Injective (permCode (m := m)) := by
  intro σ τ h
  have h' := congrFun (List.ofFn_injective h)
  ext i
  exact h' i

def codeList (L : List (ℤ × Equiv.Perm (Fin m))) : List (ℤ × List ℕ) :=
  L.map fun p => (p.1, permCode p.2)

def listCoefficient (L : List (ℤ × List ℕ)) (k : List ℕ) : ℤ :=
  ((L.filter fun p => p.2 = k).map Prod.fst).sum

def SameCoefficients (L K : List (ℤ × List ℕ)) : Bool :=
  (L ++ K).all fun p => listCoefficient L p.2 = listCoefficient K p.2

lemma listCoefficient_cons (z : ℤ) (k' : List ℕ) (L : List (ℤ × List ℕ)) (k : List ℕ) :
    listCoefficient ((z, k') :: L) k = (if k' = k then z else 0) + listCoefficient L k := by
  unfold listCoefficient
  by_cases h : k' = k <;> simp [h]

lemma representationSum_eq_sum (ρ : Equiv.Perm (Fin m) →* Matrix ι ι ℂ)
    (L : List (ℤ × Equiv.Perm (Fin m))) :
    representationSum ρ L =
      ∑ σ : Equiv.Perm (Fin m), (listCoefficient (codeList L) (permCode σ) : ℂ) • ρ σ := by
  induction L with
  | nil => simp [codeList, listCoefficient]
  | cons p L ih =>
    rw [representationSum_cons, ih]
    simp only [codeList, List.map_cons, listCoefficient_cons, Int.cast_add, add_smul,
      Finset.sum_add_distrib, permCode_injective.eq_iff]
    congr 1
    simp

lemma listCoefficient_eq_zero {L : List (ℤ × List ℕ)} {k : List ℕ} (h : ∀ p ∈ L, p.2 ≠ k) :
    listCoefficient L k = 0 := by
  unfold listCoefficient
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  simp

lemma representationSum_eq_of_sameCoefficients (ρ : Equiv.Perm (Fin m) →* Matrix ι ι ℂ)
    {L K : List (ℤ × Equiv.Perm (Fin m))}
    (h : SameCoefficients (codeList L) (codeList K) = true) :
    representationSum ρ L = representationSum ρ K := by
  rw [representationSum_eq_sum, representationSum_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  by_cases hσ : ∃ p ∈ codeList L ++ codeList K, p.2 = permCode σ
  · obtain ⟨p, hp, hpσ⟩ := hσ
    have := List.all_eq_true.mp h p hp
    simpa [hpσ] using this
  · push Not at hσ
    rw [listCoefficient_eq_zero fun p hp => hσ p (List.mem_append_left _ hp),
      listCoefficient_eq_zero fun p hp => hσ p (List.mem_append_right _ hp)]

end Coefficients

section Embedding

variable {V : Type*} [DecidableEq V] {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def embeddingHom (f : Fin m ↪ V) : Equiv.Perm (Fin m) →* Equiv.Perm V :=
  Equiv.Perm.extendDomainHom f.toEquivRange

lemma embeddingHom_swap (f : Fin m ↪ V) (a b : Fin m) :
    embeddingHom f (Equiv.swap a b) = Equiv.swap (f a) (f b) := by
  ext y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨z, rfl⟩ := hy
    have h1 : embeddingHom f (Equiv.swap a b) (f z) = f (Equiv.swap a b z) := by
      simpa [embeddingHom] using
        Equiv.Perm.extendDomain_apply_image (Equiv.swap a b) f.toEquivRange z
    rw [h1, Function.Injective.swap_apply f.injective]
  · have h1 : embeddingHom f (Equiv.swap a b) y = y :=
      Equiv.Perm.extendDomain_apply_not_subtype _ _ hy
    rw [h1, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl
      exact hy ⟨a, rfl⟩
    · rintro rfl
      exact hy ⟨b, rfl⟩

lemma IsUnitaryRepresentation.comp {ρ : Equiv.Perm V →* Matrix ι ι ℂ}
    (hρ : IsUnitaryRepresentation ρ) (f : Fin m ↪ V) :
    IsUnitaryRepresentation (ρ.comp (embeddingHom f)) := fun g => by
  simp [hρ (embeddingHom f g)]

lemma representationSum_map_embeddingHom (ρ : Equiv.Perm V →* Matrix ι ι ℂ) (f : Fin m ↪ V)
    (L : List (ℤ × Equiv.Perm (Fin m))) :
    representationSum ρ (L.map fun p => (p.1, embeddingHom f p.2)) =
      representationSum (ρ.comp (embeddingHom f)) L := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

end Embedding

end B0156
