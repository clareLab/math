module

public import B0055.Difference
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0066

open Finset Function B0055 B0055.Statements

section

variable {V V' G : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup G]

theorem cubeDiff_comp_hom {k : ℕ} (L : V →+ V') (f : V' → G) (h : Fin k → V) (x : V) :
    cubeDiff (fun y => f (L y)) h x = cubeDiff f (fun i => L (h i)) (L x) := by
  simpa only [add_zero, cubeDiff_eq_mixedDiff] using mixedDiff_comp_add L 0 f h univ x

theorem isNonclassicalPoly_comp_add {D : ℕ} {f : V' → G} (hf : IsNonclassicalPoly D f)
    (L : V →+ V') (c : V') : IsNonclassicalPoly D (fun y => f (L y + c)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_add, ← cubeDiff_eq_mixedDiff]
  exact hf _ _

theorem isNonclassicalPoly_comp_hom {D : ℕ} {f : V' → G} (hf : IsNonclassicalPoly D f)
    (L : V →+ V') : IsNonclassicalPoly D (fun y => f (L y)) := by
  simpa only [add_zero] using isNonclassicalPoly_comp_add hf L 0

theorem cubeDiff_comp_addMonoidHom {k : ℕ} {G' : Type*} [AddCommGroup G'] (φ : G →+ G')
    (f : V → G) (h : Fin k → V) (x : V) :
    cubeDiff (fun y => φ (f y)) h x = φ (cubeDiff f h x) := by
  simp only [cubeDiff_eq_mixedDiff]
  exact mixedDiff_comp_hom φ f h univ x

theorem cubeDiff_mul_left {R : Type*} [CommRing R] {k : ℕ} (r : R) (f : V → R) (h : Fin k → V)
    (x : V) : cubeDiff (fun y => r * f y) h x = r * cubeDiff f h x :=
  cubeDiff_comp_addMonoidHom (AddMonoidHom.mulLeft r) f h x

theorem cubeDiff_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → V → G) (h : Fin k → V)
    (x : V) : cubeDiff (fun y => ∑ a ∈ s, f a y) h x = ∑ a ∈ s, cubeDiff (f a) h x := by
  simp only [cubeDiff_eq_mixedDiff]
  exact mixedDiff_sum s f h univ x

theorem cubeDiff_sub {k : ℕ} (f g : V → G) (h : Fin k → V) (x : V) :
    cubeDiff (fun y => f y - g y) h x = cubeDiff f h x - cubeDiff g h x := by
  simp only [cubeDiff_eq_mixedDiff]
  exact mixedDiff_sub f g h univ x

end

theorem sum_neg_one_pow_superset {D : ℕ} (U : Finset (Fin D)) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin D) => U ⊆ S), ((-1 : ℤ) ^ (D - S.card)) =
      if U = univ then 1 else 0 := by
  have hbij : ∑ S ∈ univ.filter (fun S : Finset (Fin D) => U ⊆ S), ((-1 : ℤ) ^ (D - S.card)) =
      ∑ T ∈ Uᶜ.powerset, ((-1 : ℤ) ^ (Uᶜ.card - T.card)) := by
    refine sum_nbij' (fun S => S \ U) (fun T => U ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S _
      rw [mem_powerset]
      intro j hj
      exact mem_compl.2 (mem_sdiff.1 hj).2
    · intro T _
      exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
    · intro S hS
      exact union_sdiff_of_subset (mem_filter.1 hS).2
    · intro T hT
      have hdisj : Disjoint U T := by
        rw [disjoint_right]
        intro j hj
        exact mem_compl.1 (mem_powerset.1 hT hj)
      exact union_sdiff_cancel_left hdisj
    · intro S hS
      have hUS := (mem_filter.1 hS).2
      have h1 := card_sdiff_add_card_eq_card hUS
      have h2 := card_compl U
      have h3 := card_le_univ S
      simp only [Fintype.card_fin] at h2 h3
      congr 1
      omega
  rw [hbij]
  by_cases hU : U = univ
  · simp [hU]
  · have hW : Uᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
      exact hU
    have := mixedDiff_const (V := ℤ) (1 : ℤ) (fun _ : Fin D => (0 : ℤ)) hW 0
    simp only [mixedDiff, smul_eq_mul, mul_one] at this
    rw [this]
    simp [hU]

theorem exists_injective_of_forall_exists_some {ι : Type*} {j : ℕ} {r : ι → Option (Fin j)}
    (hr : ∀ i, ∃ s, r s = some i) : ∃ f : Fin j → ι, Injective f ∧ ∀ i, r (f i) = some i := by
  choose f hf using hr
  exact ⟨f, fun a b hab => Option.some_injective _ (by rw [← hf a, ← hf b, hab]), hf⟩

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem cubeDiff_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → V) →ₘₗ[R] R) {j : ℕ} (h : Fin j → V) (x : V) :
    cubeDiff (fun y => M fun _ => y) h x =
      ∑ r ∈ univ.filter (fun r : ι → Option (Fin j) => ∀ i, ∃ s, r s = some i),
        M fun s => Option.elim (r s) x h := by
  classical
  let U : (ι → Option (Fin j)) → Finset (Fin j) := fun r =>
    univ.filter fun i => ∃ s, r s = some i
  have hS : ∀ S : Finset (Fin j), M (fun _ => x + ∑ i ∈ S, h i) =
      ∑ r ∈ Fintype.piFinset (fun _ : ι => insertNone S),
        M fun s => Option.elim (r s) x h := by
    intro S
    have e : x + ∑ i ∈ S, h i = ∑ o ∈ insertNone S, Option.elim o x h := by
      rw [sum_insertNone]
      rfl
    rw [e]
    exact MultilinearMap.map_sum_finset M (fun _ o => Option.elim o x h) (fun _ => insertNone S)
  have hpi : ∀ S : Finset (Fin j), Fintype.piFinset (fun _ : ι => insertNone S) =
      univ.filter fun r => U r ⊆ S := by
    intro S
    ext r
    simp only [Fintype.mem_piFinset, mem_insertNone, mem_filter, mem_univ, true_and, U,
      subset_iff]
    constructor
    · rintro hr i ⟨s, hs⟩
      exact hr s i hs
    · intro hr s a ha
      exact hr ⟨s, ha⟩
  calc cubeDiff (fun y => M fun _ => y) h x
      = ∑ S : Finset (Fin j), ∑ r : ι → Option (Fin j), if U r ⊆ S then
          ((-1 : ℤ) ^ (j - S.card)) • M (fun s => Option.elim (r s) x h) else 0 := by
        simp only [cubeDiff]
        refine sum_congr rfl fun S _ => ?_
        rw [hS, hpi, sum_filter, smul_sum]
        refine sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
    _ = ∑ r : ι → Option (Fin j), (∑ S ∈ univ.filter (fun S => U r ⊆ S),
          ((-1 : ℤ) ^ (j - S.card))) • M (fun s => Option.elim (r s) x h) := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_smul, sum_filter]
    _ = ∑ r : ι → Option (Fin j), if U r = univ then M (fun s => Option.elim (r s) x h)
          else 0 := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_neg_one_pow_superset]
        split_ifs <;> simp
    _ = _ := by
        rw [← sum_filter]
        refine sum_congr ?_ fun r _ => rfl
        ext r
        simp only [mem_filter, mem_univ, true_and, U, eq_univ_iff_forall]

theorem isNonclassicalPoly_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → V) →ₘₗ[R] R) {G : Type*} [AddCommGroup G] (φ : R →+ G) :
    IsNonclassicalPoly (Fintype.card ι) fun y => φ (M fun _ => y) := by
  intro h x
  rw [cubeDiff_comp_addMonoidHom φ (fun y => M fun _ => y), cubeDiff_diagonal]
  refine (congrArg φ (sum_eq_zero fun r hr => ?_)).trans (map_zero φ)
  obtain ⟨f, hf, -⟩ := exists_injective_of_forall_exists_some (mem_filter.1 hr).2
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at this
  exact absurd this (by omega)

theorem cubeDiff_diagonal_eq_sum_perm {k : ℕ} (M : (Fin k → V) →ₘₗ[R] R)
    (h : Fin k → V) (x : V) :
    cubeDiff (fun y => M fun _ => y) h x = ∑ π : Equiv.Perm (Fin k), M (h ∘ π) := by
  rw [cubeDiff_diagonal]
  symm
  refine sum_bij (fun π _ => fun s => some (π s)) ?_ ?_ ?_ ?_
  · intro π _
    simp only [mem_filter, mem_univ, true_and]
    intro i
    exact ⟨π.symm i, by simp⟩
  · intro π _ π' _ hππ'
    ext s
    have := congrFun hππ' s
    simp only [Option.some.injEq] at this
    rw [this]
  · intro r hr
    obtain ⟨f, hfi, hf⟩ := exists_injective_of_forall_exists_some (r := r) (by simpa using hr)
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
    refine ⟨e.symm, mem_univ _, ?_⟩
    funext s
    have hs : f (e.symm s) = s := e.apply_symm_apply s
    rw [← hf (e.symm s), hs]
  · intro π _
    rfl

theorem cubeDiff_diagonal_symm (M : (Fin 4 → V) →ₘₗ[R] R)
    (hM : ∀ (σ : Equiv.Perm (Fin 4)) (h : Fin 4 → V), M (h ∘ σ) = M h) (h : Fin 4 → V) (x : V) :
    cubeDiff (fun y => M fun _ => y) h x = 24 * M h := by
  rw [cubeDiff_diagonal_eq_sum_perm, sum_congr rfl fun σ _ => hM σ h, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

def bilinFormMultilinear (B : LinearMap.BilinForm R V) :
    (Fin 2 → V) →ₘₗ[R] R where
  toFun y := B (y 0) (y 1)
  map_update_add' y i a b := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_update_smul' y i c a := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp

def tensorBilinForm (B B' : LinearMap.BilinForm R V) :
    (Fin 4 → V) →ₘₗ[R] R where
  toFun y := B (y 0) (y 1) * B' (y 2) (y 3)
  map_update_add' y i a b := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp <;> ring
  map_update_smul' y i c a := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    fin_cases i <;> simp <;> ring

theorem isNonclassicalPoly_bilinForm (B : LinearMap.BilinForm R V) {G : Type*} [AddCommGroup G]
    (φ : R →+ G) : IsNonclassicalPoly 2 fun y => φ (B y y) := by
  have := isNonclassicalPoly_diagonal (bilinFormMultilinear B) φ
  rwa [Fintype.card_fin] at this

theorem sum_fun_four {M : Type*} [AddCommMonoid M] (g : (Fin 4 → Fin 4) → M) :
    ∑ v, g v = ∑ a, ∑ b, ∑ c, ∑ d, g ![a, b, c, d] := by
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun v => (v 0, v 1, v 2, v 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_perm_four {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Fin 4) → M) :
    ∑ π : Equiv.Perm (Fin 4), f ⇑π = ∑ v : Fin 4 → Fin 4, if Injective v then f v else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun π => ⇑π)
    (fun v => if hv : Injective v then Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
      else 1) ?_ ?_ ?_ ?_ ?_
  · intro π _
    simp [π.injective]
  · intro v _
    simp
  · intro π _
    ext i
    simp [π.injective]
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp [hv]
  · intro π _
    rfl

theorem cubeDiff_bilinForm_mul (B B' : LinearMap.BilinForm R V) (hB : ∀ x y, B x y = B y x)
    (hB' : ∀ x y, B' x y = B' y x) (h : Fin 4 → V) (x : V) :
    cubeDiff (fun y => B y y * B' y y) h x =
      4 * (B (h 0) (h 1) * B' (h 2) (h 3) + B (h 2) (h 3) * B' (h 0) (h 1) +
        B (h 0) (h 2) * B' (h 1) (h 3) + B (h 1) (h 3) * B' (h 0) (h 2) +
        B (h 0) (h 3) * B' (h 1) (h 2) + B (h 1) (h 2) * B' (h 0) (h 3)) := by
  refine (cubeDiff_diagonal_eq_sum_perm (tensorBilinForm B B') h x).trans ?_
  show ∑ π : Equiv.Perm (Fin 4), B (h (π 0)) (h (π 1)) * B' (h (π 2)) (h (π 3)) = _
  rw [sum_perm_four (fun v => B (h (v 0)) (h (v 1)) * B' (h (v 2)) (h (v 3))), sum_fun_four]
  simp (config := { decide := true }) only [Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false, add_zero, zero_add]
  simp only [hB, hB']
  ring

end B0066
