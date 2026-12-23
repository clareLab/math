module

public import B0075.Cube.Degree
public import B0075.Rank.Difference

@[expose] public section

namespace B0075

open Finset

variable {Z Z' A A' : Type*} [AddCommGroup Z] [AddCommGroup Z'] [AddCommGroup A]
  [AddCommGroup A']

theorem sum_powerset_eq_add_sum_singleton {ι : Type*} [DecidableEq ι] (a : Finset ι → A)
    (ha : ∀ S : Finset ι, 1 < S.card → a S = 0) (T : Finset ι) :
    ∑ S ∈ T.powerset, a S = a ∅ + ∑ i ∈ T, a {i} := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have h : ∑ S ∈ T.powerset, a (insert j S) = a {j} := by
      rw [sum_eq_single ∅]
      · simp
      · intro S hS hne
        apply ha
        rw [card_insert_of_notMem (fun h => hj (mem_powerset.1 hS h))]
        have := card_pos.2 (nonempty_iff_ne_empty.2 hne)
        omega
      · intro h
        exact absurd (empty_mem_powerset T) h
    rw [sum_powerset_insert hj, ih, sum_insert hj, h]
    abel

theorem exists_eq_add_sum_of_mem_degree_one {n : ℕ} {c : (Fin n → Fin 2) → Z}
    (hc : c ∈ (CubeStructure.degree 1 Z).cube n) :
    ∃ (x : Z) (h : Fin n → Z), ∀ v, c v = x + ∑ i ∈ support v, h i := by
  obtain ⟨a, ha, hc⟩ := mem_degree_iff.1 hc
  refine ⟨a ∅, fun i => a {i}, fun v => ?_⟩
  rw [hc v, monomialSum_eq_sum_powerset,
    sum_powerset_eq_add_sum_singleton a fun S hS => ha S (by omega)]

theorem parallelepiped_mem (x : Z) {n : ℕ} (h : Fin n → Z) :
    (fun v => x + ∑ i ∈ support v, h i) ∈ (CubeStructure.degree 1 Z).cube n := by
  let a : Finset (Fin n) → Z := fun S =>
    (if S = ∅ then x else 0) + ∑ i, if S = {i} then h i else 0
  have ha : ∀ S : Finset (Fin n), 1 < S.card → a S = 0 := by
    intro S hS
    have h1 : S ≠ ∅ := by
      rintro rfl
      simp at hS
    have h2 : ∀ i, S ≠ {i} := by
      rintro i rfl
      simp at hS
    simp [a, h1, h2]
  refine mem_degree_iff.2 ⟨a, fun S hS => ha S (by omega), fun v => ?_⟩
  rw [monomialSum_eq_sum_powerset, sum_powerset_eq_add_sum_singleton a ha]
  simp [a]

theorem isMorphism_degree_of_isNonclassicalPoly {D : ℕ} {g : Z → A}
    (hg : IsNonclassicalPoly D g) :
    (CubeStructure.degree 1 Z).IsMorphism (CubeStructure.degree D A) g := by
  intro n c hc
  obtain ⟨x, h, hxh⟩ := exists_eq_add_sum_of_mem_degree_one hc
  refine mem_degree_iff.2 ⟨fun S => mixedDiff g h S x,
    fun S hS => hg.mixedDiff_eq_zero (by omega) h x, fun v => ?_⟩
  rw [monomialSum_eq_sum_powerset, Function.comp_apply, hxh v, add_sum_eq_sum_mixedDiff g]

theorem isNonclassicalPoly_const (D : ℕ) (c : A) : IsNonclassicalPoly D (fun _ : Z => c) :=
  fun h x => by
  rw [cubeDiff_eq_mixedDiff]
  exact mixedDiff_const c h univ_nonempty x

theorem IsNonclassicalPoly.comp_addMonoidHom {D : ℕ} {f : Z → A} (hf : IsNonclassicalPoly D f)
    (L : Z' →+ Z) (c : Z) : IsNonclassicalPoly D (fun y => f (L y + c)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_add, ← cubeDiff_eq_mixedDiff]
  exact hf _ _

theorem IsNonclassicalPoly.addMonoidHom_comp {D : ℕ} {f : Z → A} (hf : IsNonclassicalPoly D f)
    (χ : A →+ A') : IsNonclassicalPoly D (fun x => χ (f x)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_hom, ← cubeDiff_eq_mixedDiff, hf h x, map_zero]

theorem IsNonclassicalPoly.pi {D : ℕ} {ι : Type*} {B : ι → Type*} [∀ i, AddCommGroup (B i)]
    {f : Z → (i : ι) → B i} (hf : ∀ i, IsNonclassicalPoly D (fun x => f x i)) :
    IsNonclassicalPoly D f := fun h x => by
  funext i
  have := hf i h x
  simpa [cubeDiff_eq_sum, Finset.sum_apply] using this

theorem IsNonclassicalPoly.prodMk {D : ℕ} {f : Z → A} {g : Z → A'} (hf : IsNonclassicalPoly D f)
    (hg : IsNonclassicalPoly D g) : IsNonclassicalPoly D (fun x => (f x, g x)) := fun h x => by
  refine Prod.ext ?_ ?_
  · have := hf h x
    simpa [cubeDiff_eq_sum, Prod.fst_sum] using this
  · have := hg h x
    simpa [cubeDiff_eq_sum, Prod.snd_sum] using this

theorem IsNonclassicalPoly.of_cubeDiff {D t : ℕ} {f : Z → A}
    (hf : ∀ h : Fin t → Z, IsNonclassicalPoly D (cubeDiff f h)) :
    IsNonclassicalPoly (D + t) f := fun h x => by
  let e : Fin ((D + 1) + t) ≃ Fin (D + t + 1) := finCongr (by omega)
  rw [← cubeDiff_comp_equiv f h e]
  have he : h ∘ e = Fin.append (fun i => h (e (Fin.castAdd t i)))
      (fun j => h (e (Fin.natAdd (D + 1) j))) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  rw [he, cubeDiff_append]
  exact hf _ _ _

theorem mobius_add {n : ℕ} (f g : (Fin n → Fin 2) → A) (S : Finset (Fin n)) :
    mobius (fun v => f v + g v) S = mobius f S + mobius g S := by
  simp only [mobius, smul_add, sum_add_distrib]

theorem mobius_parallelepiped (f : Z → A) (x : Z) {n : ℕ} (h : Fin n → Z) :
    mobius (fun v => f (x + ∑ i ∈ support v, h i)) univ = cubeDiff f h x := by
  simp only [mobius, cubeDiff_eq_sum, powerset_univ, support_indicatorVertex, card_univ,
    Fintype.card_fin]

end B0075
