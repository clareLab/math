module

public import B0058.Nilspace.Criterion
public import B0058.Cube.Degree
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace B0058

open Finset Function

def parallelepiped {ι : Type*} [Fintype ι] {G : Type*} [AddCommGroup G] (x : G) (h : ι → G)
    (v : ι → Fin 2) : G :=
  x + ∑ i, ((v i : ℕ) : ℤ) • h i

theorem parallelepiped_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {G : Type*}
    [AddCommGroup G] (e : ι ≃ κ) (x : G) (h : κ → G) (v : ι → Fin 2) :
    parallelepiped x h (v ∘ e.symm) = parallelepiped x (h ∘ e) v := by
  unfold parallelepiped
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm

theorem parallelepiped_faceMap {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*}
    [AddCommGroup G] (x : G) (h : ι → G) (T : Finset ι) (b : ι → Fin 2) (w : T → Fin 2) :
    parallelepiped x h (faceMap T b w) =
      parallelepiped (x + ∑ i ∈ Tᶜ, ((b i : ℕ) : ℤ) • h i) (fun t : T => h t) w := by
  unfold parallelepiped
  rw [← Finset.sum_add_sum_compl T]
  have h1 : ∑ i ∈ T, ((faceMap T b w i : ℕ) : ℤ) • h i = ∑ t : T, ((w t : ℕ) : ℤ) • h t := by
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [faceMap_apply_val]
  have h2 : ∑ i ∈ Tᶜ, ((faceMap T b w i : ℕ) : ℤ) • h i = ∑ i ∈ Tᶜ, ((b i : ℕ) : ℤ) • h i :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_compl] at hi
      simp [faceMap, hi]
  rw [h1, h2]
  abel

theorem isDegreeLT_two_parallelepiped {ι : Type*} [Fintype ι] {G : Type*} [AddCommGroup G]
    (x : G) (h : ι → G) : IsDegreeLT ι 2 (parallelepiped x h) := by
  classical
  exact ((IsDegreeLT.const x).mono (by omega)).add
    (IsDegreeLT.sum _ fun i _ => by
      simpa using (IsDegreeLT.coord i).smul (IsDegreeLT.const (ι := ι) (h i)))

theorem isDegreeLT_two_parallelepiped_apply {ι : Type*} [Fintype ι] {n : ℕ} (x : Fin n → ℤ)
    (h : ι → Fin n → ℤ) (i : Fin n) :
    IsDegreeLT ι 2 (fun v => parallelepiped x h v i) := by
  convert isDegreeLT_two_parallelepiped (x i) (fun j => h j i) using 1
  funext v
  simp [parallelepiped, Finset.sum_apply]

theorem parallelepiped_map {ι : Type*} [Fintype ι] {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (x : G) (h : ι → G) (v : ι → Fin 2) :
    A (parallelepiped x h v) = parallelepiped (A x) (fun i => A (h i)) v := by
  simp [parallelepiped, map_sum]

theorem mem_degree_one_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {c : (Fin m → Fin 2) → G} :
    c ∈ (CubeStructure.degree 1 G).cube m ↔ ∃ x h, c = parallelepiped x h := by
  rw [mem_degree_iff]
  constructor
  · rintro ⟨a, ha, hc⟩
    refine ⟨a ∅, fun i => a {i}, funext fun v => ?_⟩
    have hp := isDegreeLT_two_parallelepiped (a ∅) (fun i => a {i})
    rw [← sum_mobius c v, ← sum_mobius (parallelepiped (a ∅) (fun i => a {i})) v]
    congr 1
    funext S
    rw [mobius_eq_of_sum hc S]
    by_cases hS : 2 ≤ S.card
    · rw [ha S hS, isDegreeLT_iff.1 hp S hS]
    · rcases (by omega : S.card = 0 ∨ S.card = 1) with h0 | h1
      · rw [Finset.card_eq_zero.1 h0]
        simp [mobius, parallelepiped, indicatorVertex]
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        rw [← Finset.insert_empty, mobius, Finset.sum_powerset_insert (Finset.notMem_empty i)]
        simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.insert_empty]
        have h0 : ∑ j, ((indicatorVertex (∅ : Finset (Fin m)) j : ℕ) : ℤ) • a {j} = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [indicatorVertex]
        have h1' : ∑ j, ((indicatorVertex {i} j : ℕ) : ℤ) • a {j} = a {i} := by
          rw [Finset.sum_eq_single i]
          · simp [indicatorVertex]
          · intro j _ hj
            simp [indicatorVertex, hj]
          · simp
        rw [parallelepiped, parallelepiped, h0, h1']
        simp
  · rintro ⟨x, h, rfl⟩
    exact isDegreeLT_two_parallelepiped x h

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {G : Type*} [AddCommGroup G]

variable (N) in
def IsPolynomialMap (g : G → X) : Prop :=
  ∀ (m : ℕ) (x : G) (h : Fin m → G), (fun v => g (parallelepiped x h v)) ∈ N.cube m

theorem isMorphism_degree_one_iff {g : G → X} :
    (CubeStructure.degree 1 G).IsMorphism N.toCubeStructure g ↔ N.IsPolynomialMap g := by
  constructor
  · intro hg m x h
    exact hg m _ (mem_degree_one_iff.2 ⟨x, h, rfl⟩)
  · intro hg m c hc
    obtain ⟨x, h, rfl⟩ := mem_degree_one_iff.1 hc
    exact hg m x h

theorem mem_cubeOn_parallelepiped {g : G → X} {ι : Type*} [Fintype ι]
    (hg : ∀ (x : G) (h : Fin (Fintype.card ι) → G),
      (fun v => g (parallelepiped x h v)) ∈ N.cube (Fintype.card ι)) (x : G) (h : ι → G) :
    (fun v => g (parallelepiped x h v)) ∈ N.cubeOn ι := by
  have h1 : (fun v : Fin (Fintype.card ι) → Fin 2 =>
      g (parallelepiped x h (v ∘ Fintype.equivFin ι))) ∈ N.cubeOn (Fin (Fintype.card ι)) := by
    have := mem_cubeOn_fin.2 (hg x (h ∘ (Fintype.equivFin ι).symm))
    convert this using 1
    funext v
    rw [← parallelepiped_comp_equiv, Equiv.symm_symm]
  exact (mem_cubeOn_equiv (Fintype.equivFin ι).symm).1 h1

theorem IsPolynomialMap.mem_cubeOn {g : G → X} (hg : N.IsPolynomialMap g) {ι : Type*}
    [Fintype ι] (x : G) (h : ι → G) : (fun v => g (parallelepiped x h v)) ∈ N.cubeOn ι :=
  mem_cubeOn_parallelepiped (fun x h => hg _ x h) x h

theorem isPolynomialMap_of_le {k : ℕ} (hk : N.IsStep k) {g : G → X}
    (hg : ∀ m ≤ k + 1, ∀ (x : G) (h : Fin m → G),
      (fun v => g (parallelepiped x h v)) ∈ N.cube m) : N.IsPolynomialMap g := by
  classical
  intro m x h
  rw [← mem_cubeOn_fin]
  refine mem_cubeOn_of_faces hk (fun T hT b => ?_)
  have hT' := mem_cubeOn_parallelepiped (ι := T) (g := g)
    (fun x' h' => hg _ (by simpa using hT) x' h')
    (x + ∑ i ∈ Tᶜ, ((b i : ℕ) : ℤ) • h i) (fun t => h t)
  convert hT' using 1
  funext w
  rw [parallelepiped_faceMap]

theorem reduction_parallelepiped {p n : ℕ} {ι : Type*} [Fintype ι] (x : Fin n → ℤ)
    (h : ι → Fin n → ℤ) (v : ι → Fin 2) :
    (fun i => ((parallelepiped x h v i : ℤ) : ZMod p)) =
      parallelepiped (fun i => (x i : ZMod p)) (fun j i => (h j i : ZMod p)) v := by
  funext i
  simp [parallelepiped, Finset.sum_apply]

theorem isPolynomialMap_zmod_iff {p n : ℕ} [NeZero p] {F : (Fin n → ZMod p) → X} :
    N.IsPolynomialMap F ↔ N.IsPolynomialMap (fun x : Fin n → ℤ => F (fun i => (x i : ZMod p))) := by
  constructor
  · intro hF m x h
    have := hF m (fun i => (x i : ZMod p)) (fun j i => (h j i : ZMod p))
    convert this using 1
    funext v
    exact congrArg F (reduction_parallelepiped x h v)
  · intro hF m x h
    have := hF m (fun i => ((x i).val : ℤ)) (fun j i => ((h j i).val : ℤ))
    convert this using 1
    funext v
    refine congrArg F ?_
    rw [reduction_parallelepiped]
    simp

theorem isHomogeneous_iff {p : ℕ} [NeZero p] : N.IsHomogeneous p ↔
    ∀ (n : ℕ) (f : (Fin n → ℤ) → X), N.IsPolynomialMap f →
      N.IsPolynomialMap (fun x : Fin n → ℤ => f (fun i => (((x i : ℤ) : ZMod p).val : ℤ))) := by
  unfold IsHomogeneous
  simp only [isMorphism_degree_one_iff, isPolynomialMap_zmod_iff]

end Nilspace

end B0058
