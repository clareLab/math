module

public import B0063.Filtered.Basic
public import B0058.Lattice.Polynomial
public import B0057.Difference

@[expose] public section

namespace B0063

open Finset Function B0058 B0057 B0057.Statements

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]

theorem parallelepiped_indicatorVertex {ι : Type*} [Fintype ι] [DecidableEq ι] (x : V)
    (h : ι → V) (T : Finset ι) : parallelepiped x h (indicatorVertex T) = x + ∑ i ∈ T, h i := by
  unfold parallelepiped indicatorVertex
  congr 1
  have e : ∀ i, (((if i ∈ T then 1 else 0 : Fin 2) : ℕ) : ℤ) • h i =
      if i ∈ T then h i else 0 := by
    intro i
    by_cases hi : i ∈ T <;> simp [hi]
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter]

theorem mobius_univ_parallelepiped {m : ℕ} (f : V → A) (x : V) (h : Fin m → V) :
    mobius (fun v => f (parallelepiped x h v)) univ = cubeDiff f h x := by
  unfold mobius cubeDiff
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only
  rw [parallelepiped_indicatorVertex, Finset.card_univ, Fintype.card_fin]

theorem mobius_parallelepiped_eq_cubeDiff {ι : Type*} [Fintype ι] [DecidableEq ι] (f : V → A)
    (x : V) (h : ι → V) (S : Finset ι) :
    mobius (fun v => f (parallelepiped x h v)) S =
      cubeDiff f (fun j => h (S.equivFin.symm j)) x := by
  rw [mobius_eq_mobius_univ_faceMap]
  have h1 : ∀ w : S → Fin 2,
      parallelepiped x h (faceMap S 0 w) = parallelepiped x (fun t : S => h t) w := by
    intro w
    rw [parallelepiped_faceMap]
    simp
  simp only [h1]
  rw [← mobius_univ_comp_equiv S.equivFin.symm, ← mobius_univ_parallelepiped]
  congr 1
  funext v
  rw [parallelepiped_comp_equiv]
  rfl

variable {G : ℕ → AddSubgroup A}

theorem isPolynomialMap_ofFiltration_iff (hG : IsFiltration G) {f : V → A} :
    (Nilspace.ofFiltration G hG).IsPolynomialMap f ↔
      ∀ (m : ℕ) (x : V) (h : Fin m → V), cubeDiff f h x ∈ G m := by
  classical
  constructor
  · intro hf m x h
    have := (isHostKraCube_iff.1 (mem_filtered_iff.1 (hf m x h))) univ
    rwa [mobius_univ_parallelepiped, card_univ, Fintype.card_fin] at this
  · intro hf m x h
    refine mem_filtered_iff.2 (isHostKraCube_iff.2 fun S => ?_)
    rw [mobius_parallelepiped_eq_cubeDiff]
    exact hf _ _ _

theorem isPolynomialMap_smul_const (hG : IsFiltration G) {n s : ℕ} {f : (Fin n → ℤ) → ℤ}
    (hf : IsPolynomialLT (s + 1) f) {g : A} (hg : g ∈ G s) :
    (Nilspace.ofFiltration G hG).IsPolynomialMap (fun x => f x • g) :=
  fun m x h => mem_filtered_iff.2 (IsHostKraCube.smul_const hG.antitone (hf m x h) hg)

theorem IsPolynomialMap.add_ofFiltration (hG : IsFiltration G) {f g : V → A}
    (hf : (Nilspace.ofFiltration G hG).IsPolynomialMap f)
    (hg : (Nilspace.ofFiltration G hG).IsPolynomialMap g) :
    (Nilspace.ofFiltration G hG).IsPolynomialMap (fun x => f x + g x) :=
  fun m x h => mem_filtered_iff.2
    ((mem_filtered_iff.1 (hf m x h)).add (mem_filtered_iff.1 (hg m x h)))

theorem IsPolynomialMap.sum_ofFiltration (hG : IsFiltration G) {α : Type*} (s : Finset α)
    {f : α → V → A} (hf : ∀ a ∈ s, (Nilspace.ofFiltration G hG).IsPolynomialMap (f a)) :
    (Nilspace.ofFiltration G hG).IsPolynomialMap (fun x => ∑ a ∈ s, f a x) :=
  fun m x h => mem_filtered_iff.2
    (IsHostKraCube.sum s fun a ha => mem_filtered_iff.1 (hf a ha m x h))

theorem isPolynomialLT_prod {n : ℕ} (s : Finset (Fin n)) :
    IsPolynomialLT (s.card + 1) (fun x : Fin n → ℤ => ∏ i ∈ s, x i) :=
  fun _ x h => IsDegreeLT.prod s fun i _ => isDegreeLT_two_parallelepiped_apply x h i

end B0063
