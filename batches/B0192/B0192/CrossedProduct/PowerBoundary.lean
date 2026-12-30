module

public import B0192.CrossedProduct.DiagonalCoherence
public import B0192.CrossedProduct.FoxResolution
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {ι k G : Type u} [Group G] [Field k] {F Q I : Type*} [Group F] [Group Q]
  {p : FreeGroup ι →* G}

theorem fox_derivative_ext {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra k G) M]
    {d d' : FreeGroup ι → M}
    (hd : ∀ a b, d (a * b) = d a + of k G (p a) • d b)
    (hd' : ∀ a b, d' (a * b) = d' a + of k G (p a) • d' b)
    (ho : ∀ i, d (FreeGroup.of i) = d' (FreeGroup.of i)) : d = d' := by
  have h : d 1 = 0 := by simpa only [one_mul, map_one, one_smul, left_eq_add] using hd 1 1
  have h' : d' 1 = 0 := by simpa only [one_mul, map_one, one_smul, left_eq_add] using hd' 1 1
  funext x
  induction x with
  | one => exact h.trans h'.symm
  | of i => exact ho i
  | inv_of i ih => rw [fox_derivative_inv h hd, fox_derivative_inv h' hd', ih]
  | mul a b ha hb => rw [hd, hd', ha, hb]

theorem isLeftCoherent_of_power_boundary (hs : Function.Surjective p)
    (w : FreeGroup ι) {n : ℕ} (hn : 0 < n) (hp : p.ker = Subgroup.normalClosure {w ^ n})
    (q : G →* F) (ho : orderOf (q (p w)) = n) (he : (groupAlgebra k q.ker).HasHughesFree ⊤)
    (D : FreeGroup ι → MonoidAlgebra k G)
    (hD : ∀ a b, D (a * b) = D a + of k G (p a) * D b)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hS : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0)
    (hw : D w = ∑ i ∈ S, a i • of k G (g i)) :
    IsLeftCoherent (MonoidAlgebra k q.ker) := by
  classical
  have ho' : orderOf (p w) = n := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hp]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    · exact ho ▸ orderOf_map_dvd q (p w)
  let C := Subgroup.zpowers (p w)
  have hc : ∀ c ∈ C, c ∈ q.ker → c = 1 := by
    intro c h h'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [MonoidHom.mem_ker, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ho] at h'
    rwa [← orderOf_dvd_iff_zpow_eq_one, ho']
  let e := finEquivZPowers (orderOf_pos_iff.mp (ho'.symm ▸ hn : 0 < orderOf (p w)))
  let _ : Fintype C := Fintype.ofEquiv _ e
  let b := Finsupp.basisSingleOne (ι := ι) (R := MonoidAlgebra k G)
  obtain ⟨δ, d, _, hv, hd, hδ, hz⟩ := exists_power_boundary p b hs hp
  let P := b.constr k fun i => D (FreeGroup.of i)
  have hP : P ∘ d = D := by
    refine fox_derivative_ext (p := p) (k := k) ?_ hD ?_
    · intro x y
      simp only [Function.comp_apply, hd, map_add, map_smul]
    · intro i
      rw [Function.comp_apply, hv]
      exact b.constr_basis _ _ i
  apply isLeftCoherent_of_diagonal_boundary q.ker C hc he b δ hδ (d w) _ π hq S hS g hg a ha P
  · exact (congrFun hP w).trans hw
  rw [hz, ← ho', ← Fin.sum_univ_eq_sum_range]
  have hsum := Fintype.sum_equiv e (fun i => of k G (p w ^ i.val) • d w)
    (fun c : C => of k G c.val • d w) (fun _ => rfl)
  rw [hsum]

end B0192
