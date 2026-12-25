module

public import B0063.Filtered.Morphism
public import B0063.Filtered.Exponent
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0063

open Finset Function B0058 B0057 B0057.Statements

variable {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A} {p : ℕ}

theorem IsHomogeneousFiltration.pow_nsmul_mem (hH : IsHomogeneousFiltration p G) (hp : 1 ≤ p)
    {s : ℕ} {a : A} (ha : a ∈ G s) (d : ℕ) : (p ^ d) • a ∈ G (s + d * (p - 1)) := by
  induction d with
  | zero => simpa using ha
  | succ d ih =>
    have h1 := hH _ _ ih
    rw [pow_succ', ← smul_smul]
    have e : s + d * (p - 1) + p - 1 = s + (d + 1) * (p - 1) := by
      rw [add_one_mul]
      generalize d * (p - 1) = M
      omega
    rwa [e] at h1

theorem IsHomogeneousFiltration.zpow_smul_mem (hH : IsHomogeneousFiltration p G) (hp : 2 ≤ p)
    (hG : IsFiltration G) {s m : ℕ} {a : A} (ha : a ∈ G s) :
    ((p : ℤ) ^ ceilExponent p s m) • a ∈ G m := by
  have h1 := hH.pow_nsmul_mem (by omega) ha (ceilExponent p s m)
  rw [← Nat.cast_pow, natCast_zsmul]
  exact hG.antitone (le_add_ceilExponent_mul hp s m) h1

theorem isWeaklyHomogeneousInDimension_ofFiltration (hp : p.Prime) (hG : IsFiltration G)
    (hH : IsHomogeneousFiltration p G) (n : ℕ) :
    (Nilspace.ofFiltration G hG).IsWeaklyHomogeneousInDimension p n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  intro c hc
  have hcH := mem_filtered_iff.1 hc
  refine ⟨fun x => ∑ S, (∏ j ∈ S, ((x j).val : ℤ)) • mobius c S, ?_, fun v => ?_⟩
  · rw [Nilspace.isMorphism_degree_one_iff, isPolynomialMap_ofFiltration_iff]
    intro m x h
    rw [cubeDiff_eq_mixedDiff, mixedDiff_sum]
    refine sum_mem fun S _ => ?_
    have e : mixedDiff (fun y : Fin n → ZMod p => (∏ j ∈ S, ((y j).val : ℤ)) • mobius c S)
        h univ x = cubeDiff (fun y : Fin n → ZMod p => ∏ j ∈ S, ((y j).val : ℤ)) h x •
          mobius c S := by
      rw [cubeDiff_eq_mixedDiff, ← zmultiplesHom_apply, ← mixedDiff_comp_hom]
      simp only [zmultiplesHom_apply]
    rw [e]
    obtain ⟨q, hq⟩ := pow_ceilExponent_dvd (hasPadicDegree_prod_val (p := p) S) h x
    rw [hq, mul_comm, mul_smul]
    exact AddSubgroup.zsmul_mem _ (hH.zpow_smul_mem hp.two_le hG (isHostKraCube_iff.1 hcH S)) q
  · show ∑ S, (∏ j ∈ S, ((((v j : ℕ) : ZMod p)).val : ℤ)) • mobius c S = c v
    rw [← sum_mobius c v]
    unfold monomialSum
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : ∀ i ∈ S, v i = 1
    · rw [ite_eq_left hS, Finset.prod_eq_one (fun j hj => by
        rw [hS j hj, Fin.val_one, Nat.cast_one, ZMod.val_one, Nat.cast_one]), one_smul]
    · rw [ite_eq_right hS]
      obtain ⟨j, hj⟩ := not_forall.1 hS
      obtain ⟨hj, hne⟩ := Classical.not_imp.1 hj
      rw [Finset.prod_eq_zero hj (by rw [(fin_two_cases _).resolve_right hne]; simp), zero_smul]

theorem isHomogeneous_ofFiltration (hp : p.Prime) (hG : IsFiltration G) {k : ℕ}
    (hk : G (k + 1) = ⊥) (hH : IsHomogeneousFiltration p G) :
    (Nilspace.ofFiltration G hG).IsHomogeneous p :=
  (homogeneousStepNilspaces p hp k A _ (isStep_ofFiltration hG hk)).2
    (isWeaklyHomogeneousInDimension_ofFiltration hp hG hH k)

end B0063
