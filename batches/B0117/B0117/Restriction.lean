module

public import B0117.PartitionRank
public import B0055.SpanReps
public import B0117.SymmetricUpToRank

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem isMultilinearOn_dual_apply (t : Fin d) (c : Module.Dual K V) :
    IsMultilinearOn {t} (fun h : Fin d → V => c (h t)) where
  eq_of_eqOn h h' hh := by rw [hh t (mem_singleton_self t)]
  map_add h i hi a b := by rw [mem_singleton.1 hi]; simp
  map_smul h i hi x a := by rw [mem_singleton.1 hi]; simp

theorem isMultilinearOn_compLinearMap (α : (Fin d → V) →ₘₗ[K] K) (L : Fin d → V →ₗ[K] V) :
    IsMultilinearOn univ (fun h => α (fun i => L i (h i))) :=
  (isMultilinearOn_univ (α.compLinearMap L)).congr fun _ => MultilinearMap.compLinearMap_apply _ _ _

noncomputable def partialComp (P : V →ₗ[K] V) (t : ℕ) (h : Fin d → V) : Fin d → V :=
  fun i => if (i : ℕ) < t then P (h i) else h i

theorem sub_partialComp_succ (α : (Fin d → V) →ₘₗ[K] K) {q : ℕ} (P : V →ₗ[K] V)
    (c : Fin q → Module.Dual K V) (y : Fin q → V) (hP : ∀ x, x = P x + ∑ l, c l x • y l)
    (t : Fin d) (h : Fin d → V) :
    α (partialComp P t h) - α (partialComp P ((t : ℕ) + 1) h) =
      ∑ l, c l (h t) * α (update (partialComp P ((t : ℕ) + 1) h) t (y l)) := by
  set g := partialComp P ((t : ℕ) + 1) h with hg
  have e1 : partialComp P t h = update g t (P (h t) + ∑ l, c l (h t) • y l) := by
    rw [← hP]
    funext i
    by_cases hi : i = t
    · subst hi
      simp [partialComp]
    · rw [update_of_ne hi]
      have hi' : (i : ℕ) ≠ t := fun e => hi (Fin.ext e)
      simp only [hg, partialComp]
      split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : update g t (P (h t)) = g := by
    have : g t = P (h t) := by simp [hg, partialComp]
    rw [← this, update_eq_self]
  rw [e1, α.map_update_add, e2, α.map_update_sum]
  simp only [α.map_update_smul, smul_eq_mul, RingHom.id_apply]
  ring

theorem isMultilinearOn_update_partialComp (α : (Fin d → V) →ₘₗ[K] K) (P : V →ₗ[K] V)
    (t : Fin d) (v : V) :
    IsMultilinearOn {t}ᶜ (fun h => α (update (partialComp P ((t : ℕ) + 1) h) t v)) := by
  let L : Fin d → V →ₗ[K] V := fun i => if (i : ℕ) < t then P else LinearMap.id
  have h1 := (isMultilinearOn_compLinearMap α L).slice {t}ᶜ (fun _ => v)
  rw [inter_univ] at h1
  refine h1.congr fun h => congrArg α (funext fun i => ?_)
  by_cases hi : i = t
  · subst hi
    simp [L]
  · rw [update_of_ne hi]
    have hi' : (i : ℕ) ≠ t := fun e => hi (Fin.ext e)
    simp only [L, partialComp, Finset.piecewise, mem_compl, mem_singleton, hi, not_false_eq_true,
      ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem decompOn_sub_comp (hd : 2 ≤ d) (α : (Fin d → V) →ₘₗ[K] K) {q : ℕ} (P : V →ₗ[K] V)
    (c : Fin q → Module.Dual K V) (y : Fin q → V) (hP : ∀ x, x = P x + ∑ l, c l x • y l) :
    DecompOn Set.univ univ (fun h => α h - α (fun i => P (h i))) (d * q) := by
  have hsum : ∀ h : Fin d → V, α h - α (fun i => P (h i)) =
      ∑ t : Fin d, ∑ l, c l (h t) * α (update (partialComp P ((t : ℕ) + 1) h) t (y l)) := by
    intro h
    have e0 : partialComp P 0 h = h := funext fun i => by simp [partialComp]
    have ed : partialComp P d h = fun i => P (h i) := funext fun i => by
      simp [partialComp, i.isLt]
    simp only [← sub_partialComp_succ α P c y hP]
    rw [Fin.sum_univ_eq_sum_range
      (fun t : ℕ => α (partialComp P t h) - α (partialComp P (t + 1) h)) d,
      Finset.sum_range_sub' (fun t : ℕ => α (partialComp P t h)) d, e0, ed]
  have hone : ∀ (t : Fin d) (l : Fin q), DecompOn Set.univ univ
      (fun h => c l (h t) * α (update (partialComp P ((t : ℕ) + 1) h) t (y l))) 1 := by
    intro t l
    have hc : ({t}ᶜ : Finset (Fin d)).Nonempty := by
      by_cases ht : (t : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, by simp only [mem_compl, mem_singleton, Fin.ext_iff]; omega⟩
      · exact ⟨⟨0, by omega⟩, by simp only [mem_compl, mem_singleton, Fin.ext_iff]; omega⟩
    exact decompOn_mul (singleton_nonempty t) hc disjoint_compl_right (union_compl _)
      (isMultilinearOn_dual_apply t (c l)) (isMultilinearOn_update_partialComp α P t (y l))
  have h2 := DecompOn.sum (univ : Finset (Fin d)) fun t _ =>
    DecompOn.sum (univ : Finset (Fin q)) fun l _ => hone t l
  refine (h2.congr fun h _ => (hsum h).symm).mono ?_
  simp

end B0117
