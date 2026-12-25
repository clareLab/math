module

public import B0117.Obstruction
public import B0117.Restriction

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem eq_or_eq_of_ne_fin_two {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  by_cases hx : x = a
  · exact Or.inl hx
  · refine Or.inr (Fin.ext ?_)
    have h1 : (x : ℕ) ≠ a := fun e => hx (Fin.ext e)
    have h2 : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    have := x.isLt
    have := a.isLt
    have := b.isLt
    omega

theorem eq_singleton_of_fin_two {A : Finset (Fin 2)} (hA : A.Nonempty ∧ Aᶜ.Nonempty) :
    ∃ i, A = {i} := by
  obtain ⟨i, hi⟩ := hA.1
  obtain ⟨k, hk⟩ := hA.2
  refine ⟨i, eq_singleton_iff_unique_mem.2 ⟨hi, fun x hx => ?_⟩⟩
  have hk' := mem_compl.1 hk
  have hki : k ≠ i := fun e => hk' (e ▸ hi)
  have hkx : k ≠ x := fun e => hk' (e ▸ hx)
  rcases eq_or_eq_of_ne_fin_two hki x with h | h
  · exact absurd h.symm hkx
  · exact h

theorem isMultilinearOn_of_eq {B B' : Finset (Fin 2)} {f : (Fin 2 → V) → K}
    (hf : IsMultilinearOn B f) (h : B = B') : IsMultilinearOn B' f :=
  h ▸ hf

theorem exists_symmetric_bilinear {a b : Fin 2} (hab : a ≠ b) (α : (Fin 2 → V) →ₘₗ[K] K)
    (r : ℕ) (hr : PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r) :
    ∃ α' : (Fin 2 → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (2 * r) := by
  obtain ⟨A, fa, fb, hA, hD⟩ := hr
  have hdual : ∀ j, ∃ (i : Fin 2) (φ : Module.Dual K V),
      ∀ h : Fin 2 → V, fa j (fun x => h x) = φ (h i) := by
    intro j
    obtain ⟨i, hi⟩ := eq_singleton_of_fin_two (hA j)
    have hm := isMultilinearOn_of_eq (IsMultilinearOn.of_multilinearMap (A j) (fa j)) hi
    exact ⟨i, hm.exists_dual_of_singleton⟩
  choose ii φ hφ using hdual
  let Φ : V →ₗ[K] (Fin r → K) := LinearMap.pi φ
  obtain ⟨q, y, ψ, hq, hrep⟩ := exists_span_reps (fun v => Φ v)
    (⇑(Pi.basisFun K (Fin r))) (fun v => by
      rw [(Pi.basisFun K (Fin r)).span_eq]
      exact Submodule.mem_top)
  let c : Fin q → Module.Dual K V := fun l => (ψ l).comp Φ
  let P : V →ₗ[K] V := LinearMap.id - ∑ l, (c l).smulRight (y l)
  have hP : ∀ x, x = P x + ∑ l, c l x • y l := by
    intro x
    simp [P]
  have hΦP : ∀ x, Φ (P x) = 0 := by
    intro x
    have e : Φ x = Φ (P x) + ∑ l, c l x • Φ (y l) := by
      conv_lhs => rw [hP x]
      simp only [map_add, map_sum, map_smul]
    have e2 : Φ x = ∑ l, ψ l (Φ x) • Φ (y l) := hrep x
    simp only [c, LinearMap.comp_apply] at e
    exact add_eq_right.mp (e.symm.trans e2)
  have hφP : ∀ j x, φ j (P x) = 0 := fun j x => by
    have := congrFun (hΦP x) j
    simpa [Φ] using this
  let α' : (Fin 2 → V) →ₘₗ[K] K := α.compLinearMap fun _ => P
  have hα' : ∀ h, α' h = α (fun i => P (h i)) := fun h => MultilinearMap.compLinearMap_apply _ _ _
  have hswap : ∀ h, α' (h ∘ Equiv.swap a b) = α' h := by
    intro h
    have hz : ∑ j, fa j (fun x => P (h x)) * fb j (fun x => P (h x)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hφ j (fun i => P (h i)), hφP, zero_mul]
    have e : α (fun i => P (h i)) - α ((fun i => P (h i)) ∘ Equiv.swap a b) = 0 :=
      (hD (fun i => P (h i))).trans hz
    rw [hα', hα']
    exact (sub_eq_zero.1 e).symm
  have hfix : ∀ u : Equiv.Perm (Fin 2), u a = a → u = 1 := by
    intro u hu
    have hub : u b = b := by
      rcases eq_or_eq_of_ne_fin_two hab (u b) with h | h
      · exact absurd (u.injective (h.trans hu.symm)) hab.symm
      · exact h
    ext i
    rcases eq_or_eq_of_ne_fin_two hab i with rfl | rfl
    · rw [hu]; rfl
    · rw [hub]; rfl
  have hsym : ∀ (π : Equiv.Perm (Fin 2)) h, α' (h ∘ π) = α' h :=
    invariant_of_swap (f := ⇑α') hab (fun u hu h => by rw [hfix u hu]; rfl) hswap
  refine ⟨α', fun π _ h => hsym π h, ?_⟩
  have hdec := decompOn_sub_comp (le_refl 2) α P c y hP
  refine partitionRankLE_of_decompOn (le_refl 2) ((hdec.congr fun h _ => ?_).mono ?_)
  · rw [hα']
  · exact Nat.mul_le_mul_left 2 (hq.trans (le_of_eq (Fintype.card_fin r)))

end B0117
