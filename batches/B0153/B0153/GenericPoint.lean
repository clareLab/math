module

public import B0153.Cardinality
public import B0078.Twist.Perturbation

@[expose] public section

open Module

namespace B0153

noncomputable section

lemma cons_add_smul_single {n : ℕ} (s : ℂ) (y : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    (Fin.cons s (y + t • Pi.single i 1) : Fin (n + 1) → ℂ) =
      (Fin.cons s y : Fin (n + 1) → ℂ) + t • Pi.single i.succ 1 := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Pi.single_apply, Fin.succ_inj]

lemma cons_eq_add_smul_single {n : ℕ} (s s' : ℂ) (y : Fin n → ℂ) :
    (Fin.cons s y : Fin (n + 1) → ℂ) =
      (Fin.cons s' y : Fin (n + 1) → ℂ) + (s - s') • Pi.single 0 1 := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

variable {ι : Type} {V W : ι → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)] [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]

lemma exists_max_rank {α : Type} [Nonempty α] {k : ι} (ψ : α → (V k →ₗ[ℂ] W k)) :
    ∃ a, ∀ b, finrank ℂ (LinearMap.range (ψ b)) ≤ finrank ℂ (LinearMap.range (ψ a)) := by
  let r : α → ℕ := fun a => finrank ℂ (LinearMap.range (ψ a))
  have hbdd : BddAbove (Set.range r) :=
    ⟨finrank ℂ (V k), by rintro _ ⟨a, rfl⟩; exact LinearMap.finrank_range_le (ψ a)⟩
  obtain ⟨a, ha⟩ := Nat.sSup_mem (Set.range_nonempty r) hbdd
  refine ⟨a, fun b => ?_⟩
  show r b ≤ r a
  rw [ha]
  exact le_csSup hbdd ⟨b, rfl⟩

theorem exists_generic_point : ∀ (n : ℕ) (U : Fin n → Set ℂ),
    (∀ i, (U i).Infinite ∧ Cardinal.mk ι < Cardinal.mk (U i)) →
    ∀ (ψ : ∀ k, (Fin n → ℂ) → (V k →ₗ[ℂ] W k)) (D : ∀ k, Fin n → (V k →ₗ[ℂ] W k)),
    (∀ k x i (t : ℂ), ψ k (x + t • Pi.single i 1) = ψ k x - t • D k i) →
    ∃ x₀ : Fin n → ℂ, (∀ i, x₀ i ∈ U i) ∧
      ∀ k x, finrank ℂ (LinearMap.range (ψ k x)) ≤ finrank ℂ (LinearMap.range (ψ k x₀))
  | 0, _, _, _, _, _ => ⟨0, fun i => i.elim0, fun k x => by rw [Subsingleton.elim x 0]⟩
  | n + 1, U, hU, ψ, D, hψ => by
    choose a ha using fun k => exists_max_rank (ψ k)
    obtain ⟨y, hyU, hy⟩ := exists_generic_point n (fun i => U i.succ) (fun i => hU i.succ)
      (fun k y => ψ k (Fin.cons (a k 0) y : Fin (n + 1) → ℂ)) (fun k i => D k i.succ)
      (fun k y i t => by rw [cons_add_smul_single, hψ])
    have hφ : ∀ k x, finrank ℂ (LinearMap.range (ψ k x)) ≤
        finrank ℂ (LinearMap.range (ψ k (Fin.cons (a k 0) y : Fin (n + 1) → ℂ))) := by
      intro k x
      refine (ha k x).trans ?_
      have := hy k (Fin.tail (a k))
      rwa [Fin.cons_self_tail] at this
    obtain ⟨s, hsU, hs⟩ := exists_mem_forall_notMem (hU 0).1 (hU 0).2
      (fun k => (fun ε => ε + a k 0) ''
        {ε | finrank ℂ (LinearMap.range (ψ k (Fin.cons (a k 0) y : Fin (n + 1) → ℂ) - ε • D k 0))
          < finrank ℂ (LinearMap.range (ψ k (Fin.cons (a k 0) y : Fin (n + 1) → ℂ)))})
      (fun k => (B0078.Perturbation.finite_rank_drop _ _).image _)
    refine ⟨(Fin.cons s y : Fin (n + 1) → ℂ), fun i => ?_, fun k x => (hφ k x).trans ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact hsU
      · rw [Fin.cons_succ]
        exact hyU j
    · rw [cons_eq_add_smul_single s (a k 0), hψ]
      by_contra h
      exact hs k ⟨s - a k 0, not_le.mp h, sub_add_cancel s (a k 0)⟩

end

end B0153
