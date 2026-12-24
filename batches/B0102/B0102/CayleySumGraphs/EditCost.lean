module

public import B0102.BranchAndBound.Soundness
public import B0102.CayleySumGraphs.Instances
public import B0102.Statements.Main

@[expose] public section

namespace B0102.CayleySumGraphs

open Finset B0035.Statements B0102.BranchAndBound

theorem adjG_comm (n a x y : ℕ) : adjG n a x y = adjG n a y x := by
  unfold adjG
  rw [bne_comm, show y + x + 1 = x + y + 1 by omega]

theorem adjH_comm (n a x y : ℕ) : adjH n a x y = adjH n a y x := by
  unfold adjH
  rw [bne_comm, Nat.add_comm y x]

theorem adjG_self (n a x : ℕ) : adjG n a x x = false := by simp [adjG]

theorem adjH_self (n a x : ℕ) : adjH n a x x = false := by simp [adjH]

theorem costPerm_eq_mismatchCount {N : ℕ} (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (A B : ℕ → ℕ → Bool) (hG : ∀ i j : Fin N, G.Adj i j ↔ A i j = true)
    (hH : ∀ u v : Fin N, H.Adj u v ↔ B u v = true) (π : Fin N ≃ Fin N) :
    costPerm G H π = (mismatchCount A B π : ℝ) := by
  unfold costPerm mismatchCount
  push_cast
  refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  have h1 := hG v v'
  have h2 := hH (π v) (π v')
  rcases Bool.eq_false_or_eq_true (A v v') with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (B (π v) (π v')) with hb | hb <;>
    simp_all

theorem mismatchCount_mod_four {n : ℕ} (A B : ℕ → ℕ → Bool) (hA : ∀ x y, A x y = A y x)
    (hB : ∀ x y, B x y = B y x) (hA0 : ∀ x, A x x = false) (π : Equiv.Perm (Fin n)) :
    mismatchCount A B π % 4 =
      ((∑ x : Fin n, ∑ y : Fin n, if A x y then 1 else 0) +
        ∑ u : Fin n, ∑ v : Fin n, if B u v then 1 else 0) % 4 := by
  set f : Fin n → Fin n → ℕ := fun x y => if A x y = true ∧ B (π x) (π y) = true then 1 else 0
    with hf
  have hpoint : ∀ x y : Fin n, (if A x y = B (π x) (π y) then 0 else 1) + 2 * f x y =
      (if A x y then 1 else 0) + if B (π x) (π y) then 1 else 0 := by
    intro x y
    simp only [hf]
    rcases Bool.eq_false_or_eq_true (A x y) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (B (π x) (π y)) with hb | hb <;> simp [ha, hb]
  have hsum : mismatchCount A B π + 2 * ∑ x, ∑ y, f x y =
      (∑ x : Fin n, ∑ y : Fin n, if A x y then 1 else 0) +
        ∑ x : Fin n, ∑ y : Fin n, if B (π x) (π y) then 1 else 0 := by
    unfold mismatchCount
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => hpoint x y
  have hB' : ∑ x : Fin n, ∑ y : Fin n, (if B (π x) (π y) then 1 else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if B u v then 1 else 0 := by
    rw [← Equiv.sum_comp π (fun u => ∑ v : Fin n, if B u v then 1 else 0)]
    refine sum_congr rfl fun x _ => ?_
    exact Equiv.sum_comp π (fun v => if B (π x) v then 1 else 0)
  have hsym : ∀ x y, f x y = f y x := by
    intro x y
    simp only [hf, hA x y, hB (π x) (π y)]
  have hdiag : ∀ x, f x x = 0 := by
    intro x
    simp [hf, hA0]
  have heven : ∑ x, ∑ y, f x y = 2 * ∑ x, ∑ y, if x < y then f x y else 0 := by
    have hsplit : ∀ x y, f x y = (if x < y then f x y else 0) + (if y < x then f x y else 0) := by
      intro x y
      rcases lt_trichotomy x y with h | h | h
      · simp [h, not_lt.2 h.le]
      · subst h
        simp [hdiag]
      · simp [h, not_lt.2 h.le]
    have e2 : ∑ x, ∑ y, (if y < x then f x y else 0) = ∑ x, ∑ y, if x < y then f x y else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [hsym]
    calc ∑ x, ∑ y, f x y
        = ∑ x, ∑ y, ((if x < y then f x y else 0) + (if y < x then f x y else 0)) :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => hsplit x y
      _ = 2 * ∑ x, ∑ y, if x < y then f x y else 0 := by
          simp only [sum_add_distrib, e2]
          ring
  rw [← hB']
  rw [heven] at hsum
  omega

theorem mismatchCount_perm_comp {n : ℕ} (A B : ℕ → ℕ → Bool) (π σ : Equiv.Perm (Fin n))
    (hσ : ∀ u v : Fin n, B (σ u) (σ v) = B u v) :
    mismatchCount A B (π.trans σ) = mismatchCount A B π := by
  unfold mismatchCount
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Equiv.trans_apply, hσ]

theorem lower_bound_of_roots {n bound : ℕ} {A B : ℕ → ℕ → Bool} (hn : 0 < n)
    (Γ : List (Equiv.Perm (Fin n))) (hΓ : ∀ σ ∈ Γ, ∀ u v : Fin n, B (σ u) (σ v) = B u v)
    (roots : List ℕ) (hcov : ∀ y : Fin n, ∃ σ ∈ Γ, ((σ y : Fin n) : ℕ) ∈ roots)
    (hroots : ∀ y0 ∈ roots, ExtensionsCostAtLeast n bound A B [(0, y0)]) (π : Equiv.Perm (Fin n)) :
    bound < mismatchCount A B π := by
  obtain ⟨σ, hσ, hy⟩ := hcov (π ⟨0, hn⟩)
  rw [← mismatchCount_perm_comp A B π σ (hΓ σ hσ)]
  refine hroots _ hy (π.trans σ) ?_
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hn, rfl⟩

theorem extensionsCostAtLeast_of_checkParts8 {Ls : List (List (ℕ × ℕ))} {data : List ℕ}
    {D : List (List (ℕ × ℕ))} (h : checkParts cayleySumGraph8 Ls data [] D = true)
    (hD : ∀ L' ∈ D, ExtensionsCostAtLeast 8 6 (adjG 8 3) (adjH 8 3) L') :
    ∀ L ∈ Ls, ExtensionsCostAtLeast 8 6 (adjG 8 3) (adjH 8 3) L :=
  checkParts_sound (by norm_num) (adjG_comm 8 3) (adjH_comm 8 3) (adjG_self 8 3)
    (adjH_self 8 3) 6 Ls data [] D (cayleySumGraph8_eq ▸ h) hD

theorem extensionsCostAtLeast_of_checkParts14 {Ls : List (List (ℕ × ℕ))} {data : List ℕ}
    {D : List (List (ℕ × ℕ))} (h : checkParts cayleySumGraph14 Ls data [] D = true)
    (hD : ∀ L' ∈ D, ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L') :
    ∀ L ∈ Ls, ExtensionsCostAtLeast 14 18 (adjG 14 5) (adjH 14 5) L :=
  checkParts_sound (by norm_num) (adjG_comm 14 5) (adjH_comm 14 5) (adjG_self 14 5)
    (adjH_self 14 5) 18 Ls data [] D (cayleySumGraph14_eq ▸ h) hD

theorem extensionsCostAtLeast_of_checkParts20 {Ls : List (List (ℕ × ℕ))} {data : List ℕ}
    {D : List (List (ℕ × ℕ))} (h : checkParts cayleySumGraph20 Ls data [] D = true)
    (hD : ∀ L' ∈ D, ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L') :
    ∀ L ∈ Ls, ExtensionsCostAtLeast 20 30 (adjG 20 7) (adjH 20 7) L :=
  checkParts_sound (by norm_num) (adjG_comm 20 7) (adjH_comm 20 7) (adjG_self 20 7)
    (adjH_self 20 7) 30 Ls data [] D (cayleySumGraph20_eq ▸ h) hD

theorem extensionsCostAtLeast_of_checkParts26 {Ls : List (List (ℕ × ℕ))} {data : List ℕ}
    {D : List (List (ℕ × ℕ))} (h : checkParts cayleySumGraph26 Ls data [] D = true)
    (hD : ∀ L' ∈ D, ExtensionsCostAtLeast 26 42 (adjG 26 9) (adjH 26 9) L') :
    ∀ L ∈ Ls, ExtensionsCostAtLeast 26 42 (adjG 26 9) (adjH 26 9) L :=
  checkParts_sound (by norm_num) (adjG_comm 26 9) (adjH_comm 26 9) (adjG_self 26 9)
    (adjH_self 26 9) 42 Ls data [] D (cayleySumGraph26_eq ▸ h) hD

end B0102.CayleySumGraphs
