module

public import B0058.Lattice.Difference
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Int.Init

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

def unitVector (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

theorem cast_vertex_eq_parallelepiped (v : Fin n → Fin 2) :
    (fun i => ((v i : ℕ) : ℤ)) = parallelepiped 0 (fun j => unitVector j) v := by
  funext i
  simp [parallelepiped, unitVector, Finset.sum_apply]

def indefiniteSum (F : ℤ → A) : ℤ → A
  | Int.ofNat m => ∑ s ∈ Finset.range m, F s
  | Int.negSucc m => -∑ s ∈ Finset.range (m + 1), F (Int.negSucc s)

theorem indefiniteSum_zero (F : ℤ → A) : indefiniteSum F 0 = 0 := by
  simp [indefiniteSum]

theorem indefiniteSum_succ (F : ℤ → A) (t : ℤ) :
    indefiniteSum F (t + 1) - indefiniteSum F t = F t := by
  rcases t with m | m
  · have : (Int.ofNat m : ℤ) + 1 = Int.ofNat (m + 1) := rfl
    rw [this]
    simp [indefiniteSum, Finset.sum_range_succ]
  · rcases m with _ | m
    · have : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [this]
      simp [indefiniteSum]
    · have : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
        simp only [Int.negSucc_eq]
        push_cast
        ring
      rw [this]
      simp only [indefiniteSum]
      rw [Finset.sum_range_succ _ (m + 1)]
      abel

theorem eq_indefiniteSum {F : ℤ → A} {G : ℤ → A} (h : ∀ t, G (t + 1) - G t = F t) (t : ℤ) :
    G t = G 0 + indefiniteSum F t := by
  induction t with
  | zero => simp [indefiniteSum_zero]
  | succ i ih =>
    have h1 := h i
    have h2 := indefiniteSum_succ F i
    rw [sub_eq_iff_eq_add] at h1 h2
    rw [h1, h2, ih]
    abel
  | pred i ih =>
    have h1 := h (-(i : ℤ) - 1)
    have h2 := indefiniteSum_succ F (-(i : ℤ) - 1)
    simp only [sub_add_cancel] at h1 h2
    have e1 : G (-(i : ℤ) - 1) = G (-(i : ℤ)) - F (-(i : ℤ) - 1) := by
      rw [← h1]
      abel
    have e2 : indefiniteSum F (-(i : ℤ) - 1) =
        indefiniteSum F (-(i : ℤ)) - F (-(i : ℤ) - 1) := by
      rw [← h2]
      abel
    rw [e1, e2, ih]
    abel

theorem indefiniteSum_fwdDiff (G : ℤ → A) (t : ℤ) :
    indefiniteSum (fun s => G (s + 1) - G s) t = G t - G 0 := by
  have h := eq_indefiniteSum (F := fun s => G (s + 1) - G s) (G := G) (fun s => rfl) t
  rw [h]
  abel

theorem indefiniteSum_sub (F F' : ℤ → A) (t : ℤ) :
    indefiniteSum (fun s => F s - F' s) t = indefiniteSum F t - indefiniteSum F' t := by
  have key : ∀ s, (indefiniteSum F (s + 1) - indefiniteSum F' (s + 1)) -
      (indefiniteSum F s - indefiniteSum F' s) = F s - F' s := by
    intro s
    rw [← indefiniteSum_succ F s, ← indefiniteSum_succ F' s]
    abel
  have h := eq_indefiniteSum (F := fun s => F s - F' s)
    (G := fun t => indefiniteSum F t - indefiniteSum F' t) key t
  simp only [indefiniteSum_zero, sub_zero, zero_add] at h
  exact h.symm

def antidifference : (n : ℕ) → (Fin n → (Fin n → ℤ) → A) → (Fin n → ℤ) → A
  | 0, _, _ => 0
  | n + 1, ψ, x => antidifference n (fun i y => ψ i.castSucc (Fin.snoc y 0)) (Fin.init x) +
      indefiniteSum (fun t => ψ (Fin.last n) (Fin.snoc (Fin.init x) t)) (x (Fin.last n))

theorem snoc_add_unitVector_last (y : Fin n → ℤ) (t : ℤ) :
    (Fin.snoc y t : Fin (n + 1) → ℤ) + unitVector (Fin.last n) = Fin.snoc y (t + 1) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [unitVector]
  · simp [unitVector, Fin.castSucc_ne_last]

theorem snoc_add_unitVector_castSucc (y : Fin n → ℤ) (t : ℤ) (i : Fin n) :
    (Fin.snoc y t : Fin (n + 1) → ℤ) + unitVector i.castSucc =
      Fin.snoc (y + unitVector i) t := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [unitVector, (Fin.castSucc_ne_last i).symm]
  · simp [unitVector]

theorem antidifference_snoc (ψ : Fin (n + 1) → (Fin (n + 1) → ℤ) → A) (y : Fin n → ℤ) (t : ℤ) :
    antidifference (n + 1) ψ (Fin.snoc y t) =
      antidifference n (fun i y => ψ i.castSucc (Fin.snoc y 0)) y +
        indefiniteSum (fun t => ψ (Fin.last n) (Fin.snoc y t)) t := by
  simp [antidifference]

theorem fwdDiff_antidifference : ∀ (n : ℕ) (ψ : Fin n → (Fin n → ℤ) → A),
    (∀ i i', fwdDiff (unitVector i') (ψ i) = fwdDiff (unitVector i) (ψ i')) →
      ∀ i, fwdDiff (unitVector i) (antidifference n ψ) = ψ i
  | 0, _, _, i => i.elim0
  | n + 1, ψ, hψ, i => by
    funext x
    rw [← Fin.snoc_init_self x]
    set y := Fin.init x
    set t := x (Fin.last n)
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [fwdDiff, snoc_add_unitVector_last, antidifference_snoc, antidifference_snoc,
        add_sub_add_left_eq_sub, indefiniteSum_succ]
    · have hψ' : ∀ a b : Fin n, fwdDiff (unitVector b) (fun y => ψ a.castSucc (Fin.snoc y 0)) =
          fwdDiff (unitVector a) (fun y => ψ b.castSucc (Fin.snoc y 0)) := by
        intro a b
        funext z
        have := congrFun (hψ a.castSucc b.castSucc) (Fin.snoc z 0)
        simpa [fwdDiff, snoc_add_unitVector_castSucc] using this
      have ih := congrFun (fwdDiff_antidifference n _ hψ' i') y
      have hc : (fun s => ψ (Fin.last n) (Fin.snoc (y + unitVector i') s) -
          ψ (Fin.last n) (Fin.snoc y s)) = fun s => ψ i'.castSucc (Fin.snoc y (s + 1)) -
            ψ i'.castSucc (Fin.snoc y s) := by
        funext s
        have := congrFun (hψ (Fin.last n) i'.castSucc) (Fin.snoc y s)
        simpa [fwdDiff, snoc_add_unitVector_castSucc, snoc_add_unitVector_last] using this
      rw [fwdDiff, snoc_add_unitVector_castSucc, antidifference_snoc, antidifference_snoc]
      simp only [fwdDiff] at ih
      have e : indefiniteSum (fun s => ψ (Fin.last n) (Fin.snoc (y + unitVector i') s)) t -
          indefiniteSum (fun s => ψ (Fin.last n) (Fin.snoc y s)) t =
            ψ i'.castSucc (Fin.snoc y t) - ψ i'.castSucc (Fin.snoc y 0) := by
        rw [← indefiniteSum_sub, hc,
          indefiniteSum_fwdDiff (fun s => ψ i'.castSucc (Fin.snoc y s))]
      calc _ = (antidifference n (fun i y => ψ i.castSucc (Fin.snoc y 0)) (y + unitVector i') -
            antidifference n (fun i y => ψ i.castSucc (Fin.snoc y 0)) y) +
          (indefiniteSum (fun s => ψ (Fin.last n) (Fin.snoc (y + unitVector i') s)) t -
            indefiniteSum (fun s => ψ (Fin.last n) (Fin.snoc y s)) t) := by abel
        _ = ψ i'.castSucc (Fin.snoc y t) := by rw [ih, e]; abel

theorem unitVector_snoc {r : ℕ} (j : Fin r → Fin n) (i : Fin n) :
    (fun l => unitVector ((Fin.snoc j i : Fin (r + 1) → Fin n) l)) =
      (Fin.snoc (fun l => unitVector (j l)) (unitVector i) : Fin (r + 1) → Fin n → ℤ) := by
  funext l
  refine Fin.lastCases ?_ (fun m => ?_) l <;> simp

theorem iteratedDiff_unitVector_snoc {r : ℕ} (j : Fin r → Fin n) (i : Fin n)
    (φ : (Fin n → ℤ) → A) :
    iteratedDiff (fun l => unitVector ((Fin.snoc j i : Fin (r + 1) → Fin n) l)) φ =
      fwdDiff (unitVector i) (iteratedDiff (fun l => unitVector (j l)) φ) := by
  funext x
  rw [unitVector_snoc, iteratedDiff_snoc, fwdDiff]

def snocPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun k := Fin.lastCases (Fin.last r) (fun l => (σ l).castSucc) k
  invFun k := Fin.lastCases (Fin.last r) (fun l => (σ.symm l).castSucc) k
  left_inv k := by
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp
  right_inv k := by
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp

theorem snoc_comp_perm {r : ℕ} {α : Type*} (j : Fin r → α) (σ : Equiv.Perm (Fin r)) (i : α) :
    (Fin.snoc (j ∘ σ) i : Fin (r + 1) → α) = (Fin.snoc j i : Fin (r + 1) → α) ∘ snocPerm σ := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [snocPerm]

theorem snoc_update {r : ℕ} {α : Type*} (j : Fin r → α) (l : Fin r) (i : α) :
    (Fin.snoc (Function.update j l i) (j l) : Fin (r + 1) → α) =
      (Fin.snoc j i : Fin (r + 1) → α) ∘ Equiv.swap l.castSucc (Fin.last r) := by
  funext k
  refine Fin.lastCases ?_ (fun m => ?_) k
  · simp [Equiv.swap_apply_right]
  · by_cases hm : m = l
    · subst hm
      simp [Equiv.swap_apply_left]
    · have h1 : m.castSucc ≠ l.castSucc := fun h => hm (Fin.castSucc_injective _ h)
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 (Fin.castSucc_ne_last m)]
      simp [Function.update_of_ne hm]

theorem exists_iteratedDiff_eq : ∀ (r : ℕ) (δ : (Fin r → Fin n) → (Fin n → ℤ) → A),
    (∀ j (σ : Equiv.Perm (Fin r)), δ (j ∘ σ) = δ j) →
    (∀ j l i,
      fwdDiff (unitVector i) (δ j) = fwdDiff (unitVector (j l)) (δ (Function.update j l i))) →
    ∃ φ : (Fin n → ℤ) → A, ∀ j, iteratedDiff (fun l => unitVector (j l)) φ = δ j
  | 0, δ, _, _ => ⟨δ Fin.elim0, fun j => by
      funext x
      rw [iteratedDiff_zero, Subsingleton.elim j Fin.elim0]⟩
  | r + 1, δ, hsym, hcomp => by
    have hfam : ∀ j : Fin r → Fin n, ∀ i i', fwdDiff (unitVector i') (δ (Fin.snoc j i)) =
        fwdDiff (unitVector i) (δ (Fin.snoc j i')) := by
      intro j i i'
      have := hcomp (Fin.snoc j i) (Fin.last r) i'
      have hu : Function.update (Fin.snoc j i : Fin (r + 1) → Fin n) (Fin.last r) i' =
          Fin.snoc j i' := by
        funext k
        refine Fin.lastCases ?_ (fun l => ?_) k
        · simp
        · simp [Fin.castSucc_ne_last]
      rwa [hu, Fin.snoc_last] at this
    set δ' : (Fin r → Fin n) → (Fin n → ℤ) → A :=
      fun j => antidifference n (fun i => δ (Fin.snoc j i)) with hδ'
    have hδ'fwdDiff : ∀ j i, fwdDiff (unitVector i) (δ' j) = δ (Fin.snoc j i) :=
      fun j i => fwdDiff_antidifference n _ (hfam j) i
    have hsym' : ∀ j (σ : Equiv.Perm (Fin r)), δ' (j ∘ σ) = δ' j := by
      intro j σ
      simp only [hδ']
      congr 1
      funext i
      rw [snoc_comp_perm, hsym]
    have hcomp' : ∀ j l i, fwdDiff (unitVector i) (δ' j) =
        fwdDiff (unitVector (j l)) (δ' (Function.update j l i)) := by
      intro j l i
      rw [hδ'fwdDiff, hδ'fwdDiff, snoc_update, hsym]
    obtain ⟨φ, hφ⟩ := exists_iteratedDiff_eq r δ' hsym' hcomp'
    refine ⟨φ, fun j => ?_⟩
    rw [← Fin.snoc_init_self j, iteratedDiff_unitVector_snoc, hφ, hδ'fwdDiff]

end B0058
