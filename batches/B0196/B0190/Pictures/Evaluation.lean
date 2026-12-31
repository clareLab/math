module

public import B0190.Pictures.Sites
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α V : Type*} {n : ℕ} {f g : Option (Fin n) → List α}

abbrev Values (n : ℕ) (V : Type*) := Option (Fin n) → ℕ → V

def Agrees (n : ℕ) (x y : ℕ → V) : Prop :=
  ∀ i < n, x i = y i

def Evaluation (w : Site f ≃ Site g) (E : Site f → Equiv.Perm V)
    (R : Fin n → (ℕ → V) → ℕ → V)
    (x : Fin (f none).length → V) (y : Fin (g none).length → V) : Prop :=
  ∃ u v : Values n V,
    (∀ i : Fin (f none).length, u none i = x i) ∧
    (∀ i : Fin (g none).length, v none i = y i) ∧
    (∀ s, v (w s).val.1 (w s).val.2 = E s (u s.val.1 s.val.2)) ∧
    ∀ c, Agrees (f (some c)).length (u (some c)) (R c (v (some c)))

variable (w : Site f ≃ Site g) (E : Site f → Equiv.Perm V)
  (R : Fin n → (ℕ → V) → ℕ → V)
  (hr : ∀ c x y, Agrees (g (some c)).length x y →
    Agrees (f (some c)).length (R c x) (R c y))
  (hw : ∃ h : Fin n → ℕ, ∀ (s : Site f) (i j : Fin n),
    s.val.1 = some i → (w s).val.1 = some j → h i < h j)

include hw hr in
theorem exists_evaluation [Inhabited V] (x : Fin (f none).length → V) :
    ∃ y, Evaluation w E R x y := by
  obtain ⟨h, hh⟩ := hw
  let L : Values n V → Values n V := fun u c j =>
    if hj : j < (g c).length then
      let s := w.symm ⟨(c, j), hj⟩
      E s (u s.val.1 s.val.2)
    else default
  have he (u : Values n V) (s : Site f) :
      L u (w s).val.1 (w s).val.2 = E s (u s.val.1 s.val.2) := by
    unfold L
    rw [dite_eq_left (w s).property]
    simp
  have aux (k : ℕ) : ∃ u : Values n V, (∀ i : Fin (f none).length, u none i = x i) ∧
      ∀ c, h c < k → Agrees (f (some c)).length (u (some c)) (R c (L u (some c))) := by
    induction k with
    | zero =>
      refine ⟨fun _ j => if hj : j < (f none).length then x ⟨j, hj⟩ else default,
        fun i => ?_, fun _ hc => (Nat.not_lt_zero _ hc).elim⟩
      simp
    | succ k ih =>
      obtain ⟨u, hu, hc⟩ := ih
      let z : Values n V
        | none => u none
        | some i => if h i = k then R i (L u (some i)) else u (some i)
      refine ⟨z, hu, ?_⟩
      intro c hck
      have ha : Agrees (g (some c)).length (L u (some c)) (L z (some c)) := by
        intro j hj
        let t : Site g := ⟨(some c, j), hj⟩
        obtain ⟨s, hs⟩ := w.surjective t
        change L u t.val.1 t.val.2 = L z t.val.1 t.val.2
        rw [← hs, he, he]
        cases hi : s.val.1 with
        | none => rfl
        | some i =>
          have hl := hh s i c hi (by rw [hs])
          simp [z, show h i ≠ k by omega]
      intro i hi
      rw [← hr c _ _ ha i hi]
      by_cases hk : h c = k
      · simp [z, hk]
      · simpa only [z, ite_eq_right hk] using hc c (by omega) i hi
  obtain ⟨u, hu, hc⟩ := aux (Finset.univ.sup h + 1)
  exact ⟨fun i => L u none i, u, L u, hu, fun _ => rfl, he u,
    fun c => hc c (Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ c)))⟩

include hw hr in
theorem evaluation_unique {x : Fin (f none).length → V} {y z : Fin (g none).length → V}
    (hy : Evaluation w E R x y) (hz : Evaluation w E R x z) : y = z := by
  obtain ⟨h, hh⟩ := hw
  obtain ⟨u, v, hu, hv, he, hc⟩ := hy
  obtain ⟨u', v', hu', hv', he', hc'⟩ := hz
  let M := Finset.univ.sup h + 1
  have ha (k : ℕ) (o : Option (Fin n)) (ho : (match o with | none => M | some i => h i) ≤ k) :
      Agrees (g o).length (v o) (v' o) := by
    induction k using Nat.strong_induction_on generalizing o with
    | ind k ih =>
      intro j hj
      let t : Site g := ⟨(o, j), hj⟩
      obtain ⟨s, hs⟩ := w.surjective t
      change v t.val.1 t.val.2 = v' t.val.1 t.val.2
      rw [← hs, he, he']
      have hb := s.property
      cases hi : s.val.1 with
      | none =>
        rw [hi] at hb
        exact congrArg (E s) ((hu ⟨_, hb⟩).trans (hu' ⟨_, hb⟩).symm)
      | some i =>
        rw [hi] at hb
        rw [hc i _ hb, hc' i _ hb]
        apply congrArg (E s)
        refine hr i _ _ ?_ _ hb
        exact ih (h i) (by
          cases o with
          | none =>
            exact lt_of_lt_of_le
              (Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ i))) ho
          | some c => exact (hh s i c hi (by rw [hs])).trans_le ho)
          (some i) (by simp)
  funext i
  exact (hv i).symm.trans ((ha M none le_rfl _ i.isLt).trans (hv' i))

end Diagram

end

end B0190.Statements
