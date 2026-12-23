module

public import HNS.CoreCluster
public import HNS.TransportEst

/-!
# Marks in a cluster group

For a cluster system `X` on `V` whose generators satisfy the relations of `G`
locally (`LocalRel X.ρ B R`), every central element `g` of `G` with a short word
has a mark `X.mark w g`, the class of the evaluation of its word.

* `defect_evalWord_le`: that evaluation commutes with the generators off `B`;
* `MarkCtx.mark_mul`: marks multiply;
* `MarkCtx.mark_one`, `MarkCtx.mark_ne_one`: the mark of `1` is `1`, and the mark
  of any other short central element is not.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G] {S : Finset G} {V : Type} [Fintype V] [DecidableEq V]

/-- Central elements with short words. -/
def Short (R : ℕ) (w : G → List ↥S) (g : G) : Prop :=
  (∀ s : ↥S, g * (s : G) = (s : G) * g) ∧ 2 * (w g).length + 1 ≤ R

/-- The word of a short central element commutes with the generators off the
exceptional set. -/
theorem defect_evalWord_le (ρ : ↥S → Equiv.Perm V) {B : Finset V} {R : ℕ}
    (hloc : LocalRel ρ B R) (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g) {g : G}
    (hg : Short R w g) :
    defect ρ (evalWord ρ (w g)) ≤ S.card * B.card := by
  classical
  change SoficGroups.permutationCommutationDefect ρ (evalWord ρ (w g)) ≤ _
  unfold SoficGroups.permutationCommutationDefect
  have hterm : ∀ s : ↥S,
      (univ.filter fun x ↦ evalWord ρ (w g) (ρ s x) ≠ ρ s (evalWord ρ (w g) x)).card ≤
        B.card := by
    intro s
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hxB
    apply hx.2
    have h1 : evalWord ρ (w g ++ [s]) x = evalWord ρ (s :: w g) x := by
      apply hloc.rel _ _ _ _ _ x hxB
      · rw [List.length_append, List.length_singleton]
        have := hg.2
        omega
      · rw [List.length_cons]
        have := hg.2
        omega
      · simp only [wordValue_append, wordValue_cons, wordValue_nil, mul_one, hw]
        exact hg.1 s
    rw [evalWord_append, evalWord_cons, evalWord_cons, evalWord_nil, mul_one] at h1
    exact h1
  calc ∑ s : ↥S, (univ.filter fun x ↦
        evalWord ρ (w g) (ρ s x) ≠ ρ s (evalWord ρ (w g) x)).card
      ≤ ∑ _s : ↥S, B.card := Finset.sum_le_sum (fun s _ ↦ hterm s)
    _ = S.card * B.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

open Classical in
/-- The mark of a group element in a cluster group: the class of the evaluation of
its word (and `1` if that evaluation is not an almost-centralizer). -/
noncomputable def ClusterSystem.mark (X : ClusterSystem V ↥S) (w : G → List ↥S) (g : G) :
    X.H :=
  if hg : defect X.ρ (evalWord X.ρ (w g)) ≤ X.tol then X.cls (evalWord X.ρ (w g)) hg else 1

theorem ClusterSystem.mark_eq (X : ClusterSystem V ↥S) (w : G → List ↥S) {g : G}
    (hg : defect X.ρ (evalWord X.ρ (w g)) ≤ X.tol) :
    X.mark w g = X.cls (evalWord X.ρ (w g)) hg := by
  unfold ClusterSystem.mark
  rw [dite_eq_left hg]

/-- What makes the marks of short central elements behave. -/
structure MarkCtx (X : ClusterSystem V ↥S) (w : G → List ↥S) (R : ℕ) where
  /-- the exceptional set -/
  B : Finset V
  loc : LocalRel X.ρ B R
  hw : ∀ g, wordValue (w g) = g
  small : 2 * (S.card * B.card) ≤ X.tol
  few : 5 * B.card < Fintype.card V

namespace MarkCtx

variable {X : ClusterSystem V ↥S} {w : G → List ↥S} {R : ℕ} (C : MarkCtx X w R)

include C

theorem defect_le {g : G} (hg : Short R w g) :
    defect X.ρ (evalWord X.ρ (w g)) ≤ S.card * C.B.card :=
  defect_evalWord_le X.ρ C.loc w C.hw hg

theorem defect_le_tol {g : G} (hg : Short R w g) :
    defect X.ρ (evalWord X.ρ (w g)) ≤ X.tol := by
  have h1 := C.defect_le hg
  have h2 := C.small
  omega

theorem mark_mul {g g' : G} (hg : Short R w g) (hg' : Short R w g')
    (hgg' : Short R w (g * g')) :
    X.mark w (g * g') = X.mark w g * X.mark w g' := by
  classical
  have d1 := C.defect_le hg
  have d2 := C.defect_le hg'
  have hs := C.small
  have e1 := C.defect_le_tol hg
  have e2 := C.defect_le_tol hg'
  have e3 := C.defect_le_tol hgg'
  have dmul : defect X.ρ (evalWord X.ρ (w g) * evalWord X.ρ (w g')) ≤ X.tol := by
    have := SoficGroups.permutationCommutationDefect_mul_le X.ρ (evalWord X.ρ (w g))
      (evalWord X.ρ (w g'))
    unfold defect at *
    omega
  rw [X.mark_eq w e1, X.mark_eq w e2, X.mark_eq w e3, X.cls_mul _ _ e1 e2 dmul, X.cls_eq_iff]
  have hsub : (univ.filter fun x ↦ evalWord X.ρ (w (g * g')) x ≠
      (evalWord X.ρ (w g) * evalWord X.ρ (w g')) x) ⊆ C.B := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hxB
    apply hx.2
    rw [← evalWord_append]
    apply C.loc.rel _ _ _ _ _ x hxB
    · have := hgg'.2
      omega
    · rw [List.length_append]
      have := hg.2
      have := hg'.2
      omega
    · rw [wordValue_append, C.hw, C.hw, C.hw]
  rw [pdist_eq_card]
  have h1 := Finset.card_le_card hsub
  have h2 := C.few
  omega

theorem mark_one (h1 : Short R w (1 : G)) : X.mark w (1 : G) = 1 := by
  have h := C.mark_mul h1 h1 (by rw [one_mul]; exact h1)
  rw [one_mul] at h
  exact mul_left_cancel (a := X.mark w (1 : G)) (by rw [mul_one]; exact h.symm)

theorem mark_ne_one {g : G} (hg : Short R w g) (hne : g ≠ 1) : X.mark w g ≠ 1 := by
  classical
  have e1 := C.defect_le_tol hg
  rw [X.mark_eq w e1, ← X.cls_one]
  intro hEq
  rw [X.cls_eq_iff, pdist_eq_card] at hEq
  have hsub : (univ.filter fun x ↦ ¬ (evalWord X.ρ (w g) x ≠ (1 : Equiv.Perm V) x)) ⊆ C.B := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hxB
    apply hx.2
    have hlen : (w g).length ≤ R := by
      have := hg.2
      omega
    exact C.loc.sep (w g) hlen (by rw [C.hw]; exact hne) x hxB
  have h1 := Finset.card_le_card hsub
  have h2 := C.few
  have h3 : (univ.filter fun x ↦ evalWord X.ρ (w g) x ≠ (1 : Equiv.Perm V) x).card +
      (univ.filter fun x ↦ ¬ (evalWord X.ρ (w g) x ≠ (1 : Equiv.Perm V) x)).card =
        Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := univ)
      (fun x ↦ evalWord X.ρ (w g) x ≠ (1 : Equiv.Perm V) x)
  omega

/-- The mark of `g * c ^ n`. -/
theorem mark_mul_pow {g c : G} (hc : Short R w c) :
    ∀ n : ℕ, (∀ i ≤ n, Short R w (g * c ^ i)) →
      X.mark w (g * c ^ n) = X.mark w g * X.mark w c ^ n := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [pow_zero, mul_one, pow_zero, mul_one]
  | succ n ih =>
      intro hs
      have h1 := ih (fun i hi ↦ hs i (Nat.le_succ_of_le hi))
      have h2 : g * c ^ (n + 1) = g * c ^ n * c := by rw [pow_succ, mul_assoc]
      have h3 := C.mark_mul (hs n (Nat.le_succ n)) hc (by rw [← h2]; exact hs (n + 1) le_rfl)
      rw [h2, h3, h1, pow_succ, mul_assoc]

end MarkCtx

end HNS
