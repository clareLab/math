module

public import B0196.Planar.Words
public import B0196.Pictures.Labels
public import B0190.Pictures.BaseChange

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

namespace Planar

noncomputable section

variable {G : Letter → Type*} [∀ s, Group (G s)]

theorem nonempty_sides :
    ∀ r, wreathLetterPresentation.lhs r ≠ [] ∧ wreathLetterPresentation.rhs r ≠ []
  | .inner e => e.elim
  | .left => ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  | .right => ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

theorem leftStep_source (n : ℕ) :
    [] ++ wreathLetterPresentation.input (.left, true) ++ (List.replicate n .y ++ [.z]) =
      word n := rfl

theorem leftStep_target (n : ℕ) :
    [] ++ wreathLetterPresentation.output (.left, true) ++ (List.replicate n .y ++ [.z]) =
      word (n + 1) := rfl

variable (G) in
abbrev leftStep (n : ℕ) : Diagram wreathLetterPresentation G (word n) (word (n + 1)) :=
  recast (elementary [] (List.replicate n .y ++ [.z]) wreathLetterPresentation G (.left, true))
    (leftStep_source n) (leftStep_target n)

variable (G) in
def reverseElementary (x y : List Letter) (r : wreathLetterPresentation.Name) :
    Diagram wreathLetterPresentation G (x ++ wreathLetterPresentation.output (r, true) ++ y)
      (x ++ wreathLetterPresentation.input (r, true) ++ y) :=
  elementary x y wreathLetterPresentation G (r, false)

variable (G) in
abbrev leftStepInv (n : ℕ) : Diagram wreathLetterPresentation G (word (n + 1)) (word n) :=
  recast (reverseElementary G [] (List.replicate n .y ++ [.z]) .left)
    (leftStep_target n) (leftStep_source n)

theorem rightStep_source (n : ℕ) :
    (.x :: List.replicate n .y) ++ wreathLetterPresentation.input (.right, true) ++ [] =
      word n := by
  simp [Presentation.input, wreathLetterPresentation, wreathPresentation, word]

theorem rightStep_target (n : ℕ) :
    (.x :: List.replicate n .y) ++ wreathLetterPresentation.output (.right, true) ++ [] =
      word (n + 1) := by
  simp [Presentation.output, wreathLetterPresentation, wreathPresentation, word,
    List.replicate_succ']

theorem leftStepInv_target (n : ℕ) :
    [] ++ wreathLetterPresentation.output (.left, false) ++ (List.replicate n .y ++ [.z]) =
      word n := rfl

theorem rightStepInv_target (n : ℕ) :
    (.x :: List.replicate n .y) ++ wreathLetterPresentation.output (.right, false) ++ [] =
      word n :=
  rightStep_source n

variable (G) in
abbrev rightStep (n : ℕ) : Diagram wreathLetterPresentation G (word n) (word (n + 1)) :=
  recast (elementary (.x :: List.replicate n .y) [] wreathLetterPresentation G (.right, true))
    (rightStep_source n) (rightStep_target n)

variable (G) in
abbrev rightStepInv (n : ℕ) : Diagram wreathLetterPresentation G (word (n + 1)) (word n) :=
  recast (reverseElementary G (.x :: List.replicate n .y) [] .right)
    (rightStep_target n) (rightStep_source n)

theorem incidence_elementary_cell (x y : List Letter) (q : wreathLetterPresentation.Name × Bool)
    (u v : Fin (elementary x y wreathLetterPresentation G q).cells → Colours G)
    (s t : Colours G) (h : (elementary x y wreathLetterPresentation G q).Incidence u v s t)
    (j : Fin (elementary x y wreathLetterPresentation G q).cells) :
    (∀ i < x.length, s i = t i) ∧
    (∀ i < (wreathLetterPresentation.input q).length, s (x.length + i) = v j i) ∧
    (∀ i < (wreathLetterPresentation.output q).length, u j i = t (x.length + i)) ∧
    (∀ i < y.length, s (x.length + (wreathLetterPresentation.input q).length + i) =
      t (x.length + (wreathLetterPresentation.output q).length + i)) := by
  have he : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  exact incidence_elementary wreathLetterPresentation G x y q h

theorem elementary_comp_reverse (x y : List Letter) (r : wreathLetterPresentation.Name) :
    ((elementary x y wreathLetterPresentation G (r, true)).comp
      (reverseElementary G x y r)).Reduces
        (identity wreathLetterPresentation G
          (x ++ wreathLetterPresentation.input (r, true) ++ y)) :=
  .delete (elementary_cancellation wreathLetterPresentation G x y (r, true) (r, false) rfl rfl rfl
    (reverseElementary G x y r) rfl (fun _ => rfl) (incidence_elementary_cell x y _))

theorem elementary_reverse_comp (x y : List Letter) (r : wreathLetterPresentation.Name) :
    ((reverseElementary G x y r).comp
      (elementary x y wreathLetterPresentation G (r, true))).Reduces
        (identity wreathLetterPresentation G
          (x ++ wreathLetterPresentation.output (r, true) ++ y)) :=
  .delete (elementary_cancellation wreathLetterPresentation G x y (r, false) (r, true) rfl rfl rfl
    (elementary x y wreathLetterPresentation G (r, true)) rfl (fun _ => rfl)
    (incidence_elementary_cell x y _))

theorem recast_identity {a a' : List Letter} (h : a = a') :
    recast (identity wreathLetterPresentation G a) h h =
      identity wreathLetterPresentation G a' := by
  subst h
  rfl

theorem leftStep_comp_inv (n : ℕ) :
    ((leftStep G n).comp (leftStepInv G n)).Reduces (identity _ G (word n)) := by
  have h := Reduces.recast
    (elementary_comp_reverse (G := G) [] (List.replicate n .y ++ [.z]) .left)
    (leftStep_source n) (leftStep_source n)
  rw [recast_identity, ← recast_comp _ _ _ (leftStep_target n) _] at h
  exact h

theorem leftStepInv_comp (n : ℕ) :
    ((leftStepInv G n).comp (leftStep G n)).Reduces (identity _ G (word (n + 1))) := by
  have h := Reduces.recast
    (elementary_reverse_comp (G := G) [] (List.replicate n .y ++ [.z]) .left)
    (leftStep_target n) (leftStep_target n)
  rw [recast_identity, ← recast_comp _ _ _ (leftStep_source n) _] at h
  exact h

theorem rightStep_comp_inv (n : ℕ) :
    ((rightStep G n).comp (rightStepInv G n)).Reduces (identity _ G (word n)) := by
  have h := Reduces.recast
    (elementary_comp_reverse (G := G) (.x :: List.replicate n .y) [] .right)
    (rightStep_source n) (rightStep_source n)
  rw [recast_identity, ← recast_comp _ _ _ (rightStep_target n) _] at h
  exact h

theorem rightStepInv_comp (n : ℕ) :
    ((rightStepInv G n).comp (rightStep G n)).Reduces (identity _ G (word (n + 1))) := by
  have h := Reduces.recast
    (elementary_reverse_comp (G := G) (.x :: List.replicate n .y) [] .right)
    (rightStep_target n) (rightStep_target n)
  rw [recast_identity, ← recast_comp _ _ _ (rightStep_source n) _] at h
  exact h

theorem readable_elementary (x y : List Letter) (r : wreathLetterPresentation.Name × Bool)
    {a b : List Letter} (h : x ++ wreathLetterPresentation.input r ++ y = a)
    (h' : x ++ wreathLetterPresentation.output r ++ y = b) :
    (recast (elementary x y wreathLetterPresentation G r) h h').Readable .planar :=
  Readable.recast (Readable.elementary _ (isElementary_elementary x y _ G r)) h h'

theorem readable_leftStep (n : ℕ) : (leftStep G n).Readable .planar := readable_elementary _ _ _ _ _

theorem readable_leftStepInv (n : ℕ) : (leftStepInv G n).Readable .planar :=
  readable_elementary _ _ _ _ _

theorem readable_rightStep (n : ℕ) : (rightStep G n).Readable .planar :=
  readable_elementary _ _ _ _ _

theorem readable_rightStepInv (n : ℕ) : (rightStepInv G n).Readable .planar :=
  readable_elementary _ _ _ _ _

variable (G) in
def path : (n : ℕ) → Diagram wreathLetterPresentation G (word 0) (word n)
  | 0 => identity _ G (word 0)
  | n + 1 => (path n).comp (leftStep G n)

variable (G) in
def pathInv : (n : ℕ) → Diagram wreathLetterPresentation G (word n) (word 0)
  | 0 => identity _ G (word 0)
  | n + 1 => (leftStepInv G n).comp (pathInv n)

theorem path_comp_pathInv (n : ℕ) :
    ((path G n).comp (pathInv G n)).Reduces (identity _ G (word 0)) := by
  induction n with
  | zero => exact .iso (identity_comp _)
  | succ n ih => exact (reduces_four (leftStep_comp_inv n)).trans ih

theorem pathInv_comp_path (n : ℕ) :
    ((pathInv G n).comp (path G n)).Reduces (identity _ G (word n)) := by
  induction n with
  | zero => exact .iso (identity_comp _)
  | succ n ih => exact (reduces_four ih).trans (leftStepInv_comp n)

theorem readable_identity (a : List Letter) :
    (identity wreathLetterPresentation G a).Readable .planar :=
  readable_straight G a 1

theorem readable_path (n : ℕ) : (path G n).Readable .planar := by
  induction n with
  | zero => exact readable_identity _
  | succ n ih => exact ih.comp (readable_leftStep n)

theorem readable_pathInv (n : ℕ) : (pathInv G n).Readable .planar := by
  induction n with
  | zero => exact readable_identity _
  | succ n ih => exact (readable_leftStepInv n).comp ih

def loop {m n : ℕ} (Δ : Diagram wreathLetterPresentation G (word m) (word n)) :
    DiagramGroup wreathLetterPresentation G (word 0) :=
  PresentedGroup.of (((path G m).comp Δ).comp (pathInv G n))

theorem loop_reduces {m n : ℕ} {Δ Δ' : Diagram wreathLetterPresentation G (word m) (word n)}
    (h : Δ.Reduces Δ') : loop Δ = loop Δ' :=
  ((h.comp_left _).comp_right _).of_eq nonempty_sides

theorem loop_equivalent {m n : ℕ} {Δ Δ' : Diagram wreathLetterPresentation G (word m) (word n)}
    (h : Δ.Equivalent Δ') : loop Δ = loop Δ' :=
  loop_reduces (.iso h)

theorem loop_comp {l m n : ℕ} (Δ : Diagram wreathLetterPresentation G (word l) (word m))
    (Δ' : Diagram wreathLetterPresentation G (word m) (word n)) :
    loop (Δ.comp Δ') = loop Δ * loop Δ' := by
  unfold loop
  rw [(isComposite_comp _ _).of_mul]
  symm
  apply Reduces.of_eq _ nonempty_sides
  refine Reduces.trans (.iso ((Equivalent.refl _).comp (comp_assoc _ _ _))) ?_
  refine (reduces_four (pathInv_comp_path m)).trans ?_
  exact .iso ((comp_assoc _ _ _).symm.trans ((comp_assoc _ _ _).comp (.refl _)))

theorem loop_identity (n : ℕ) : loop (identity wreathLetterPresentation G (word n)) = 1 := by
  unfold loop
  rw [← of_identity]
  exact Reduces.of_eq (.trans (.iso ((comp_identity _).comp (.refl _))) (path_comp_pathInv n))
    nonempty_sides

theorem loop_zero (Λ : Diagram wreathLetterPresentation G (word 0) (word 0)) :
    loop Λ = PresentedGroup.of Λ :=
  Reduces.of_eq (.iso ((identity_comp _).comp (.refl _) |>.trans (comp_identity _)))
    nonempty_sides

theorem loop_leftStep (n : ℕ) : loop (leftStep G n) = 1 := by
  change PresentedGroup.of ((path G (n + 1)).comp (pathInv G (n + 1))) = _
  rw [← of_identity]
  exact Reduces.of_eq (path_comp_pathInv _) nonempty_sides

theorem loop_leftStepInv (n : ℕ) : loop (leftStepInv G n) = 1 := by
  have h := loop_comp (leftStep G n) (leftStepInv G n)
  rw [loop_reduces (leftStep_comp_inv n), loop_identity, loop_leftStep, one_mul] at h
  exact h.symm

theorem loop_rightStepInv (n : ℕ) : loop (rightStepInv G n) = (loop (rightStep G n))⁻¹ := by
  have h := loop_comp (rightStep G n) (rightStepInv G n)
  rw [loop_reduces (rightStep_comp_inv n), loop_identity] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem incidence_leftStep (n : ℕ) (u v : Fin (leftStep G n).cells → Colours G)
    (X Y : Colours G) :
    (leftStep G n).Incidence u v X Y ↔
      X 0 = v ⟨0, Nat.one_pos⟩ 0 ∧ u ⟨0, Nat.one_pos⟩ 0 = Y 0 ∧ u ⟨0, Nat.one_pos⟩ 1 = Y 1 ∧
        ∀ i < n + 1, X (i + 1) = Y (i + 2) := by
  have key := incidence_recast_elementary (P := wreathLetterPresentation) (G := G) []
    (List.replicate n .y ++ [.z]) (.left, true)
    (leftStep_source n) (leftStep_target n)
  refine (key u v X Y).trans ?_
  have h1 : (wreathLetterPresentation.input (.left, true)).length = 1 := rfl
  have h2 : (wreathLetterPresentation.output (.left, true)).length = 2 := rfl
  simp only [h1, h2, List.length_nil, List.length_append, List.length_replicate,
    List.length_singleton, zero_add, Nat.not_lt_zero, false_implies, implies_true, true_and]
  constructor
  · rintro ⟨k2, k3, k4⟩
    refine ⟨k2 0 (by omega), k3 0 (by omega), k3 1 (by omega), fun i hi => ?_⟩
    have := k4 i hi
    rwa [Nat.add_comm 1 i, Nat.add_comm 2 i] at this
  · rintro ⟨k2, k3a, k3b, k4⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact k2
    · interval_cases i
      · exact k3a
      · exact k3b
    · rw [Nat.add_comm 1 i, Nat.add_comm 2 i]
      exact k4 i hi

theorem incidence_rightStep (n : ℕ) (u v : Fin (rightStep G n).cells → Colours G)
    (X Y : Colours G) :
    (rightStep G n).Incidence u v X Y ↔
      (∀ i < n + 1, X i = Y i) ∧ X (n + 1) = v ⟨0, Nat.one_pos⟩ 0 ∧
        u ⟨0, Nat.one_pos⟩ 0 = Y (n + 1) ∧ u ⟨0, Nat.one_pos⟩ 1 = Y (n + 2) := by
  have key := incidence_recast_elementary (P := wreathLetterPresentation) (G := G)
    (.x :: List.replicate n .y) [] (.right, true)
    (rightStep_source n) (rightStep_target n)
  refine (key u v X Y).trans ?_
  have h1 : (wreathLetterPresentation.input (.right, true)).length = 1 := rfl
  have h2 : (wreathLetterPresentation.output (.right, true)).length = 2 := rfl
  simp only [h1, h2, List.length_nil, List.length_cons, List.length_replicate,
    Nat.not_lt_zero, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨k1, k2, k3⟩
    exact ⟨k1, k2 0 (by omega), k3 0 (by omega), k3 1 (by omega)⟩
  · rintro ⟨k1, k2, k3a, k3b⟩
    refine ⟨k1, fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact k2
    · interval_cases i
      · exact k3a
      · exact k3b

theorem leftStep_comp_rightStep (n : ℕ) :
    ((leftStep G n).comp (rightStep G (n + 1))).Equivalent
      ((rightStep G n).comp (leftStep G (n + 1))) := by
  refine ⟨Fin.revPerm, ?_, ?_⟩
  · rintro ⟨_ | _ | k, h⟩
    · rfl
    · rfl
    · exact absurd h (by change ¬ k + 2 < 1 + 1; omega)
  intro u v X Z
  rw [incidence_comp, incidence_comp]
  simp only [incidence_leftStep, incidence_rightStep]
  constructor
  · rintro ⟨Y, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩
    refine ⟨fun i => if i < 2 then Z i else X (i - 1), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (a1 0 (by omega)).trans b1
    · exact b2.trans (ite_eq_left (by omega : 0 < 2)).symm
    · exact b3.trans (ite_eq_left (by omega : 1 < 2)).symm
    · intro i _
      exact (ite_eq_right (by omega : ¬ (i + 2 < 2))).symm
    · intro i hi
      by_cases h : i < 2
      · exact ite_eq_left h
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        exact (ite_eq_right h).trans ((a1 (j + 1) (by omega)).trans (b4 j (by omega)))
    · exact (ite_eq_right (by omega : ¬ (n + 1 + 1 < 2))).trans a2
    · exact a3.trans (b4 n (by omega))
    · exact a4.trans (b4 (n + 1) (by omega))
  · rintro ⟨Y, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩
    refine ⟨fun i => if i < n + 1 then X i else Z (i + 1), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      exact (ite_eq_left hi).symm
    · exact (c4 n (by omega)).trans d2
    · exact d3.trans (ite_eq_right (by omega : ¬ (n + 1 < n + 1))).symm
    · exact d4.trans (ite_eq_right (by omega : ¬ (n + 2 < n + 1))).symm
    · exact (ite_eq_left (by omega : 0 < n + 1)).trans c1
    · exact c2.trans (d1 0 (by omega))
    · exact c3.trans (d1 1 (by omega))
    · intro i hi
      by_cases h : i + 1 < n + 1
      · exact (ite_eq_left h).trans ((c4 i (by omega)).trans (d1 (i + 2) (by omega)))
      · exact ite_eq_right h

theorem loop_rightStep_succ (n : ℕ) : loop (rightStep G (n + 1)) = loop (rightStep G n) := by
  have h := loop_equivalent (leftStep_comp_rightStep (G := G) n)
  rw [loop_comp, loop_comp, loop_leftStep, loop_leftStep, one_mul, mul_one] at h
  exact h

theorem loop_rightStep (n : ℕ) : loop (rightStep G n) = loop (rightStep G 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (loop_rightStep_succ n).trans ih

theorem loop_mem {m n : ℕ} {Δ : Diagram wreathLetterPresentation G (word m) (word n)}
    (h : Δ.Readable .planar) :
    loop Δ ∈ pictureProduct wreathLetterPresentation G .planar (word 0) :=
  Subgroup.subset_closure ⟨_, ((readable_path m).comp h).comp (readable_pathInv n), rfl⟩

end

end Planar

end B0196
