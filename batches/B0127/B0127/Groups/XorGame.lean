module

public import B0127.Halting.GameSystem
public import B0127.Groups.ParitySystem
public import MIPRE.Foundations.GameDescription

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements HaltingGameValue

def ansBit (a i : ℕ) : Bool := decide (a / 2 ^ i % 2 = 1)

theorem ansBit_zero_zero : ansBit 0 0 = false := by decide

theorem ansBit_one_zero : ansBit 1 0 = true := by decide

def validAns (m : ℕ) (T : List (ℕ × ℕ × ℕ × Bool)) (x a : ℕ) : Bool :=
  if x < m then decide (a < 2)
  else if x - m < T.length then
    decide ((ansBit a 0 ^^ ansBit a 1 ^^ ansBit a 2) = (T.getI (x - m)).2.2.2)
  else decide (a = 0)

def matchAns (t : ℕ × ℕ × ℕ × Bool) (y a b : ℕ) : Bool :=
  decide ((y = t.1 → ansBit a 0 = ansBit b 0) ∧ (y = t.2.1 → ansBit a 1 = ansBit b 0) ∧
    (y = t.2.2.1 → ansBit a 2 = ansBit b 0))

def consistentAns (m : ℕ) (T : List (ℕ × ℕ × ℕ × Bool)) (x y a b : ℕ) : Bool :=
  if m ≤ x ∧ x - m < T.length ∧ y < m then matchAns (T.getI (x - m)) y a b
  else if m ≤ y ∧ y - m < T.length ∧ x < m then matchAns (T.getI (y - m)) x b a
  else true

def accAns (m : ℕ) (T : List (ℕ × ℕ × ℕ × Bool)) (x y a b : ℕ) : Bool :=
  validAns m T x a && validAns m T y b && consistentAns m T x y a b

def xorGame (m : ℕ) (T : List (ℕ × ℕ × ℕ × Bool)) : GameData where
  nX := m + T.length
  nA := 7
  w := (List.range (m + T.length + 1)).flatMap fun x =>
    (List.range (m + T.length + 1)).map fun y => (x, y, 1)
  acc := (List.range (m + T.length + 1)).flatMap fun x =>
    (List.range (m + T.length + 1)).flatMap fun y => (List.range 8).flatMap fun a =>
      (List.range 8).flatMap fun b => if accAns m T x y a b = true then [(x, y, a, b)] else []

variable {m : ℕ} {T : List (ℕ × ℕ × ℕ × Bool)}

theorem one_le_questionWeight (x y : Fin ((xorGame m T).nX + 1)) :
    1 ≤ (xorGame m T).questionWeight x y := by
  unfold GameData.questionWeight
  refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨(x.val, y.val, 1),
    List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩)
  exact List.mem_flatMap.mpr ⟨x.val, List.mem_range.mpr x.2,
    List.mem_map.mpr ⟨y.val, List.mem_range.mpr y.2, rfl⟩⟩

theorem xorGame_mu_pos (x y : Fin ((xorGame m T).nX + 1)) :
    0 < (xorGame m T).syncGame.μ x y := by
  have hq := one_le_questionWeight (m := m) (T := T) x y
  have hle : (xorGame m T).questionWeight x y ≤ (xorGame m T).totalWeight := by
    unfold GameData.totalWeight
    exact (Finset.single_le_sum (f := fun y' : Fin ((xorGame m T).nX + 1) =>
      (xorGame m T).questionWeight x y') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y)).trans (Finset.single_le_sum
        (f := fun x' : Fin ((xorGame m T).nX + 1) =>
          ∑ y' : Fin ((xorGame m T).nX + 1), (xorGame m T).questionWeight x' y')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
  have ht : ¬ (xorGame m T).totalWeight = 0 := by omega
  show 0 < (if (xorGame m T).totalWeight = 0 then (if x = 0 ∧ y = 0 then (1 : ℝ) else 0)
    else ((xorGame m T).questionWeight x.val y.val : ℝ) / ((xorGame m T).totalWeight : ℝ))
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

theorem xorGame_D_eq_false {x y : Fin ((xorGame m T).nX + 1)}
    {a b : Fin ((xorGame m T).nA + 1)} (h : (xorGame m T).syncGame.D x y a b = false) :
    (x = y ∧ a ≠ b) ∨ accAns m T x y a b = false := by
  change (if x = y ∧ a ≠ b then false
    else decide ((x.val, y.val, a.val, b.val) ∈ (xorGame m T).acc)) = false at h
  by_cases hxy : x = y ∧ a ≠ b
  · exact Or.inl hxy
  · right
    rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)] at h
    by_contra hacc
    have hacc' : accAns m T x y a b = true := by simpa using hacc
    have hmem : (x.val, y.val, a.val, b.val) ∈ (xorGame m T).acc :=
      List.mem_flatMap.mpr ⟨x, List.mem_range.mpr x.2, List.mem_flatMap.mpr ⟨y,
        List.mem_range.mpr y.2, List.mem_flatMap.mpr ⟨a, List.mem_range.mpr a.2,
          List.mem_flatMap.mpr ⟨b, List.mem_range.mpr b.2, by simp [hacc']⟩⟩⟩⟩
    simp [hmem] at h

theorem xorGame_D_of_accAns {x y : Fin ((xorGame m T).nX + 1)}
    {a b : Fin ((xorGame m T).nA + 1)} (h : accAns m T x y a b = false) :
    (xorGame m T).syncGame.D x y a b = false := by
  change (if x = y ∧ a ≠ b then false
    else decide ((x.val, y.val, a.val, b.val) ∈ (xorGame m T).acc)) = false
  by_cases hxy : x = y ∧ a ≠ b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy), decide_eq_false_iff_not]
    intro hmem
    simp only [xorGame, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
      List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, _, _, _, _, _, hb, rfl, rfl, rfl, rfl⟩ := hmem
    rw [h] at hb
    exact Bool.false_ne_true hb

theorem validAns_letter {x : ℕ} (hx : x < m) (a : ℕ) : validAns m T x a = decide (a < 2) := by
  simp [validAns, hx]

theorem validAns_triple {γ : ℕ} (hγ : γ < T.length) (a : ℕ) :
    validAns m T (m + γ) a =
      decide ((ansBit a 0 ^^ ansBit a 1 ^^ ansBit a 2) = (T.getI γ).2.2.2) := by
  simp [validAns, hγ]

theorem consistentAns_triple {γ u : ℕ} (hγ : γ < T.length) (hu : u < m) (a b : ℕ) :
    consistentAns m T (m + γ) u a b = matchAns (T.getI γ) u a b := by
  simp [consistentAns, hγ, hu]

theorem matchAns_eq_false (t : ℕ × ℕ × ℕ × Bool) {u a b : ℕ} (i : Fin 3)
    (hu : u = ![t.1, t.2.1, t.2.2.1] i) (hb : ansBit a i ≠ ansBit b 0) :
    matchAns t u a b = false := by
  apply decide_eq_false
  intro hP
  fin_cases i
  · exact hb (hP.1 hu)
  · exact hb (hP.2.1 hu)
  · exact hb (hP.2.2 hu)

end B0127.Groups
