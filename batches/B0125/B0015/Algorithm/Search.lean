module

public import B0015.Algorithm.Machine
public import B0015.Transcript.Replay
public import B0015.Interface.Promise
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

theorem run_ask (F : Formula (Fin n)) (ys : List Word) :
    ask d F ys = ((run (answerPruner n d ys) ys.length).found).map fun e => queryCNF F e.1 e.2 := by
  rw [ask, run_found]
  rfl

theorem run_settle (F : Formula (Fin n)) (ys : List Word) (goal : ℕ) :
    settle d F ys = (run (answerPruner n d ys) goal).kept.find? (accepts F) := by
  rw [settle, run_kept]
  rfl

def query (G : CNF) (ys : List Word) : Option CNF :=
  ((run (answerPruner (varCount G) (depth (varCount G)) ys) ys.length).found).map
    fun e => queryCNF (formula G) e.1 e.2

def output (G : CNF) (ys : List Word) : Option Word :=
  ((run (answerPruner (varCount G) (depth (varCount G)) ys) ys.length).kept.find?
    (accepts (formula G))).map List.ofFn

noncomputable def calls : Polynomial ℕ := 16 * (Polynomial.X + 3) ^ 3

noncomputable def machine : Adaptive := ⟨calls, query, output⟩

theorem calls_eval (L : ℕ) : calls.eval L = 16 * (L + 3) ^ 3 := by
  simp [calls]

theorem machine_next (G : CNF) (ys : List Word) :
    machine.next G ys = ask (depth (varCount G)) (formula G) ys :=
  (run_ask (formula G) ys).symm

theorem machine_out (G : CNF) (ys : List Word) :
    machine.out G ys = (settle (depth (varCount G)) (formula G) ys).map List.ofFn := by
  rw [run_settle (formula G) ys ys.length]
  rfl

theorem fold_max_le {L : List ℕ} {a m : ℕ} (ha : a ≤ m) (h : ∀ x ∈ L, x ≤ m) :
    L.foldl max a ≤ m := by
  induction L generalizing a with
  | nil => exact ha
  | cons b L ih =>
    exact ih (max_le ha (h b (by simp))) fun x hx => h x (by simp [hx])

theorem le_encNats {L : List ℕ} {x : ℕ} (h : x ∈ L) : x + 1 ≤ (encNats L).length := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_singleton] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem varCount_le_enc (G : CNF) : varCount G ≤ (encCNF G).length := by
  unfold varCount
  apply fold_max_le (Nat.zero_le _)
  intro x hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  apply le_encNats
  have inner : l.1 ∈ serClause c :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, inner⟩)

theorem square_le (n : ℕ) : (2 ^ depth n) ^ 2 ≤ 4 * ((n + 3) * (n + 3)) := by
  have m := (depth_bounds n).2
  calc (2 ^ depth n) ^ 2 = 2 ^ depth n * 2 ^ depth n := by ring
    _ ≤ (2 * (n + 3)) * (2 * (n + 3)) := Nat.mul_le_mul m m
    _ = 4 * ((n + 3) * (n + 3)) := by ring

theorem count_le (F : Formula (Fin n)) (guess : CNF → Assignment) :
    (frontier (prune (d := depth n) F guess) n).2 ≤ 16 * (n + 3) ^ 3 := by
  calc (frontier (prune (d := depth n) F guess) n).2
      ≤ 4 * n * (2 ^ depth n) ^ 2 := (resources (depth n) F guess).2.1
    _ ≤ 4 * n * (4 * ((n + 3) * (n + 3))) := Nat.mul_le_mul_left _ (square_le n)
    _ = 16 * (n * ((n + 3) * (n + 3))) := by ring
    _ ≤ 16 * ((n + 3) * ((n + 3) * (n + 3))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 16 * (n + 3) ^ 3 := by ring

theorem size_le (n : ℕ) : size n (depth n) ≤ 16 * (n + 3) ^ 3 := by
  have sq := square_le n
  have m := (depth_bounds n).2
  have cube : 16 * (n + 3) ^ 3 = 16 * ((n + 3) * (n + 3) * (n + 3)) := by ring
  have big : (n + 3) * (n + 3) * 3 ≤ (n + 3) * (n + 3) * (n + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have lin : n + 3 ≤ (n + 3) * (n + 3) := Nat.le_mul_of_pos_left _ (by omega)
  unfold size
  rw [cube]
  generalize (n + 3) * (n + 3) * (n + 3) = y at *
  generalize (n + 3) * (n + 3) = x at *
  generalize (2 ^ depth n) ^ 2 = b at *
  generalize 2 ^ depth n = a at *
  omega

theorem grow {n L : ℕ} (le : n ≤ L) : 16 * (n + 3) ^ 3 ≤ 16 * (L + 3) ^ 3 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

theorem count_bound (G : CNF) (guess : CNF → Assignment) :
    (frontier (prune (d := depth (varCount G)) (formula G) guess) (varCount G)).2 ≤
      machine.calls.eval (encCNF G).length := by
  rw [show machine.calls = calls from rfl, calls_eval]
  exact (count_le (formula G) guess).trans (grow (varCount_le_enc G))

theorem size_bound (G : CNF) :
    size (varCount G) (depth (varCount G)) ≤ machine.calls.eval (encCNF G).length := by
  rw [show machine.calls = calls from rfl, calls_eval]
  exact (size_le _).trans (grow (varCount_le_enc G))

theorem transcript_eq (guess : CNF → Assignment) (G : CNF) :
    machine.transcript guess G = answers (depth (varCount G)) (formula G) guess :=
  replies_eventually machine G (machine_next G) (count_bound G guess)

theorem search_of_poly (poly : machine.Poly) : HalfRadiusSearch := by
  refine ⟨machine, poly, fun guess ok G ⟨_, ex⟩ => ?_⟩
  rw [transcript_eq guess G]
  have iff := recover_sat ex ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [machine_next]
    exact ask_answers
  · intro y hy
    rw [answers_size hy]
    exact size_bound G
  · intro sat
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iff.mpr sat)
    refine ⟨List.ofFn x, ?_, recover_holds hx⟩
    rw [machine_out, settle_answers, hx]
    rfl
  · intro unsat
    have none : recover (depth (varCount G)) (formula G) guess = none := by
      cases h : recover (depth (varCount G)) (formula G) guess with
      | none => rfl
      | some x => exact absurd (iff.mp (by rw [h]; rfl)) unsat
    rw [machine_out, settle_answers, none]
    rfl

end B0015.Search
