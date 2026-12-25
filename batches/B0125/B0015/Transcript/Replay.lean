module

public import B0015.Transcript.Trace
public import B0015.Pruning.Recovery
public import B0015.Interface.Reply

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

def answerPruner (n d : ℕ) (ys : List Word) : ℕ → Pruner n d :=
  fun j _ _ => lowTag (readAux n d (wordBit (ys.getD j [])))

def replay (n d : ℕ) (ys : List Word) : Trace n d := trace (answerPruner n d ys) n

def events (d : ℕ) (F : Formula (Fin n)) (guess : CNF → Assignment) : List (Event n d) :=
  (trace (fun _ => prune F guess) n).2

def answers (d : ℕ) (F : Formula (Fin n)) (guess : CNF → Assignment) : List Word :=
  (events d F guess).map fun e => reply guess (queryCNF F e.1 e.2)

def ask (d : ℕ) (F : Formula (Fin n)) (ys : List Word) : Option CNF :=
  ((replay n d ys).2[ys.length]?).map fun e => queryCNF F e.1 e.2

def settle (d : ℕ) (F : Formula (Fin n)) (ys : List Word) : Option (Vec n) :=
  (replay n d ys).1.find? (accepts F)

def Faithful (d : ℕ) (F : Formula (Fin n)) (guess : CNF → Assignment) (ys : List Word)
    (m : ℕ) : Prop :=
  ∀ j < m, ∀ e, (events d F guess)[j]? = some e →
    ys[j]? = some (reply guess (queryCNF F e.1 e.2))

variable {F : Formula (Fin n)} {guess : CNF → Assignment} {ys : List Word} {m : ℕ}

theorem events_length :
    (events d F guess).length = (frontier (prune (d := d) F guess) n).2 :=
  trace_length _ n

theorem answers_length :
    (answers d F guess).length = (frontier (prune (d := d) F guess) n).2 := by
  rw [answers, List.length_map, events_length]

theorem answers_get (j : ℕ) :
    (answers d F guess)[j]? =
      ((events d F guess)[j]?).map fun e => reply guess (queryCNF F e.1 e.2) := by
  rw [answers, List.getElem?_map]

theorem answers_size {y : Word} (hy : y ∈ answers d F guess) : y.length = size n d := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
  exact reply_queryCNF_length guess F e.1 e.2

theorem replay_bound (ys : List Word) :
    (replay n d ys).1.length < width d ∧ (replay n d ys).2.length ≤ n * (2 * width d) :=
  trace_bound _ n

theorem Faithful.mono {m' : ℕ} (h : Faithful d F guess ys m) (le : m' ≤ m) :
    Faithful d F guess ys m' :=
  fun j hj e he => h j (by omega) e he

theorem faithful_take (m : ℕ) : Faithful d F guess ((answers d F guess).take m) m := by
  intro j hj e he
  rw [List.getElem?_take_of_lt hj, answers_get, he]
  rfl

theorem faithful_answers (m : ℕ) : Faithful d F guess (answers d F guess) m := by
  intro j _ e he
  rw [answers_get, he]
  rfl

theorem replay_sync (h : Faithful d F guess ys m) :
    Sync m (replay n d ys) (trace (fun _ => prune (d := d) F guess) n) := by
  unfold replay
  apply trace_sync
  intro j hj e he
  have got := h j hj e he
  simp only [answerPruner, List.getD_eq_getElem?_getD, got, Option.getD_some]
  exact (prune_reply guess F e.1 e.2).symm

theorem replay_eq (h : Faithful d F guess ys m) (le : (events d F guess).length ≤ m) :
    replay n d ys = trace (fun _ => prune (d := d) F guess) n :=
  (replay_sync h).eq le

theorem replay_get (h : Faithful d F guess ys m) :
    (replay n d ys).2[m]? = (events d F guess)[m]? :=
  (replay_sync h).get

theorem replay_long (h : Faithful d F guess ys m) (lt : m < (events d F guess).length) :
    m < (replay n d ys).2.length :=
  (replay_sync h).long lt

theorem replay_toState (h : Faithful d F guess ys m) (le : (events d F guess).length ≤ m) :
    toState (replay n d ys) = frontier (prune (d := d) F guess) n := by
  rw [replay_eq h le, toState_trace]

theorem ask_faithful (h : Faithful d F guess ys ys.length) :
    ask d F ys = ((events d F guess)[ys.length]?).map fun e => queryCNF F e.1 e.2 := by
  rw [ask, replay_get h]

theorem settle_faithful (h : Faithful d F guess ys m) (le : (events d F guess).length ≤ m) :
    settle d F ys = recover d F guess := by
  rw [settle, replay_eq h le, trace_fst]
  rfl

theorem ask_answers : ask d F (answers d F guess) = none := by
  have len : (answers d F guess).length = (events d F guess).length := by
    rw [answers, List.length_map]
  rw [ask_faithful (faithful_answers _), len, List.getElem?_eq_none (Nat.le_refl _)]
  rfl

theorem settle_answers : settle d F (answers d F guess) = recover d F guess := by
  exact settle_faithful (faithful_answers (events d F guess).length) (Nat.le_refl _)

theorem ask_take {k : ℕ} (lt : k < (events d F guess).length) :
    ∃ e, (events d F guess)[k]? = some e ∧
      ask d F ((answers d F guess).take k) = some (queryCNF F e.1 e.2) ∧
      (answers d F guess).take (k+1) =
        (answers d F guess).take k ++ [reply guess (queryCNF F e.1 e.2)] := by
  obtain ⟨e, he⟩ : ∃ e, (events d F guess)[k]? = some e :=
    ⟨_, List.getElem?_eq_getElem lt⟩
  have len : ((answers d F guess).take k).length = k := by
    rw [List.length_take, answers, List.length_map]
    omega
  refine ⟨e, he, ?_, ?_⟩
  · rw [ask_faithful ((faithful_take k).mono (Nat.le_of_eq len)), len, he]
    rfl
  · rw [List.take_add_one, answers_get, he]
    rfl

theorem replies_answers (M : Adaptive) (G : CNF)
    (next : ∀ ys, M.next G ys = ask d F ys) (k : ℕ) :
    M.replies guess G k = (answers d F guess).take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Adaptive.replies, ih, next]
    by_cases lt : k < (events d F guess).length
    · obtain ⟨e, _, hq, hs⟩ := ask_take (F := F) (guess := guess) lt
      rw [hq, hs]
      rfl
    · have short : (answers d F guess).length ≤ k := by
        rw [answers, List.length_map]
        omega
      rw [List.take_of_length_le short, List.take_of_length_le (Nat.le_succ_of_le short),
        ask_answers]
      rfl

theorem replies_eventually (M : Adaptive) (G : CNF)
    (next : ∀ ys, M.next G ys = ask d F ys) {k : ℕ}
    (enough : (frontier (prune (d := d) F guess) n).2 ≤ k) :
    M.replies guess G k = answers d F guess := by
  have short : (answers d F guess).length ≤ k := by
    rw [answers_length]
    exact enough
  rw [replies_answers M G next k, List.take_of_length_le short]

end B0015.Search
