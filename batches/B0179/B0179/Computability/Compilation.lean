module

public import B0179.Computability.Counter

@[expose] public section

namespace B0179.Loop

open Function

def width : Loop → ℕ
  | skip => 0
  | clear i | inc i => i + 1
  | copy i j => max i j + 1
  | seq p q => max p.width q.width
  | repeatOn i p => max (i + 1) p.width

theorem run_update (p : Loop) (s : Store) {b : ℕ} (h : p.width ≤ b) (x : ℕ) :
    p.run (update s b x) = update (p.run s) b x := by
  induction p generalizing s with
  | skip => rfl
  | clear i =>
    simp only [width] at h
    exact update_comm (by omega : b ≠ i) _ _ _
  | inc i =>
    simp only [width] at h
    rw [run, run, update_of_ne (by omega : i ≠ b)]
    exact update_comm (by omega : b ≠ i) _ _ _
  | copy i j =>
    simp only [width] at h
    rw [run, run, update_of_ne (by omega : j ≠ b)]
    exact update_comm (by omega : b ≠ i) _ _ _
  | seq p q ih ik =>
    simp only [width, max_le_iff] at h
    simp only [run, ih _ h.1, ik _ h.2]
  | repeatOn i p ih =>
    simp only [width, max_le_iff] at h
    rw [run, run, update_of_ne (by omega : i ≠ b)]
    generalize s i = n
    induction n with
    | zero => rfl
    | succ n hn => rw [iterate_succ_apply', iterate_succ_apply', hn, ih _ h.2]

theorem AgreesBelow.update {b i n : ℕ} {s t : Store} (h : AgreesBelow b s t) :
    AgreesBelow b (update s i n) (update t i n) := by
  intro j hj
  by_cases he : j = i
  · simp [he]
  · simp [he, h j hj]

def Simulates (b : ℕ) (p : Loop) (q : Counter) : Prop :=
  ∀ s t : Store, AgreesBelow b s t → ∃ u, q.OutputFree t u ∧ AgreesBelow b (p.run s) u

theorem simulate_countdown {p : Loop} {q : Counter} {b : ℕ} (hb : p.width ≤ b)
    (hq : Simulates (b + 1) p q) (n : ℕ) (s t : Store) (h : AgreesBelow b s t) (ht : t b = n) :
    ∃ u, (Counter.loop b q).OutputFree t u ∧ AgreesBelow b (p.run^[n] s) u := by
  induction n generalizing s t with
  | zero => exact ⟨t, fun _ => .stop ht, h⟩
  | succ n ih =>
    have he : AgreesBelow (b + 1) (update s b n) (update t b (t b - 1)) := by
      intro j hj
      by_cases hj' : j = b
      · simp [hj', ht]
      · simp [hj', h j (by omega)]
    obtain ⟨u, hu, hu'⟩ := hq _ _ he
    rw [run_update p s hb] at hu'
    have h₁ : AgreesBelow b (p.run s) u := fun j hj => by
      simpa only [update_of_ne hj.ne] using hu' j (by omega)
    have h₂ : u b = n := by simpa using hu' b (by omega)
    obtain ⟨v, hv, hv'⟩ := ih _ _ h₁ h₂
    rw [iterate_succ_apply]
    exact ⟨v, fun x => .step (by omega) (hu x) (hv x), hv'⟩

theorem compile (p : Loop) {b : ℕ} (hb : p.width ≤ b) : ∃ q, Simulates b p q := by
  induction p generalizing b with
  | skip => exact ⟨.skip, fun _ t h => ⟨t, fun _ => .skip .., h⟩⟩
  | clear i =>
    exact ⟨.loop i .skip, fun _ t h => ⟨_, Counter.clear t i, h.update⟩⟩
  | inc i =>
    simp only [width] at hb
    refine ⟨.inc i, fun s t h => ⟨_, fun x => .inc i t x, ?_⟩⟩
    rw [run, h i hb]
    exact h.update
  | copy i j =>
    simp only [width] at hb
    obtain ⟨q, hq⟩ := Counter.copy (by omega : i < b) (by omega : j < b)
    refine ⟨q, fun s t h => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hq t
    rw [h j (by omega)] at hu'
    exact ⟨u, hu, h.update.trans hu' le_rfl⟩
  | seq p q ih ik =>
    simp only [width, max_le_iff] at hb
    obtain ⟨r, hr⟩ := ih hb.1
    obtain ⟨w, hw⟩ := ik hb.2
    refine ⟨.seq r w, fun s t h => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hr s t h
    obtain ⟨v, hv, hv'⟩ := hw _ _ hu'
    exact ⟨v, hu.seq hv, hv'⟩
  | repeatOn i p ih =>
    simp only [width, max_le_iff] at hb
    obtain ⟨r, hr⟩ := Counter.copy (Nat.lt_succ_self b) (by omega : i < b + 1)
    obtain ⟨q, hq⟩ := ih (by omega : p.width ≤ b + 1)
    refine ⟨.seq r (.loop b q), fun s t h => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hr t
    have h₁ : AgreesBelow b s u := fun j hj => by
      simpa only [update_of_ne hj.ne, h j hj] using hu' j (by omega)
    have h₂ : u b = s i := by simpa [h i hb.1] using hu' b (by omega)
    obtain ⟨v, hv, hv'⟩ := simulate_countdown hb.2 hq _ _ _ h₁ h₂
    exact ⟨v, hu.seq hv, hv'⟩

theorem compile_function {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Primrec f)
    {b : ℕ} (r : Fin n → ℕ) (hr : ∀ i, r i < b) :
    ∃ q : Counter, ∀ s, ∃ t, q.OutputFree s t ∧ AgreesBelow b s t ∧
      t b = f (List.Vector.ofFn fun i => s (r i)) := by
  obtain ⟨p, hp⟩ := computes_primrec h b r hr
  obtain ⟨q, hq⟩ := compile p (le_max_left _ (b + 1))
  refine ⟨q, fun s => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hq s s fun _ _ => rfl
  exact ⟨t, ht, (hp s).1.trans ht' (by omega), (ht' b (by omega)).trans (hp s).2⟩

theorem compile_unary {f : ℕ → ℕ} (h : Primrec f) {b : ℕ} (hb : 0 < b) :
    ∃ q : Counter, ∀ s, ∃ t, q.OutputFree s t ∧ AgreesBelow b s t ∧ t b = f (s 0) := by
  simpa only [List.Vector.head_ofFn] using
    compile_function (h.comp (Primrec.vector_head (n := 0))) (fun _ => 0) (fun _ => hb)

theorem compile_binary {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    ∃ q : Counter, ∀ s, ∃ t, q.OutputFree s t ∧ AgreesBelow 2 s t ∧ t 2 = f (s 0) (s 1) := by
  simpa only [List.Vector.head_ofFn, List.Vector.tail_ofFn, Fin.val_zero,
    Fin.val_succ, Nat.zero_add] using compile_function
    (h.comp (Primrec.vector_head (n := 1)) (Primrec.vector_head.comp Primrec.vector_tail))
    Fin.val (fun i => i.isLt)

end B0179.Loop
