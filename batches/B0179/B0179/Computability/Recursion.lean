module

public import B0179.Computability.Loop

@[expose] public section

namespace B0179.Loop

open List.Vector

theorem Computes.recursion {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ} (hf : Computes f) (hg : Computes g) :
    Computes (fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y z => g (y ::ᵥ z ::ᵥ v.tail)) := by
  intro b r hr
  let a (i : Fin n) := r i.succ
  let d : Fin (n + 2) → ℕ := Fin.cons (b + 1) (Fin.cons b a)
  have hd : ∀ i, d i < b + 2 := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [d]
    · simp [d]
    · simp only [d, Fin.cons_succ, a]
      exact (hr _).trans (by omega)
  obtain ⟨p, hp⟩ := hf b a (fun i => hr i.succ)
  obtain ⟨q, hq⟩ := hg (b + 2) d hd
  let start := seq p (clear (b + 1))
  let step := seq (seq q (copy b (b + 2))) (inc (b + 1))
  refine ⟨seq start (repeatOn (r 0) step), fun s => ?_⟩
  let v := ofFn fun i => s (a i)
  let F : ℕ → ℕ := Nat.rec (f v) fun y z => g (y ::ᵥ z ::ᵥ v)
  have H (k : ℕ) : let u := step.run^[k] (start.run s)
                   AgreesBelow b s u ∧ u b = F k ∧ u (b + 1) = k := by
    induction k with
    | zero =>
      obtain ⟨h₁, h₂⟩ := hp s
      refine ⟨h₁.trans (agreesBelow_update le_rfl) (by omega), ?_, ?_⟩
      · simpa [start, run, F, v] using h₂
      · simp [start, run]
    | succ k ih =>
      let u := step.run^[k] (start.run s)
      obtain ⟨h₁, h₂, h₃⟩ := ih
      obtain ⟨h₄, h₅⟩ := hq u
      have hv : (ofFn fun i => u (d i)) = k ::ᵥ F k ::ᵥ v := by
        apply List.Vector.ext
        intro i
        rw [get_ofFn]
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
        · simpa only [d, Fin.cons_zero, get_cons_zero] using h₃
        · simpa only [d, Fin.cons_succ, Fin.cons_zero, get_cons_succ, get_cons_zero] using h₂
        · simpa only [d, Fin.cons_succ, get_cons_succ, v, get_ofFn] using h₁ _ (hr l.succ)
      rw [hv] at h₅
      rw [Function.iterate_succ_apply']
      refine ⟨((h₁.trans h₄ (by omega)).trans (agreesBelow_update le_rfl) le_rfl).trans
        (agreesBelow_update le_rfl) (by omega), ?_, ?_⟩
      · change step.run u b = _
        simpa [step, run] using h₅
      · change step.run u (b + 1) = _
        simp [step, run, h₄ (b + 1) (by omega)]
        exact h₃
  have h₀ : start.run s (r 0) = s (r 0) := (H 0).1 _ (hr 0)
  simp only [run, h₀, head_ofFn, tail_ofFn]
  exact ⟨(H (s (r 0))).1, (H (s (r 0))).2.1⟩

theorem computes_primrec {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Primrec f) :
    Computes f := by
  have h' := Nat.Primrec'.of_prim h
  clear h
  induction h' with
  | zero =>
    exact fun b _ _ => ⟨clear b, fun _ => ⟨agreesBelow_update le_rfl, Function.update_self ..⟩⟩
  | succ =>
    intro b r _
    refine ⟨seq (copy b (r 0)) (inc b), fun s =>
      ⟨(agreesBelow_update le_rfl).trans (agreesBelow_update le_rfl) le_rfl, ?_⟩⟩
    simp [run, head_ofFn]
  | get i => exact computes_get i
  | comp g _ _ hf hg => exact hf.comp g hg
  | prec _ _ hf hg => exact hf.recursion hg

end B0179.Loop
