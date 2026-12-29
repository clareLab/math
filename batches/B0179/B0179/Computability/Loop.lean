module

public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0179

inductive Loop where
  | skip
  | clear (i : ℕ)
  | copy (i j : ℕ)
  | inc (i : ℕ)
  | seq (p q : Loop)
  | repeatOn (i : ℕ) (p : Loop)

namespace Loop

abbrev Store := ℕ → ℕ

def run : Loop → Store → Store
  | skip, s => s
  | clear i, s => Function.update s i 0
  | copy i j, s => Function.update s i (s j)
  | inc i, s => Function.update s i (s i + 1)
  | seq p q, s => run q (run p s)
  | repeatOn i p, s => (run p)^[s i] s

def AgreesBelow (b : ℕ) (s t : Store) : Prop := ∀ j < b, t j = s j

theorem AgreesBelow.trans {a b : ℕ} {s t u : Store} (h : AgreesBelow a s t) (k : AgreesBelow b t u)
    (hab : a ≤ b) : AgreesBelow a s u :=
  fun i hi => (k i (hi.trans_le hab)).trans (h i hi)

theorem agreesBelow_update {s : Store} {b i n : ℕ} (h : b ≤ i) :
    AgreesBelow b s (Function.update s i n) :=
  fun _ hj => Function.update_of_ne (hj.trans_le h).ne _ _

open List.Vector

def Computes {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (b : ℕ) (r : Fin n → ℕ), (∀ i, r i < b) → ∃ p : Loop, ∀ s : Store,
    AgreesBelow b s (p.run s) ∧ p.run s b = f (ofFn fun i => s (r i))

theorem computes_get {n : ℕ} (i : Fin n) : Computes (fun v => v.get i) := by
  intro b r _
  refine ⟨copy b (r i), fun s => ⟨agreesBelow_update le_rfl, ?_⟩⟩
  simp [run]

theorem computes_vector {m n : ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hg : ∀ i, Computes (g i)) (b : ℕ) (r : Fin m → ℕ) (hr : ∀ i, r i < b)
    (k : ℕ) (hk : k ≤ n) :
    ∃ p : Loop, ∀ s : Store, AgreesBelow b s (p.run s) ∧
      ∀ i : Fin n, i.val < k → p.run s (b + i.val) = g i (ofFn fun j => s (r j)) := by
  induction k with
  | zero => exact ⟨skip, fun _ => ⟨fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    obtain ⟨q, hq⟩ := hg ⟨k, hk⟩ (b + k) r fun i => (hr i).trans_le (by omega)
    refine ⟨seq p q, fun s => ?_⟩
    obtain ⟨h₁, h₂⟩ := hp s
    obtain ⟨h₃, h₄⟩ := hq (p.run s)
    refine ⟨h₁.trans h₃ (by omega), fun i hi => ?_⟩
    rw [run]
    by_cases h : i.val = k
    · have he : i = ⟨k, hk⟩ := Fin.ext h
      rw [he, h₄, show (fun j => p.run s (r j)) = fun j => s (r j) from
        funext fun j => h₁ _ (hr j)]
    · rw [h₃ _ (by omega), h₂ i (by omega)]

theorem Computes.comp {m n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Computes f) (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Computes (g i)) :
    Computes (fun a => f (ofFn fun i => g i a)) := by
  intro b r hr
  obtain ⟨p, hp⟩ := computes_vector g hg b r hr n le_rfl
  obtain ⟨q, hq⟩ := hf (b + n) (fun i => b + i.val) fun i => Nat.add_lt_add_left i.isLt b
  refine ⟨seq (seq p q) (copy b (b + n)), fun s => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp s
  obtain ⟨h₃, h₄⟩ := hq (p.run s)
  refine ⟨(h₁.trans h₃ (by omega)).trans (agreesBelow_update le_rfl) le_rfl, ?_⟩
  simp only [run, Function.update_self, h₄, h₂ _ (Fin.isLt _)]

end Loop

end B0179
