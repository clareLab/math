module

public import B0027.Statements.Basic
public import B0023.Main

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

theorem uniform_lower {b n k : ℕ}
    (C : Compression Unit (fitsOf (tupleEval (fun _ : Fin b => n))) k) :
    Nonempty (Compression (Fin b) (point (X := Fin n)) k) := by
  let join (t : Sample (Fin b) (Fin n × Bool)) : Sample Unit ((Σ _ : Fin b, Fin n) × Bool) :=
    fun _ => univ.filter fun p => (p.1.2, p.2) ∈ t p.1.1
  let split (s : Sample Unit ((Σ _ : Fin b, Fin n) × Bool)) : Sample (Fin b) (Fin n × Bool) :=
    fun i => univ.filter fun q => ((⟨i, q.1⟩ : Σ _ : Fin b, Fin n), q.2) ∈ s ()
  have mem_join (t : Sample (Fin b) (Fin n × Bool)) (i : Fin b) (x : Fin n) (y : Bool) :
      ((⟨i, x⟩ : Σ _ : Fin b, Fin n), y) ∈ join t () ↔ (x, y) ∈ t i := by
    simp [join]
  have mem_split (s : Sample Unit ((Σ _ : Fin b, Fin n) × Bool)) (i : Fin b) (x : Fin n)
      (y : Bool) : (x, y) ∈ split s i ↔ ((⟨i, x⟩ : Σ _ : Fin b, Fin n), y) ∈ s () := by
    simp [split]
  have realizable {t : Sample (Fin b) (Fin n × Bool)} (h : ∃ a, Agrees point t a) :
      ∃ a, Agrees (fitsOf (tupleEval (fun _ : Fin b => n))) (join t) a := by
    obtain ⟨a, ha⟩ := h
    refine ⟨fun _ => a, ?_⟩
    rintro ⟨⟩ ⟨⟨i, x⟩, y⟩ hz
    exact ha i (x, y) ((mem_join t i x y).mp hz)
  refine ⟨⟨fun t => split (C.keep (join t)), fun t i => C.out (join t) () i, ?_, ?_, ?_, ?_⟩⟩
  · rintro t h i ⟨x, y⟩ hz
    exact (mem_join t i x y).mp (C.subset _ (realizable h) () ((mem_split _ i x y).mp hz))
  · rintro t h i ⟨x, y⟩ hz
    exact C.correct _ (realizable h) () (⟨i, x⟩, y) ((mem_join t i x y).mpr hz)
  · intro s t h kept sub
    have same : C.out (join s) = C.out (join t) := by
      refine C.stays _ _ (realizable h) ?_ ?_ <;> rintro ⟨⟩ ⟨⟨i, x⟩, y⟩ hz
      · exact (mem_join t i x y).mpr (kept i ((mem_split _ i x y).mpr hz))
      · exact (mem_join s i x y).mpr (sub i ((mem_join t i x y).mp hz))
    funext i
    rw [same]
  · intro t h
    have total : (C.keep (join t) ()).card ≤ k := by simpa using C.bound _ (realizable h)
    refine le_trans ?_ total
    show ∑ i, (split (C.keep (join t)) i).card ≤ _
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => (⟨p.1, p.2.1⟩, p.2.2)) ?_ ?_
    · rintro ⟨i, x, y⟩ hp
      exact (mem_split _ i x y).mp (mem_sigma.mp hp).2
    · rintro ⟨i, x, y⟩ - ⟨j, x', y'⟩ - eq
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at eq
      obtain ⟨⟨rfl, hx⟩, rfl⟩ := eq
      rw [eq_of_heq hx]

theorem large_A (m k : ℕ) (C : Nonempty (Compression Unit (fitsOf (evalA m)) k)) :
    m * (m - 1) ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · simp
  obtain ⟨C⟩ := C
  exact (B0023.properStableCompression m m k pos).mp (uniform_lower C)

end B0027
