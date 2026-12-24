module

public import B0104.Hardness.Instance

@[expose] public section

namespace B0104

open Finset B0001.Statements.Logic
open scoped Classical

def coverPattern (φ : CNF) (N : ℕ) (i : Fin (N + φ.length)) (c : Fin (2 * N)) : Bool :=
  if h : (i : ℕ) < N then decide ((c : ℕ) / 2 = i)
  else decide (((c : ℕ) / 2, decide ((c : ℕ) % 2 = 0)) ∈ φ[(i : ℕ) - N]'(by
    have := i.isLt
    omega))

theorem literal_div (v : ℕ) (b : Bool) : (2 * v + (if b then 0 else 1)) / 2 = v := by
  cases b <;> simp
  omega

theorem literal_mod (v : ℕ) (b : Bool) :
    decide ((2 * v + (if b then 0 else 1)) % 2 = 0) = b := by
  cases b <;> simp

theorem literal_lt {N v : ℕ} (hv : v < N) (b : Bool) : 2 * v + (if b then 0 else 1) < 2 * N := by
  cases b <;> simp <;> omega

theorem coverPattern_variable (φ : CNF) {N : ℕ} (i : Fin (N + φ.length)) (hi : (i : ℕ) < N)
    (c : Fin (2 * N)) : coverPattern φ N i c = decide ((c : ℕ) / 2 = i) := by
  rw [coverPattern, dite_eq_left_of_eq_true (eq_true hi)]

theorem coverPattern_clause (φ : CNF) {N : ℕ} (t : ℕ) (ht : t < φ.length) (c : Fin (2 * N)) :
    coverPattern φ N ⟨N + t, by omega⟩ c =
      decide (((c : ℕ) / 2, decide ((c : ℕ) % 2 = 0)) ∈ φ[t]) := by
  have hn : ¬ (N + t < N) := by omega
  rw [coverPattern, dite_eq_right_of_eq_false (eq_false hn)]
  simp

theorem sat_iff_cover (φ : CNF) (N : ℕ) (hN : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N) :
    Sat φ ↔ ∃ B : Finset (Fin (2 * N)), B.card ≤ N ∧
      ∀ i, ∃ j ∈ B, coverPattern φ N i j = true := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨univ.filter (fun c : Fin (2 * N) => decide ((c : ℕ) % 2 = 0) = α ((c : ℕ) / 2)),
      ?_, fun i => ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn (t := range N)
        (fun c : Fin (2 * N) => (c : ℕ) / 2) ?_ ?_) (le_of_eq (card_range N))
      · intro c _
        simp only [coe_range, Set.mem_Iio]
        have := c.isLt
        omega
      · intro c hc c' hc' h
        replace hc := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        replace hc' := (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).2
        have h' : (c : ℕ) / 2 = (c' : ℕ) / 2 := h
        rw [h'] at hc
        have hpar := hc.trans hc'.symm
        apply Fin.ext
        by_cases h0 : (c : ℕ) % 2 = 0
        · have h1 : (c' : ℕ) % 2 = 0 := by simpa [h0] using hpar
          omega
        · have h1 : ¬ (c' : ℕ) % 2 = 0 := by simpa [h0] using hpar
          omega
    · by_cases hi : (i : ℕ) < N
      · refine ⟨⟨2 * i + (if α i then 0 else 1), literal_lt hi _⟩, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          rw [literal_mod, literal_div]
        · rw [coverPattern_variable φ i hi]
          simp only [decide_eq_true_eq]
          exact literal_div _ _
      · obtain ⟨t, ht, rfl⟩ : ∃ t, ∃ ht : t < φ.length,
            (⟨N + t, Nat.add_lt_add_left ht N⟩ : Fin _) = i := by
          refine ⟨(i : ℕ) - N, by have := i.isLt; omega, ?_⟩
          apply Fin.ext
          show N + ((i : ℕ) - N) = i
          omega
        obtain ⟨l, hl, hlα⟩ := hα φ[t] (List.getElem_mem ht)
        have hlN := hN _ (List.getElem_mem ht) l hl
        refine ⟨⟨2 * l.1 + (if l.2 then 0 else 1), literal_lt hlN _⟩, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          rw [literal_mod, literal_div]
          exact (show α l.1 = l.2 from hlα).symm
        · rw [coverPattern_clause φ t ht]
          simp only [decide_eq_true_eq]
          rw [literal_mod, literal_div]
          exact hl
  · rintro ⟨B, hB, hcov⟩
    have hrow : ∀ v < N, ∃ c ∈ B, (c : ℕ) / 2 = v := by
      intro v hv
      obtain ⟨c, hc, hp⟩ := hcov ⟨v, by omega⟩
      rw [coverPattern_variable φ ⟨v, by omega⟩ hv] at hp
      exact ⟨c, hc, of_decide_eq_true hp⟩
    have hsub : range N ⊆ B.image (fun c : Fin (2 * N) => (c : ℕ) / 2) := by
      intro v hv
      obtain ⟨c, hc, hcv⟩ := hrow v (mem_range.mp hv)
      exact mem_image.mpr ⟨c, hc, hcv⟩
    have hcard : (B.image (fun c : Fin (2 * N) => (c : ℕ) / 2)).card = B.card := by
      have h1 := card_le_card hsub
      have h2 := card_image_le (s := B) (f := fun c : Fin (2 * N) => (c : ℕ) / 2)
      rw [card_range] at h1
      omega
    have hinj := injOn_of_card_image_eq hcard
    show ∃ a : Var → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, a l.1 = l.2
    refine ⟨fun v => decide (∃ c ∈ B, (c : ℕ) / 2 = v ∧ (c : ℕ) % 2 = 0), fun cl hcl => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hcl
    obtain ⟨c, hc, hp⟩ := hcov ⟨N + t, by omega⟩
    rw [coverPattern_clause φ t ht] at hp
    refine ⟨_, of_decide_eq_true hp, ?_⟩
    show decide (∃ c' ∈ B, (c' : ℕ) / 2 = (c : ℕ) / 2 ∧ (c' : ℕ) % 2 = 0) =
      decide ((c : ℕ) % 2 = 0)
    by_cases h0 : (c : ℕ) % 2 = 0
    · rw [decide_eq_true h0]
      exact decide_eq_true ⟨c, hc, rfl, h0⟩
    · rw [decide_eq_false h0]
      refine decide_eq_false ?_
      rintro ⟨c', hc', hdiv, hmod⟩
      have : c' = c := hinj hc' hc hdiv
      rw [this] at hmod
      exact h0 hmod

end B0104
