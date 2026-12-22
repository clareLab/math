module

public import B0032.Basic

@[expose] public section

namespace B0032.Five
open Finset B0023.Statements B0025.Statements B0025 B0032 B0032.Statements

def pts : List (Ex 2 5) :=
  [(![1, 0], false), (![1, 4], true), (![2, 0], false), (![2, 4], true), (![3, 0], false),
    (![3, 4], true), (![0, 1], false), (![4, 1], true), (![0, 2], false), (![4, 2], true),
    (![0, 3], false), (![4, 3], true)]

def pt (j : ℕ) : Ex 2 5 := pts.getD j (![0, 0], false)

def lo : Ex 2 5 := (![0, 0], false)

def hi : Ex 2 5 := (![4, 4], true)

def samp (s : ℕ) : Finset (Ex 2 5) :=
  insert lo (insert hi (((range 12).filter fun j => s.testBit j = true).image pt))

def cons (c s : ℕ) : Bool :=
  hyp c lo.1 == lo.2 && hyp c hi.1 == hi.2 &&
    (List.range 12).all fun j => !s.testBit j || hyp c (pt j).1 == (pt j).2

theorem mem_samp {s : ℕ} {e : Ex 2 5} :
    e ∈ samp s ↔ e = lo ∨ e = hi ∨ ∃ j < 12, s.testBit j = true ∧ pt j = e := by
  simp [samp, and_assoc]

theorem pt_mem {s j : ℕ} (hj : j < 12) (bit : s.testBit j = true) : pt j ∈ samp s :=
  mem_samp.mpr (.inr (.inr ⟨j, hj, bit, rfl⟩))

theorem pt_inj : ∀ j < 12, ∀ j' < 12, pt j = pt j' → j = j' := by
  decide +kernel

theorem cons_of_fits {s : ℕ} {f : Thresholds 2 5} (h : ∀ z ∈ samp s, fits z f) :
    ∃ c < 12, cons c s = true ∧ f.1 = hyp c := by
  obtain ⟨j, t, ht, e⟩ := f.2
  have lt := j.isLt
  have fz (z : Ex 2 5) (hz : z ∈ samp s) : hyp (j + 2 * t) z.1 = z.2 := by
    rw [hyp_code, ← e]
    exact h z hz
  refine ⟨j + 2 * t, by omega, ?_, by rw [hyp_code, e]⟩
  simp only [cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨fz lo (mem_samp.mpr (.inl rfl)), fz hi (mem_samp.mpr (.inr (.inl rfl)))⟩,
    fun i hi' => ?_⟩
  cases hb : s.testBit i
  · exact .inl rfl
  · exact .inr (fz _ (pt_mem hi' hb))

theorem code_range : ∀ c < 12, (hyp c lo.1 == lo.2 && hyp c hi.1 == hi.2) = true →
    2 ≤ c ∧ c < 10 := by
  decide +kernel

def grid (p : ℕ) : Fin 2 → Fin 5 :=
  ![⟨p / 5 % 5, Nat.mod_lt _ (by decide)⟩, ⟨p % 5, Nat.mod_lt _ (by decide)⟩]

theorem hyp_sig : ∀ c < 10, ∀ c' < 10, 2 ≤ c → 2 ≤ c' →
    ((List.range 25).map fun p => hyp c (grid p)) = ((List.range 25).map fun p => hyp c' (grid p)) →
    c = c' := by
  decide +kernel

theorem hyp_inj {c c' : ℕ} (hc : 2 ≤ c ∧ c < 10) (hc' : 2 ≤ c' ∧ c' < 10)
    (e : hyp (N := 5) c = hyp c') : c = c' :=
  hyp_sig c hc.2 c' hc'.2 hc.1 hc'.1 (by rw [e])

theorem fits_of_cons {c s : ℕ} (cs : cons c s = true) {z : Ex 2 5} (hz : z ∈ samp s) :
    hyp c z.1 = z.2 := by
  simp only [cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at cs
  rcases mem_samp.mp hz with rfl | rfl | ⟨j, hj, bit, rfl⟩
  · exact cs.1.1
  · exact cs.1.2
  · rcases cs.2 j hj with b | b
    · rw [bit] at b
      exact absurd b (by decide)
    · exact b

theorem realizable_of_cons {c s : ℕ} (hc : c < 10) (cs : cons c s = true) :
    ∃ f : Unit → Thresholds 2 5, Agrees fits (fun _ => samp s) f :=
  ⟨fun _ => Thresholds.of (axisOf c) (c / 2) (by omega), fun _ _ hz => fits_of_cons cs hz⟩

end B0032.Five
