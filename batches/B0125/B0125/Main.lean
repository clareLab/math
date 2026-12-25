module

public import B0015.Program.Final
public import B0125.Count
public import B0125.Promise
public import B0125.Sharp

@[expose] public section

namespace B0125

open B0015.Search B0015.Statements B0125.Statements

variable (oracle : CNF → ℕ → Bool) (G : CNF)

theorem transcript_length :
    (machine.transcript oracle G).length = queryCount (varCount G) := by
  rw [transcript_eq, answers_length, frontier_count]

theorem replies_stable (k : ℕ) (hk : queryCount (varCount G) ≤ k) :
    machine.replies oracle G k = machine.transcript oracle G := by
  rw [transcript_eq]
  exact replies_eventually machine G (machine_next G) (by rw [frontier_count]; exact hk)

theorem next_transcript : machine.next G (machine.transcript oracle G) = none := by
  rw [transcript_eq, machine_next]
  exact ask_answers

theorem answer_length (y : Word) (hy : y ∈ machine.transcript oracle G) :
    y.length = querySize (varCount G) := by
  rw [transcript_eq] at hy
  exact answers_size hy

theorem out_holds (w : Word) (hw : machine.out G (machine.transcript oracle G) = some w) :
    holds (wordBit w) G = true := by
  rw [transcript_eq, machine_out, settle_answers] at hw
  cases h : recover (depth (varCount G)) (formula G) oracle with
  | none =>
    rw [h] at hw
    cases hw
  | some x =>
    rw [h] at hw
    cases hw
    exact recover_holds h

theorem transcript_bounds (n : ℕ) (below : VarsBelow n G) :
    (machine.transcript oracle G).length ≤ 8 * n * (n + 3) ^ 2 ∧
      ∀ y ∈ machine.transcript oracle G, y.length ≤ 8 * (n + 3) ^ 2 + 9 * n + 25 := by
  have le := varCount_le below
  refine ⟨?_, fun y hy => ?_⟩
  · rw [transcript_length]
    exact queryCount_le le
  · rw [answer_length oracle G y hy]
    exact querySize_le le

variable {oracle G}

theorem out_iff {ρ : ℕ → ℕ} (adm : Admissible ρ) (ok : RadiusOnSmallNonBackbone ρ oracle)
    {n : ℕ} (h : Exact3 n G) :
    (∃ w, machine.out G (machine.transcript oracle G) = some w) ↔ Sat G := by
  have room : 2 * ρ (querySize (varCount G)) + varCount G + 3 <
      size (varCount G) (depth (varCount G)) + 2 ^ depth (varCount G) := adm (varCount G)
  have keeps := frozen_keeps (d := depth (varCount G)) (formula_exact h) (le_refl _)
    (frozenWithinRadius_of ok (varCount G)) room
  have iff : (recover (depth (varCount G)) (formula G) oracle).isSome = true ↔ Sat G :=
    (solve_iff keeps).trans (formula_sat_iff G).symm
  rw [transcript_eq, machine_out, settle_answers, ← iff]
  cases recover (depth (varCount G)) (formula G) oracle <;> simp

theorem sharp {k n : ℕ} (hk : 4 ≤ k) (h : n + 3 = 2 ^ k) :
    ∃ G : CNF, VarsBelow n G ∧ ∀ oracle : CNF → ℕ → Bool,
      8 * n * (n + 3) ^ 2 ≤
        (machine.transcript oracle G).length + 8 * (2 * k + 3) * (n + 3) ^ 2 + n ∧
      ∀ y ∈ machine.transcript oracle G, y.length = 8 * (n + 3) ^ 2 + 9 * n + 25 := by
  have big := two_pow_ge hk
  have one : 1 ≤ n := by omega
  obtain ⟨-, count⟩ := queryCount_two_pow hk h
  refine ⟨[[(n - 1, true)]], varsBelow_single one, fun oracle => ⟨?_, fun y hy => ?_⟩⟩
  · rw [transcript_length, varCount_single one]
    exact count
  · rw [answer_length oracle _ y hy, varCount_single one]
    exact querySize_two_pow h

theorem half_radius_search_every_oracle : HalfRadiusSearchEveryOracle :=
  ⟨machine, B0015.Poly.machine_poly, rfl,
    fun oracle G => ⟨transcript_length oracle G, replies_stable oracle G, next_transcript oracle G,
      answer_length oracle G, out_holds oracle G, transcript_bounds oracle G⟩,
    fun _ _ hk h => sharp hk h, admissible_half, fun _ adm _ ok _ _ h => out_iff adm ok h⟩

theorem implies_half_radius_search (h : HalfRadiusSearchEveryOracle) :
    B0015.Statements.HalfRadiusSearch := by
  obtain ⟨M, poly, calls, every, -, -, promise⟩ := h
  refine ⟨M, poly, fun oracle ok G ⟨n, ex⟩ => ?_⟩
  obtain ⟨-, -, stop, -, sound, bounds⟩ := every oracle G
  have iff := promise _ admissible_half oracle (radiusOnSmallNonBackbone_of_halfRadius ok) n G ex
  have below : VarsBelow (encCNF G).length G := fun c hc l hl =>
    lt_of_lt_of_le (bounded_varCount G c hc l hl) (B0015.Search.varCount_le_enc G)
  refine ⟨stop, fun y hy => ?_, fun sat => ?_, fun unsat => ?_⟩
  · rw [calls, show (16 * (Polynomial.X + 3) ^ 3 : Polynomial ℕ) = B0015.Search.calls from rfl,
      calls_eval]
    exact ((bounds _ below).2 y hy).trans (cubic_le _).2
  · obtain ⟨w, hw⟩ := iff.mpr sat
    exact ⟨w, hw, sound w hw⟩
  · cases hw : M.out G (M.transcript oracle G) with
    | none => rfl
    | some w => exact absurd (iff.mp ⟨w, hw⟩) unsat

theorem cubic_bounds : ∃ M : Adaptive, M.Poly ∧ ∀ (oracle : CNF → ℕ → Bool) (n : ℕ) (G : CNF),
    VarsBelow n G →
      (M.transcript oracle G).length ≤ 16 * (n + 3) ^ 3 ∧
      (∀ y ∈ M.transcript oracle G, y.length ≤ 16 * (n + 3) ^ 3) ∧
      M.next G (M.transcript oracle G) = none ∧
      ∀ w, M.out G (M.transcript oracle G) = some w → holds (wordBit w) G = true := by
  refine ⟨machine, B0015.Poly.machine_poly, fun oracle n G below => ?_⟩
  obtain ⟨count, bits⟩ := transcript_bounds oracle G n below
  exact ⟨count.trans (cubic_le n).1, fun y hy => (bits y hy).trans (cubic_le n).2,
    next_transcript oracle G, out_holds oracle G⟩

end B0125
