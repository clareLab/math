module

public import B0179.Computability.Cut

@[expose] public noncomputable section

namespace B0179.RankProfile

open B0177
open B0177.RankProfile

open Nat.Partrec.Code Filter Topology Primrec

def fraction (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / (p.2 + 1)

theorem UpperSemicomputable.primitive_bounds {α : ℝ} (h : UpperSemicomputable α)
    (hu : α ≤ 1) :
    ∃ t : ℕ → ℕ × ℕ, Primrec t ∧ (∀ i, α ≤ fraction (t i)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, fraction (t i) < α + ε := by
  obtain ⟨s, hs, ha, ht⟩ := h
  have hc : Computable (fun n => Nat.pair (s n).1 (s n).2) :=
    Primrec₂.natPair.to_comp.comp
      (Computable.fst.comp hs) (Computable.snd.comp hs)
  obtain ⟨c, he⟩ := exists_code.mp (Partrec.nat_iff.mp hc)
  let t (i : ℕ) := Nat.unpair ((evaln i.unpair.1 c i.unpair.2).getD (Nat.pair 1 0))
  refine ⟨t, unpair.comp (option_getD.comp (primrec_evaln.comp
    (((fst.comp unpair).pair (const c)).pair (snd.comp unpair))) (const _)), ?_, ?_⟩
  · intro i
    unfold t
    cases hj : evaln i.unpair.1 c i.unpair.2 with
    | none => simpa [fraction] using hu
    | some x =>
      have hx : x ∈ eval c i.unpair.2 := evaln_sound hj
      rw [he, PFun.coe_val, Part.mem_some_iff] at hx
      simp only [hx, Option.getD_some, Nat.unpair_pair]
      exact le_of_tendsto ht ((eventually_ge_atTop _).mono fun _ h' => ha h')
  · intro ε hε
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right α hε))).exists
    have hh : Nat.pair (s n).1 (s n).2 ∈ eval c n := by rw [he]; exact Part.mem_some _
    obtain ⟨k, hk⟩ := evaln_complete.mp hh
    refine ⟨Nat.pair k n, ?_⟩
    rw [Option.mem_def] at hk
    simpa only [t, Nat.unpair_pair, hk, Option.getD_some, fraction] using hn

def rounded (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  min (2 ^ k) (p.1 * 2 ^ k / (p.2 + 1) + 1)

theorem rounded_primrec : Primrec₂ rounded := by
  have hp := HaltingProbability.pow_primrec.comp (snd : Primrec (@Prod.snd (ℕ × ℕ) ℕ))
  exact (nat_min.comp hp (Primrec.succ.comp (nat_div.comp
    (nat_mul.comp (fst.comp fst) hp) (Primrec.succ.comp (snd.comp fst))))).to₂

theorem rounded_bounds (p : ℕ × ℕ) (k : ℕ) :
    min 1 (fraction p) ≤ (rounded p k : ℝ) / 2 ^ k ∧
    (rounded p k : ℝ) / 2 ^ k ≤ fraction p + 1 / 2 ^ k := by
  let a := p.1 * 2 ^ k / (p.2 + 1)
  have hlo : (a : ℝ) * (p.2 + 1) ≤ p.1 * (2 : ℝ) ^ k := by
    exact_mod_cast Nat.div_mul_le_self (p.1 * 2 ^ k) (p.2 + 1)
  have hhi : (p.1 : ℝ) * 2 ^ k < ((a : ℝ) + 1) * (p.2 + 1) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.succ_pos p.2)).mp (Nat.lt_succ_self a)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hq : (0 : ℝ) < p.2 + 1 := by positivity
  unfold rounded fraction
  rw [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor
  · rw [le_div_iff₀ hp, le_min_iff]
    refine ⟨by simp, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    exact hhi.le
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) hp.le).trans ?_
    rw [add_div, add_le_add_iff_right, div_le_div_iff₀ hp hq]
    exact hlo

theorem UpperSemicomputable.dyadic_bounds {α : ℝ} (h : UpperSemicomputable α)
    (hu : α ≤ 1) :
    ∃ p k : ℕ → ℕ, Primrec p ∧ Primrec k ∧ (∀ i, p i ≤ 2 ^ k i) ∧
      (∀ i, α ≤ (p i : ℝ) / 2 ^ k i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i, (p i : ℝ) / 2 ^ k i < α + ε := by
  obtain ⟨t, ht, hlo, hhi⟩ := h.primitive_bounds hu
  refine ⟨fun i => rounded (t i.unpair.1) i.unpair.2, fun i => i.unpair.2,
    rounded_primrec.comp (ht.comp (fst.comp unpair)) (snd.comp unpair), snd.comp unpair,
    fun _ => min_le_left _ _, fun i => (le_min hu (hlo _)).trans (rounded_bounds _ _).1, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := hhi _ (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (ε / 2)) (by norm_num : (1 : ℝ) < 2)
  have hk' : (1 : ℝ) / 2 ^ k < ε / 2 := by
    rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ (half_pos hε)]
  refine ⟨Nat.pair n k, ?_⟩
  simp only [Nat.unpair_pair]
  exact (rounded_bounds _ _).2.trans_lt (by linarith)

end B0179.RankProfile
