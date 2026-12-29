module

public import B0179.Computability.Approximation

@[expose] public noncomputable section

namespace B0179

open B0177

namespace HaltingProbability

open Denumerable Nat.Partrec Nat.Partrec.Code Filter Topology Primrec

theorem haltsBy_primrec : Primrec₂ haltsBy :=
  (option_isSome.comp (primrec_evaln.comp
    ((fst.pair ((Primrec.ofNat Code).comp snd)).pair (const 0)))).to₂

theorem numerator_primrec : Primrec₂ numerator := by
  refine Primrec.nat_rec (g := fun (s : ℕ) (p : ℕ × ℕ) =>
    2 * p.2 + if haltsBy s p.1 then 1 else 0) (const 0) ?_
  have h : PrimrecPred (fun p : ℕ × ℕ × ℕ => haltsBy p.1 p.2.1 = true) := by
    exact ⟨inferInstance, by simpa using haltsBy_primrec.comp fst (fst.comp snd)⟩
  exact (nat_add.comp (nat_mul.comp (const 2) (snd.comp snd))
    (Primrec.ite h (const 1) (const 0))).to₂

theorem pow_primrec : Primrec fun n : ℕ => 2 ^ n :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) Primrec.id

def dyadic (s : ℕ) := 2 * 2 ^ s - numerator s s

theorem dyadic_primrec : Primrec dyadic :=
  nat_sub.comp (nat_mul.comp (const 2) pow_primrec)
    (numerator_primrec.comp Primrec.id Primrec.id)

theorem upper_eq (s : ℕ) : upper s = (dyadic s : ℝ) / 2 ^ s := by
  have hn := numerator_lt s s
  rw [upper, sum_eq, dyadic, Nat.cast_sub (by omega)]
  push_cast
  field_simp

theorem upperSemicomputable : RankProfile.UpperSemicomputable limit := by
  refine ⟨fun s => (dyadic s, 2 ^ s - 1), (dyadic_primrec.pair
    (nat_sub.comp pow_primrec (const 1))).to_comp, ?_⟩
  have he : (fun s : ℕ => (dyadic s : ℝ) / (((2 ^ s - 1 : ℕ) : ℝ) + 1)) = upper := by
    funext s
    rw [upper_eq, Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_one,
      sub_add_cancel, Nat.cast_pow, Nat.cast_ofNat]
  change Antitone _ ∧ Tendsto _ _ _
  exact he.symm ▸ show Antitone upper ∧ Tendsto upper atTop (𝓝 limit) from
    ⟨upper_antitone, upper_tendsto⟩

def threshold (i s : ℕ) : ℕ × ℕ :=
  (dyadic s * 2 ^ (i + 2) - 2 ^ s, 2 ^ s * 2 ^ (i + 2))

theorem threshold_primrec : Primrec₂ threshold := by
  have hp := pow_primrec.comp (nat_add.comp (fst : Primrec (@Prod.fst ℕ ℕ)) (const 2))
  exact ((nat_sub.comp (nat_mul.comp (dyadic_primrec.comp snd) hp) (pow_primrec.comp snd)).pair
    (nat_mul.comp (pow_primrec.comp snd) hp)).to₂

def lowerCut (x : ℝ) (p : ℕ × ℕ) : Prop := (p.1 : ℝ) ≤ x * p.2

theorem threshold_iff (i s : ℕ) :
    lowerCut limit (threshold i s) ↔ upper s ≤ limit + weight i / 2 := by
  have hn := numerator_lt s s
  have h₁ : 2 ^ s ≤ dyadic s := by unfold dyadic; omega
  have h₂ : 2 ^ s ≤ dyadic s * 2 ^ (i + 2) :=
    h₁.trans (Nat.le_mul_of_pos_right _ (by positivity))
  simp only [lowerCut, threshold, upper_eq, weight, Nat.cast_sub h₂, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  simp only [pow_succ]
  field_simp
  constructor <;> intro h <;> linarith

theorem exists_threshold (i : ℕ) : ∃ s, lowerCut limit (threshold i s) := by
  have hh : limit < limit + weight i / 2 := lt_add_of_pos_right _ (half_pos (weight_pos i))
  obtain ⟨s, hs⟩ := (upper_tendsto.eventually (gt_mem_nhds hh)).exists
  exact ⟨s, (threshold_iff i s).mpr (le_of_lt hs)⟩

theorem not_computable_lowerCut : ¬ ComputablePred (lowerCut limit) := by
  classical
  intro hc
  let P (i s : ℕ) := lowerCut limit (threshold i s)
  have hp : ComputablePred (fun z : ℕ × ℕ => P z.1 z.2) :=
    Computable.computablePred (hc.decide.comp threshold_primrec.to_comp)
  let t (i : ℕ) := Nat.find (exists_threshold i)
  have ht : Computable t := Computable.find (P := P) hp exists_threshold
  have he (i : ℕ) : haltsBy (t i) i ↔ (eval (ofNat Code i) 0).Dom := by
    refine ⟨fun h => (halts_iff i).mpr ⟨t i, h⟩, fun h => ?_⟩
    by_contra hn
    have hl := upper_sub_weight (s := t i) (i := i) (by simpa using hn) h
    have hu := (threshold_iff i (t i)).mp (Nat.find_spec (exists_threshold i))
    linarith [weight_pos i]
  apply ComputablePred.halting_problem 0
  have hbit : Computable (fun i => haltsBy (t i) i) :=
    haltsBy_primrec.to_comp.comp ht Computable.id
  have hh : ComputablePred fun c : Code => haltsBy (t (Encodable.encode c)) (Encodable.encode c) :=
    ComputablePred.computable_iff.mpr ⟨_, hbit.comp (Primrec.encode.to_comp), rfl⟩
  exact hh.of_eq fun c => by simpa using he (Encodable.encode c)

end HaltingProbability

end B0179
