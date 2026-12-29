module

public import B0180.Algorithm.FiberLoop
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

omit [NeZero d] in
theorem triple_equal {a b : ℕ} {u w : Fin d → ℤ}
    (h70 : VarStable F 70) (h74 : VarStable F 74) (h75 : VarStable F 75)
    (hd : ∀ σ, F σ → inputDim.val Q base σ = d) (hu : ∀ σ, F σ → Slot d a u σ)
    (hw : ∀ σ, F σ → Slot d b w σ) (hdQ : d < Q) :
    Triple Q base (lexCommand a b) F
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 75) (u = w)) (100 + d * 250) := by
  have init : Triple Q base (.seq (.assign 74 0) (.assign 75 1)) F (LexState F u w 0) 16 := by
    refine (Triple.seq (S := fun σ => F σ ∧ σ.arrays 1 74 = 0)
      (Triple.assign fun σ h => ?_) (Triple.assign fun σ h => ?_)).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    · exact ⟨h74 _ _ h, by rw [write_var_self]; rfl⟩
    · refine ⟨h75 _ _ h.1, ?_, ?_⟩
      · rw [write_var_ne (by decide), h.2]
        exact isFlag_zero.congr ⟨False.elim, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
      · rw [write_var_self, Term.val_ofNat, Nat.cast_one]
        exact isFlag_one.congr ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => trivial⟩
  have loop := Triple.loop (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
    (b := lexStep a b) (T := 200) (P := LexState F u w 0) (I := LexState F u w)
    (fun σ h => by rw [hd σ h.1, Int.toNat_natCast]) (fun _ h => h)
    fun t ht => triple_lexStep h70 h74 h75 hu hw ht hdQ
  refine (init.seq loop).mono (fun _ h => h) (fun σ h => ⟨h.1, h.2.2.congr ?_⟩) ?_
  · exact ⟨fun he => funext fun j => he j j.2, fun he j _ => congrFun he j⟩
  · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    omega

structure RegionFrame (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r B : ℕ)
    (F : State → Prop) : Prop where
  base : ∀ σ, F σ → BaseFrame s σ
  center : ∀ σ, F σ → σ.arrays 1 50 = x.1
  radius : ∀ σ, F σ → σ.arrays 1 118 = ((c0B d * r : ℕ) : ℤ)
  size : ∀ σ, F σ → σ.arrays 1 119 = ((2 * (c0B d * r) + 1) ^ d : ℕ)
  start : ∀ σ, F σ → σ.arrays 1 103 = tableOffset d B (levC s x r)
  previous : ∀ σ, F σ → σ.arrays 1 106 = reductionRadius d B (levC s x r)
  table : ∀ σ, F σ → VectorTable 23 (tableOffset d B (levC s x r))
    (reductionRadius d B (levC s x r)) (redS (latC s x r) (levC s x r)) σ
  vars : ∀ k, 51 ≤ k ∧ k ≤ 56 ∨ 70 ≤ k ∧ k ≤ 75 ∨ 101 ≤ k ∧ k ≤ 102 ∨ k = 120 →
    VarStable F k
  arrays : ∀ a, a = 9 ∨ a = 21 ∨ a = 24 ∨ a = 27 → ArrayStable F a

def regionTest : Command :=
  .seq (.seq (decodeCommand 9 (.var 118) (.var 120))
    (.seq (lookupCommand 23 9 21) (lexCommand 21 9))) orbitMapCommand

def regionTestCost (d r : ℕ) := 600 + d * (2400 + c0B d * r * 500)

theorem triple_regionTest (hf : RegionFrame s x r B F) (hb : Sizes d n Q base)
    (hB : c0B d * r ≤ B) (hq : ReductionSizes d B Q) (h4 : 4 ≤ Q) (m : ℕ) :
    Triple Q base regionTest (fun σ => F σ ∧ σ.arrays 1 120 = m)
      (fun σ => F σ ∧ Slot d 9 (regionVec d r m) σ ∧ σ.arrays 1 51 = (regionPoint s x r m).1 ∧
        IsFlag (σ.arrays 1 75) (RegionHit s x r m)) (regionTestCost d r) := by
  let l := levC s x r
  let z := regionVec d r m
  let w := redS (latC s x r) l z
  have htb := hq.bounds (show l ≤ d from lev_le_d _ _)
  have he := htb.address
  have hn := Nat.le_mul_of_pos_right (tableOffset d B l + (2 * reductionRadius d B l + 1) ^ d)
    (NeZero.pos d)
  have hR := hB.trans (reductionRadius_ge d B l)
  have hq' := htb.radius
  have hz : nrm z ≤ c0B d * r := mem_box.1 (boxVec_mem _ _)
  have hd := fun σ h => val_inputDim (hf.base σ h).1 hb
  let G := fun σ => F σ ∧ σ.arrays 1 120 = m
  have dec := triple_decode (F := G) (a := 9) (idx := .var 120) (R := .var 118)
    ((hf.vars 70 (by decide)).and (varStable_var (by decide) _))
    ((hf.vars 71 (by decide)).and (varStable_var (by decide) _))
    ((hf.arrays 9 (by decide)).and (arrayStable_var _ _ _))
    (fun σ h => hd σ h.1) (fun σ h => Term.val_var_nat (hf.radius σ h.1))
    (fun _ h => Term.val_var_nat h.2) (by omega) htb.dim
  let H := fun σ => F σ ∧ Slot d 9 z σ
  have v : ∀ k, VarStable F k → VarStable H k := fun k h => h.and (varStable_slot _ _ _)
  have read := triple_lookup (b := 9) (w := z)
    (v 70 (hf.vars _ (by decide))) (v 101 (hf.vars _ (by decide)))
    (v 102 (hf.vars _ (by decide)))
    ((hf.arrays 21 (by decide)).and (arrayStable_slot (by decide) z))
    (fun σ h => hd σ h.1) (fun σ h => hf.start σ h.1) (fun σ h => hf.previous σ h.1)
    (fun σ h => hf.table σ h.1) (fun _ h => h.2) (hz.trans hR)
    htb.dim htb.radius htb.address (by change (2 * reductionRadius d B l + 1) ^ d ≤ Q; omega)
  have eq := triple_equal (F := fun σ => H σ ∧ Slot d 21 w σ) (a := 21) (b := 9)
    ((v 70 (hf.vars _ (by decide))).and (varStable_slot _ _ _))
    ((v 74 (hf.vars _ (by decide))).and (varStable_slot _ _ _))
    ((v 75 (hf.vars _ (by decide))).and (varStable_slot _ _ _))
    (fun σ h => hd σ h.1.1) (fun _ h => h.2) (fun _ h => h.1.2) htb.dim
  have pre := (dec.mono (R' := H) (fun _ h => h) (fun _ h => ⟨h.1.1, h.2⟩) le_rfl).seq
    (read.seq eq)
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (v 51 (hf.vars _ (by decide)))
    (v 52 (hf.vars _ (by decide))) (v 53 (hf.vars _ (by decide)))
    (v 54 (hf.vars _ (by decide))) (v 55 (hf.vars _ (by decide))) (v 56 (hf.vars _ (by decide)))
  have orbitMapStep := (triple_orbitMapCommand (s := s) (x := x) (w := z) hb h4
    (show c0B d * r ≤ Q by omega) (fun t => (natAbs_le_nrm z t).trans hz)).frameRule fv fa fo
  intro σ h
  obtain ⟨⟨⟨hh, -⟩, hfl⟩, hc⟩ := pre σ h
  obtain ⟨⟨⟨-, hp⟩, hf'⟩, hc'⟩ := orbitMapStep _ ⟨⟨hf.base _ hh.1, hh.2, hf.center _ hh.1⟩, hh⟩
  unfold regionTest
  rw [Command.exec_seq, Command.cost_seq]
  refine ⟨⟨hf'.1, hf'.2, hp, ?_⟩, ?_⟩
  · rw [Command.exec_var_eq orbitMapCommand 75 (by decide)]
    exact hfl.congr ⟨fun e => mem_QC_iff_fixed.2 ⟨hz, e⟩, fun h => (mem_QC_iff_fixed.1 h).2⟩
  · simp only [Term.toExpression_var, Expression.length] at hc
    unfold regionTestCost
    nlinarith

end B0180.Ram
