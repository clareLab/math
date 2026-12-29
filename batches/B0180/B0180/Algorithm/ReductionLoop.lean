module

public import B0180.Algorithm.ReductionFrame
import Mathlib.Tactic.GCongr

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B Q base i L : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {F : State → Prop}

def initialTable : Command :=
  .seq (.seq (.assign 116 0) tableParameters) (tableCommand (copyCommand 19 22))

def nextTable : Command :=
  .seq (.seq (.seq (.assign 116 (.var 80 + 1)) tableParameters) generatorCommand)
    (tableCommand reductionCommand)

def reductionTablesCommand : Command :=
  .seq initialTable (.loop 80 (.var 100) nextTable)

def nextTableCost (d B : ℕ) :=
  1000 + d * 1050 + tableCost d (reductionRadius d B 0) (reductionCost d (reductionRadius d B 0))

def reductionTablesCost (d B : ℕ) :=
  400 + d * 400 + tableCost d (reductionRadius d B 0) (50 + d * 100) +
    (50 + d * (47 + nextTableCost d B))

theorem triple_initialTable (hf : ReductionOuter Λ L B Q base F)
    (hq : ReductionSizes d B Q) :
    Triple Q base initialTable F (RowFrame F Λ B 1)
      (350 + d * 400 + tableCost d (reductionRadius d B 0) (50 + d * 100)) := by
  have p : TableParameters d B Q base F :=
    ⟨hf.dim, hf.factor, hf.bound, hf.stride, fun k h1 h2 => hf.vars k (by omega)⟩
  have init : Triple Q base (.assign 116 0) F (fun σ => F σ ∧ σ.arrays 1 116 = (↑(0 : ℕ) : ℤ))
      8 := Triple.assign fun σ h => ⟨hf.vars 116 (by decide) σ _ h, write_var_self _ _ _⟩
  let G := fun σ => F σ ∧ TablePosition d B 0 σ
  have ga : ∀ a, 18 ≤ a → a ≤ 23 → ArrayStable G a :=
    fun a h1 h2 => (hf.arrays a h1 h2).and (position_array a)
  have ti : TableInput d Q base (tableOffset d B 0) (reductionRadius d B 0) G :=
    ⟨fun σ h => hf.dim σ h.1, fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => h.2.2.2,
      (hf.vars 70 (by decide)).and (position_var (by decide)),
      (hf.vars 71 (by decide)).and (position_var (by decide)),
      (hf.vars 108 (by decide)).and (position_var (by decide)), ga 19 (by decide) (by decide),
      fun σ j t v h => ga 23 (by decide) (by decide) σ _ v h⟩
  have size := triple_tableParameters p hq (Nat.zero_le _)
  have tab := triple_tableZero ti (hq.bounds (Nat.zero_le _)) (ga 22 (by decide) (by decide))
  refine ((init.seq size).seq tab).mono (fun _ h => h) (fun σ h => ?_) (by omega)
  exact rowFrame_add ⟨h.1.1, fun m hm => absurd hm (Nat.not_lt_zero _)⟩ h.2

def TableIndex (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (B i : ℕ) (σ : State) : Prop :=
  RowFrame F Λ B (i + 1) σ ∧ σ.arrays 1 80 = i

theorem tableIndex_params (hf : ReductionOuter Λ L B Q base F) :
    TableParameters d B Q base (TableIndex F Λ B i) :=
  ⟨fun σ h => hf.dim σ h.1.1, fun σ h => hf.factor σ h.1.1, fun σ h => hf.bound σ h.1.1,
    fun σ h => hf.stride σ h.1.1, fun k h1 h2 =>
      (rowFrame_var (hf.vars k (by omega))).and (varStable_var (by omega) _)⟩

theorem tableIndex_gen (hf : ReductionOuter Λ L B Q base F) (hi : i < L) :
    GeneratorInput Λ i (reductionRadius d B (i + 1)) Q base
      (fun σ => TableIndex F Λ B i σ ∧ TablePosition d B (i + 1) σ) :=
  ⟨fun σ h => hf.dim σ h.1.1.1, fun σ h => h.1.2,
    fun σ h m hm => hf.chain σ h.1.1.1 m (by omega),
    fun σ h m hm => hf.gen σ h.1.1.1 m (by omega),
    fun σ h m hm => hf.pivot σ h.1.1.1 m (by omega),
    fun _ h => h.2.2.1, fun σ h => hf.constant σ h.1.1.1, fun σ h => hf.factor σ h.1.1.1,
    fun k hk => ((rowFrame_var (hf.vars k (by omega))).and
      (varStable_var (by omega) _)).and (position_var (by omega)),
    ((rowFrame_array (hf.arrays 18 (by decide) (by decide)) (by decide)).and
      (arrayStable_var _ _ _)).and (position_array _)⟩

theorem triple_nextTable (hf : ReductionOuter Λ L B Q base F)
    (hq : ReductionSizes d B Q) (hi : i < L) (h : IsSection Λ i) (ho : Out Λ (Wc Λ i))
    (hc : cl Λ i ≤ B) :
    Triple Q base nextTable
      (fun σ => ∃ τ, RowFrame F Λ B (i + 1) τ ∧ σ = τ.write 1 80 i)
      (RowFrame F Λ B (i + 1 + 1)) (nextTableCost d B) := by
  have hid := lt_d_of_out Λ ho
  have hprev := hq.previous hid
  have hb := hq.bounds hid
  have init : Triple Q base (.assign 116 (.var 80 + 1))
      (fun σ => ∃ τ, RowFrame F Λ B (i + 1) τ ∧ σ = τ.write 1 80 i)
      (fun σ => TableIndex F Λ B i σ ∧ σ.arrays 1 116 = ((i + 1 : ℕ) : ℤ)) 60 := by
    refine (Triple.assign fun σ hs => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨τ, ht, rfl⟩ := hs
    have e : (τ.write 1 80 i).arrays 1 80 = i := write_var_self _ _ _
    have hd := hb.dim
    refine ⟨⟨rowFrame_var (hf.vars 116 (by decide)) _ _
      (rowFrame_var (hf.vars 80 (by decide)) τ _ ht), (write_var_ne (by decide) _).trans e⟩, ?_⟩
    rw [write_var_self]
    exact Term.val_add_nat (Term.val_var_nat e) (Term.val_ofNat 1) (by omega)
  have size := triple_tableParameters (tableIndex_params (i := i) hf) hq hid
  have hoff : tableOffset d B i + rowCount d B 0 ≤ Q := by
    rw [← offset_succ]
    have hn := Nat.le_mul_of_pos_right (tableOffset d B (i + 1) +
      (2 * reductionRadius d B (i + 1) + 1) ^ d) (NeZero.pos d)
    exact (Nat.le_add_right _ _).trans (hn.trans ((Nat.le_add_right _ d).trans hb.address.le))
  have gen := triple_generator (tableIndex_gen hf hi)
    (fun σ h => by rw [h.2.1, offset_succ]) (fun σ h => hf.stride σ h.1.1.1)
    ho (hc.trans (reductionRadius_ge _ _ _)) hq.dim hoff (by have := hprev.radius; omega)
  have tab := triple_tableSucc (nextRow_tableInput hf) hb hprev
    (nextRow_reductionInput hf hid) h ho (hc.trans (reductionRadius_ge _ _ _))
  refine (((init.seq size).seq gen).seq tab).mono (fun _ h => h)
    (fun σ h => rowFrame_add h.1.1.1.1 h.2) ?_
  have hle : tableCost d (reductionRadius d B (i + 1))
      (reductionCost d (reductionRadius d B (i + 1))) ≤
      tableCost d (reductionRadius d B 0) (reductionCost d (reductionRadius d B 0)) := by
    have := radius_le_initial d B (i + 1)
    unfold tableCost reductionCost
    gcongr
  unfold nextTableCost
  omega

theorem triple_reductionTables (hf : ReductionOuter Λ L B Q base F)
    (hq : ReductionSizes d B Q) (hl : L ≤ lev Λ B) :
    Triple Q base reductionTablesCommand F (RowFrame F Λ B (L + 1))
      (reductionTablesCost d B) := by
  have init := triple_initialTable hf hq
  have loop := Triple.loop (I := fun i => RowFrame F Λ B (i + 1)) (k := 80) (e := .var 100)
    (Q := Q) (base := base) (N := L) (P := RowFrame F Λ B 1) (b := nextTable)
    (T := nextTableCost d B)
    (fun σ h => by rw [Term.val_var, hf.length σ h.1, Int.toNat_natCast])
    (fun _ h => h) (fun i hi => by
      obtain ⟨ho, hc⟩ := out_of_lt_lev Λ (hi.trans_le hl)
      exact triple_nextTable hf hq hi (secOK_lev Λ B (hi.le.trans hl)) ho hc)
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  have := Nat.mul_le_mul_right (47 + nextTableCost d B) (hl.trans (lev_le_d Λ B))
  simp only [reductionTablesCost, Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
