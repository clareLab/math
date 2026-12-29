module

public import B0180.Algorithm.BoxLoop
public import B0180.Algorithm.ChainTest
public import B0180.Algorithm.Projection
public import B0180.Algorithm.LatticeCost

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base r : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def positiveBody : Command :=
  .seq orbitMapCommand
    (.cond (Term.eq (.var 51) (.var 50))
      (.seq (compareProjection 57 9) (.cond (.var 74) (.seq (copyCommand 9 58) (boxRows 50)) .skip))
      .skip)

structure PositiveFrame (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r Q base : ℕ)
    (G : State → Prop) : Prop where
  input : ∀ σ, G σ → BaseFrame s σ
  center : ∀ σ, G σ → σ.arrays 1 50 = x.1
  proj : ProjectionInput (cv (latC s x r)) (levC s x r) Q base G
  zero : ∀ σ, G σ → Slot d 57 0 σ
  level : ∀ σ, G σ → σ.arrays 1 191 = levC s x r
  radius : ∀ σ, G σ → σ.arrays 1 192 = c0B d * r
  flags : ∀ σ, G σ → PivFlags (levC s x r) (Piv (latC s x r) (levC s x r)) σ
  vars : ∀ k, (51 ≤ k ∧ k ≤ 56) ∨ k = 70 ∨ k = 150 ∨ k = 190 → VarStable G k
  arrays : ∀ b, b = 50 ∨ b = 58 → ArrayStable G b

def PositiveCut (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r : ℕ) (v : Fin d → ℤ)
    (e : Cut d) : Prop :=
  v ∈ latC s x r ∧ 0 < piC s x r v ∧ e ∈ boxA (latC s x r) (levC s x r) (c0B d * r) v

def positiveCost (d r : ℕ) :=
  3000 + d * (900 + 2 * c0B d * r * 500) + comparisonCost d + d * 100 + boxRowsCost d

theorem piC_zero : piC s x r 0 = 0 := by
  simp only [piC, map_zero]
  rfl

theorem isFlag_val {v : ℤ} {P : Prop} [Decidable P] (h : IsFlag v P) :
    v = if P then 1 else 0 := by
  by_cases hp : P
  · rw [h.1 hp, ite_eq_left hp]
  · rw [h.2 hp, ite_eq_right hp]

theorem triple_positiveBody (hf : PositiveFrame s x r Q base G) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (hq : LatticeBounds d r Q) {v : Fin d → ℤ}
    (hv : v ∈ box (2 * c0B d * r)) {c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop}
    (hcap : (c + 2 * d + 1) * (d + 2) ≤ Q) :
    Triple Q base positiveBody (fun σ => (G σ ∧ CutList 50 0 c f0 P σ) ∧ Slot d 9 v σ)
      (fun σ => G σ ∧ CutList 50 0 (c + 2 * d) f0 (fun e => P e ∨ PositiveCut s x r v e) σ)
      (positiveCost d r) := by
  classical
  let K := kRho d * r
  let l := levC s x r
  have hRK : 2 * c0B d * r ≤ K := by
    have := twice_le_orbitMap d r
    have h2 : 2 * c0B d * r ≤ 6 * c0B d * r := Nat.mul_le_mul_right _ (by omega)
    unfold K kRho
    nlinarith
  have hKQ : 2 * K + 1 ≤ Q := hq.radius
  have hdQ := hq.dim
  have hvK : nrm v ≤ K := (mem_box.1 hv).trans hRK
  have hl : l ≤ d := lev_le_d _ _
  have hKr : r ≤ K := by have := twice_le_orbitMap d r; omega
  let H := fun σ => G σ ∧ CutList 50 0 c f0 P σ
  have hHv : ∀ k, VarStable G k → k ≠ 150 → VarStable H k := fun k hk h150 =>
    hk.and (varStable_cutList h150)
  have hHa : ∀ b, ArrayStable G b → b ≠ 50 → ArrayStable H b := fun b hb' h50 =>
    hb'.and (arrayStable_cutList h50)
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (F := H)
    (hHv 51 (hf.vars 51 (by omega)) (by decide)) (hHv 52 (hf.vars 52 (by omega)) (by decide))
    (hHv 53 (hf.vars 53 (by omega)) (by decide)) (hHv 54 (hf.vars 54 (by omega)) (by decide))
    (hHv 55 (hf.vars 55 (by omega)) (by decide)) (hHv 56 (hf.vars 56 (by omega)) (by decide))
  have ch := ((triple_orbitMapCommand (s := s) (x := x) (w := v) (L := 2 * c0B d * r) hb hq.four
    (by omega) (fun t => (natAbs_le_nrm v t).trans (mem_box.1 hv))).frameRule fv fa fo).mono
    (P' := fun σ => H σ ∧ Slot d 9 v σ)
    (fun σ h => ⟨⟨hf.input σ h.1.1, h.2, hf.center σ h.1.1⟩, h.1⟩)
    (R' := fun σ => (H σ ∧ Slot d 9 v σ) ∧ σ.arrays 1 51 = ((orbitMap s x v).1 : ℤ))
    (fun σ h => ⟨⟨h.2, h.1.1.2.1⟩, h.1.2⟩) le_rfl
  let H1 := fun σ => (H σ ∧ Slot d 9 v σ) ∧ σ.arrays 1 51 = ((orbitMap s x v).1 : ℤ)
  have key : ((orbitMap s x v).1 : ℤ) = (x.1 : ℤ) ↔ v ∈ latC s x r := by
    rw [mem_latC_box hx (show 2 * c0B d * r ≤ kRho d * r from hRK) v hv]
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h)
    · intro h
      rw [h]
  have he1 : ∀ σ, H1 σ → (Term.eq (.var 51) (.var 50)).val Q base σ =
      if v ∈ latC s x r then 1 else 0 := by
    intro σ h
    rw [Term.val_eq, Term.val_var, Term.val_var, h.2, hf.center σ h.1.1.1]
    exact if_congr key rfl rfl
  let T0 := comparisonCost d + d * 100 + boxRowsCost d + 200
  have yes : v ∈ latC s x r → Triple Q base
      (.seq (compareProjection 57 9) (.cond (.var 74) (.seq (copyCommand 9 58) (boxRows 50)) .skip))
      H1 (fun σ => G σ ∧ CutList 50 0 (c + 2 * d) f0 (fun e => P e ∨ PositiveCut s x r v e) σ)
      T0 := by
    intro hmem
    have ph : ProjectionInput (cv (latC s x r)) l Q base H1 :=
      ⟨fun σ h => hf.proj.dim σ h.1.1.1, fun σ h => hf.proj.index σ h.1.1.1,
        fun σ h => hf.proj.ys σ h.1.1.1, fun σ h => hf.proj.ps σ h.1.1.1,
        fun σ h => hf.proj.den σ h.1.1.1,
        fun k hk => (((hf.proj.vars k hk).and (varStable_cutList (by omega))).and
          (varStable_slot _ _ _)).and (varStable_var (by omega) _),
        fun a ha => (((hf.proj.arrays a ha).and (arrayStable_cutList (by omega))).and
          (arrayStable_slot (by omega) _)).and (arrayStable_var _ _ _)⟩
    have he := elimBound_mono K hl
    have cmp := triple_compareProjection (a := 57) (b := 9) (w := 0) (z := v) ph
      (fun σ h => hf.zero σ h.1.1.1) (fun σ h => h.1.2) (by simp) hvK (hr.trans hKr)
      (fun i hi => (cl_le_C hi).trans hKr) hl hdQ
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul he he)).trans hq.elim)
    have flag : ∀ σ, (H1 σ ∧ IsFlag (σ.arrays 1 74)
        (toLex (projectionNum (cv (latC s x r)) l 0) <
          toLex (projectionNum (cv (latC s x r)) l v))) →
        (Term.var 74).val Q base σ = if 0 < piC s x r v then 1 else 0 := by
      intro σ h
      rw [Term.val_var]
      have h' := h.2.congr (centerProjection_lt_iff (s := s) (x := x) (r := r))
      rw [piC_zero] at h'
      exact isFlag_val h'
    let H2 := fun σ => H1 σ ∧ IsFlag (σ.arrays 1 74)
      (toLex (projectionNum (cv (latC s x r)) l 0) < toLex (projectionNum (cv (latC s x r)) l v))
    have pos : 0 < piC s x r v → Triple Q base (.seq (copyCommand 9 58) (boxRows 50)) H2
        (fun σ => G σ ∧ CutList 50 0 (c + 2 * d) f0
          (fun e => P e ∨ PositiveCut s x r v e) σ) (d * 100 + boxRowsCost d + 60) := by
      intro hp
      let F := fun σ => (G σ ∧ CutList 50 0 c f0 P σ) ∧ Slot d 9 v σ
      have cp := triple_copy (Q := Q) (base := base) (F := F) (a := 9) (b := 58) (w := v)
        ((hHv 70 (hf.vars 70 (by omega)) (by decide)).and (varStable_slot _ _ _))
        ((hHa 58 (hf.arrays 58 (by omega)) (by decide)).and (arrayStable_slot (by decide) _))
        (fun σ h => hf.proj.dim σ h.1.1) (fun σ h => h.2) (by omega)
      let G' := fun σ => (G σ ∧ Slot d 9 v σ) ∧ Slot d 58 v σ
      have ri : RowInput (latC s x r) 50 l (c0B d * r) v Q base G' :=
        ⟨fun σ h => hf.proj.dim σ h.1.1, fun σ h => h.2, fun σ h => hf.level σ h.1.1,
          fun σ h => hf.radius σ h.1.1, fun σ h => hf.flags σ h.1.1,
          fun k hk => ((hf.vars k (by omega)).and (varStable_slot _ _ _)).and
            (varStable_slot _ _ _),
          ((hf.arrays 50 (by omega)).and (arrayStable_slot (by decide) _)).and
            (arrayStable_slot (by decide) _)⟩
      have rows := triple_boxRows (s := 0) (c := c) (f0 := f0) (P := P) ri (by omega)
        (by have := Nat.mul_le_mul_right d (show l + 1 ≤ d + 1 by omega); nlinarith)
        (by have : c0B d * r ≤ K := (Nat.mul_le_mul_right _ (by unfold kRho; omega)); omega)
        (by rw [Nat.zero_add]; exact hcap)
      have cp' := cp.mono (fun σ h => h)
        (fun σ h => (⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩ : G' σ ∧ CutList 50 0 c f0 P σ)) le_rfl
      refine (cp'.seq rows).mono (fun σ h => h.1.1)
        (fun σ h => ⟨h.1.1.1, h.2.mono le_rfl fun e => or_congr_right ⟨fun he =>
          ⟨hmem, hp, he⟩, fun he => he.2.2⟩⟩) (by omega)
    have hz : ∀ σ, H2 σ → (Term.var 74).val Q base σ = if 0 < piC s x r v then 1 else 0 :=
      fun σ h => flag σ h
    have inner := Triple.cond_prop (T := d * 100 + boxRowsCost d + 60) hz pos (fun hp =>
      Triple.skip_of fun σ h => ⟨h.1.1.1.1, h.1.1.1.2.mono (by omega) fun e =>
        ⟨fun h' => Or.inl h', fun h' => h'.elim id fun h'' => absurd h''.2.1 hp⟩⟩)
    refine (cmp.seq inner).mono (fun _ h => h) (fun _ h => h) ?_
    simp only [T0, Term.toExpression_var, Expression.length]
    omega
  have no : v ∉ latC s x r → Triple Q base .skip H1
      (fun σ => G σ ∧ CutList 50 0 (c + 2 * d) f0 (fun e => P e ∨ PositiveCut s x r v e) σ)
      T0 := fun hn => Triple.skip_of fun σ h => ⟨h.1.1.1, h.1.1.2.mono (by omega) fun e =>
        ⟨fun h' => Or.inl h', fun h' => h'.elim id fun h'' => absurd h''.1 hn⟩⟩
  have outer := Triple.cond_prop (T := T0) he1 yes no
  refine (ch.seq outer).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [positiveCost, T0, Term.toExpression_eq, Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
