module

public import B0180.Algorithm.PositivePhase
public import B0180.Algorithm.CenterList

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base r : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def shiftTerm : Term := 0 - .get 56 (.var 70) - .get 9 (.var 70)

def neighborBody : Command :=
  .seq orbitMapCommand
    (.cond (Term.eq (.var 51) (.var 50)) (.seq (fillSlot 58 shiftTerm) (boxRows 51)) .skip)

structure NeighborFrame (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r b ρ : ℕ)
    (c : Fin d → ℤ) (Q base : ℕ) (G : State → Prop) : Prop where
  input : ∀ σ, G σ → BaseFrame s σ
  center : ∀ σ, G σ → σ.arrays 1 50 = x.1
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  shift : ∀ σ, G σ → Slot d 56 c σ
  level : ∀ σ, G σ → σ.arrays 1 191 = b
  radius : ∀ σ, G σ → σ.arrays 1 192 = c0B d * ρ
  flags : ∀ σ, G σ → PivFlags b (Piv (latC s x r) b) σ
  vars : ∀ k, (51 ≤ k ∧ k ≤ 56) ∨ k = 70 ∨ k = 150 ∨ k = 190 → VarStable G k
  arrays : ∀ b', b' = 51 ∨ b' = 58 → ArrayStable G b'

def NeighborCut (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r b ρ : ℕ) (c v : Fin d → ℤ)
    (e : Cut d) : Prop :=
  v ∈ latC s x r ∧ e ∈ boxA (latC s x r) b (c0B d * ρ) (-c - v)

def neighborCost (d r : ℕ) :=
  3000 + d * (900 + (3 * c0B d + 3 * c1B d) * r * 500) + d * 200 + boxRowsCost d

theorem triple_neighborBody {b ρ : ℕ} {c : Fin d → ℤ} (hf : NeighborFrame s x r b ρ c Q base G)
    (hb : Sizes d n Q base) (hx : DefectFree s x (aB d * r)) (hq : LatticeBounds d r Q)
    {v : Fin d → ℤ} (hv : v ∈ box ((3 * c0B d + 3 * c1B d) * r)) (hc : nrm c ≤ 3 * c1B d * r)
    (hbQ : (b + 1) * d < Q) (hρ : c0B d * ρ + 1 ≤ Q) {m : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} (hcap : (m + 2 * d + 1) * (d + 2) ≤ Q) :
    Triple Q base neighborBody (fun σ => (G σ ∧ CutList 51 0 m f0 P σ) ∧ Slot d 9 v σ)
      (fun σ => G σ ∧ CutList 51 0 (m + 2 * d) f0
        (fun e => P e ∨ NeighborCut s x r b ρ c v e) σ) (neighborCost d r) := by
  classical
  let W := (3 * c0B d + 3 * c1B d) * r
  have hWK : W ≤ kRho d * r := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have hKQ : 2 * (kRho d * r) + 1 ≤ Q := hq.radius
  have hdQ := hq.dim
  have hvW : nrm v ≤ W := mem_box.1 hv
  have hcW : 3 * c1B d * r ≤ kRho d * r := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  let H := fun σ => G σ ∧ CutList 51 0 m f0 P σ
  have hHv : ∀ k, VarStable G k → k ≠ 150 → VarStable H k := fun k hk h150 =>
    hk.and (varStable_cutList h150)
  have hHa : ∀ b', ArrayStable G b' → b' ≠ 51 → ArrayStable H b' := fun b' hb' h51 =>
    hb'.and (arrayStable_cutList h51)
  obtain ⟨fv, fa, fo⟩ := orbitMapCommand_frameRule (F := H)
    (hHv 51 (hf.vars 51 (by omega)) (by decide)) (hHv 52 (hf.vars 52 (by omega)) (by decide))
    (hHv 53 (hf.vars 53 (by omega)) (by decide)) (hHv 54 (hf.vars 54 (by omega)) (by decide))
    (hHv 55 (hf.vars 55 (by omega)) (by decide)) (hHv 56 (hf.vars 56 (by omega)) (by decide))
  have ch := ((triple_orbitMapCommand (s := s) (x := x) (w := v) (L := W) hb hq.four
    (by omega) (fun t => (natAbs_le_nrm v t).trans hvW)).frameRule fv fa fo).mono
    (P' := fun σ => H σ ∧ Slot d 9 v σ)
    (fun σ h => ⟨⟨hf.input σ h.1.1, h.2, hf.center σ h.1.1⟩, h.1⟩)
    (R' := fun σ => (H σ ∧ Slot d 9 v σ) ∧ σ.arrays 1 51 = ((orbitMap s x v).1 : ℤ))
    (fun σ h => ⟨⟨h.2, h.1.1.2.1⟩, h.1.2⟩) le_rfl
  let H1 := fun σ => (H σ ∧ Slot d 9 v σ) ∧ σ.arrays 1 51 = ((orbitMap s x v).1 : ℤ)
  have key : ((orbitMap s x v).1 : ℤ) = (x.1 : ℤ) ↔ v ∈ latC s x r := by
    rw [mem_latC_box hx hWK v hv]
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
  let T0 := d * 200 + boxRowsCost d + 200
  have yes : v ∈ latC s x r → Triple Q base (.seq (fillSlot 58 shiftTerm) (boxRows 51))
      H1 (fun σ => G σ ∧ CutList 51 0 (m + 2 * d) f0
        (fun e => P e ∨ NeighborCut s x r b ρ c v e) σ) T0 := by
    intro hmem
    let F := fun σ => (G σ ∧ CutList 51 0 m f0 P σ) ∧ Slot d 9 v σ
    have hval : ∀ σ, F σ → ∀ t : Fin d, σ.arrays 1 70 = t.1 →
        shiftTerm.val Q base σ = (-c - v) t := by
      intro σ h t h70
      obtain ⟨A, hA⟩ : ∃ A, A = 3 * c1B d * r := ⟨_, rfl⟩
      obtain ⟨W', hW'⟩ : ∃ W', W' = (3 * c0B d + 3 * c1B d) * r := ⟨_, rfl⟩
      have hct : |c t| ≤ (A : ℤ) := by
        rw [Int.abs_eq_natAbs, hA]
        exact_mod_cast (natAbs_le_nrm c t).trans hc
      have hvt : |v t| ≤ (W' : ℤ) := by
        rw [Int.abs_eq_natAbs, hW']
        exact_mod_cast (natAbs_le_nrm v t).trans hvW
      have hAQ : (A : ℤ) ≤ Q := by exact_mod_cast (show A ≤ Q by omega)
      have hAW : (W' : ℤ) + A ≤ Q := by exact_mod_cast (show W' + A ≤ Q by omega)
      obtain ⟨hc1, hc2⟩ := abs_le.1 hct
      obtain ⟨hv1, hv2⟩ := abs_le.1 hvt
      have g56 : (Term.get 56 (.var 70)).val Q base σ = c t :=
        val_get_slot (hf.shift σ h.1.1) h70 (by omega)
      have g9 : (Term.get 9 (.var 70)).val Q base σ = v t := val_get_slot h.2 h70 (by omega)
      have s1 := val_sub_int (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 0) g56
        (by rw [Nat.cast_zero, zero_sub, abs_neg]; exact hct.trans hAQ)
      have s2 := val_sub_int s1 g9
        (by rw [Nat.cast_zero, zero_sub, abs_le]; constructor <;> linarith)
      rw [show shiftTerm = 0 - .get 56 (.var 70) - .get 9 (.var 70) from rfl, s2]
      simp
    have fl := triple_fillSlot (Q := Q) (base := base) (F := F) (a := 58) (u := shiftTerm)
      (w := -c - v) ((hHv 70 (hf.vars 70 (by omega)) (by decide)).and (varStable_slot _ _ _))
      ((hHa 58 (hf.arrays 58 (by omega)) (by decide)).and (arrayStable_slot (by decide) _))
      (fun σ h => hf.dim σ h.1.1) hval (by omega)
    let G' := fun σ => (G σ ∧ Slot d 9 v σ) ∧ Slot d 58 (-c - v) σ
    have ri : RowInput (latC s x r) 51 b (c0B d * ρ) (-c - v) Q base G' :=
      ⟨fun σ h => hf.dim σ h.1.1, fun σ h => h.2, fun σ h => hf.level σ h.1.1,
        fun σ h => hf.radius σ h.1.1, fun σ h => hf.flags σ h.1.1,
        fun k hk => ((hf.vars k (by omega)).and (varStable_slot _ _ _)).and
          (varStable_slot _ _ _),
        ((hf.arrays 51 (by omega)).and (arrayStable_slot (by decide) _)).and
          (arrayStable_slot (by decide) _)⟩
    have rows := triple_boxRows (s := 0) (c := m) (f0 := f0) (P := P) ri (by omega) hbQ hρ
      (by rw [Nat.zero_add]; exact hcap)
    have fl' := fl.mono (R' := fun σ => G' σ ∧ CutList 51 0 m f0 P σ) (fun σ h => h)
      (fun σ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩) le_rfl
    refine (fl'.seq rows).mono (fun σ h => h.1)
      (fun σ h => ⟨h.1.1.1, h.2.mono le_rfl fun e => or_congr_right ⟨fun he =>
        ⟨hmem, he⟩, fun he => he.2⟩⟩) ?_
    simp only [T0, shiftTerm, Term.toExpression_sub, Term.toExpression_get,
      Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_systemCell,
      length_wrapExpression]
    omega
  have no : v ∉ latC s x r → Triple Q base .skip H1
      (fun σ => G σ ∧ CutList 51 0 (m + 2 * d) f0
        (fun e => P e ∨ NeighborCut s x r b ρ c v e) σ) T0 :=
    fun hn => Triple.skip_of fun σ h => ⟨h.1.1.1, h.1.1.2.mono (by omega) fun e =>
      ⟨fun h' => Or.inl h', fun h' => h'.elim id fun h'' => absurd h''.1 hn⟩⟩
  have outer := Triple.cond_prop (T := T0) he1 yes no
  refine (ch.seq outer).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [neighborCost, T0, W, Term.toExpression_eq, Term.toExpression_var,
    Expression.length]
  omega

end B0180.Ram
