module

public import B0126.Split.Basic
public import B0126.Code.Relabel
public import B0073.Code.Contraction
public import B0083.DegreeReduction.Contraction

@[expose] public section

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

theorem load_contract_eq_sum {M M' : B0073.Network} {F J : Type*} (φ : M.E → Option M'.E)
    (C : List (M.Transmission F J)) (e : M'.E) :
    M'.load (C.flatMap (contractTransmission φ)) e =
      ∑ x ∈ Finset.univ.filter fun x => φ x = some e, M.load C x := by
  induction C with
  | nil => simp [load]
  | cons t C ih =>
    have h1 : M'.load (contractTransmission φ t) e = if φ t.edge = some e then 1 else 0 := by
      unfold contractTransmission
      cases hφ : φ t.edge <;> simp [load]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => φ x = some e), M.load (t :: C) x =
        ∑ x ∈ Finset.univ.filter (fun x => φ x = some e), M.load C x +
          if φ t.edge = some e then 1 else 0 := by
      simp only [load_cons]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [Finset.mem_filter]
    rw [List.flatMap_cons, load_append, ih, h1, h2, add_comm]

variable {N : B0073.Network} {k n : ℕ}

def splitVertexMap : SplitVertex N k n → N.V
  | .inl v => v
  | .inr (.inl (e, _)) => (N.ends e).1
  | .inr (.inr (i, _, true)) => N.src i
  | .inr (.inr (i, _, false)) => N.snk i

def splitEdgeMap : SplitEdge N k n → Option N.E
  | .inl (e, _, false) => some e
  | .inl (_, _, true) => none
  | .inr _ => none

theorem splitEdgeMap_ends (x : SplitEdge N k n) (e : N.E) (h : splitEdgeMap x = some e) :
    N.ends e = (splitVertexMap (splitEnds N k n x).1, splitVertexMap (splitEnds N k n x).2) := by
  rcases x with ⟨e', j, _ | _⟩ | ⟨i, a, b⟩
  · simp only [splitEdgeMap, Option.some.injEq] at h
    subst h
    rfl
  · simp [splitEdgeMap] at h
  · simp [splitEdgeMap] at h

theorem splitEdgeMap_none (x : SplitEdge N k n) (h : splitEdgeMap x = none) :
    splitVertexMap (splitEnds N k n x).1 = splitVertexMap (splitEnds N k n x).2 := by
  rcases x with ⟨e', j, _ | _⟩ | ⟨i, a, _ | _⟩
  · simp [splitEdgeMap] at h
  · rfl
  · rfl
  · rfl

theorem card_filter_splitEdgeMap_le (hn : 0 < n) (e : N.E) :
    (Finset.univ.filter fun x : SplitEdge N k n => splitEdgeMap x = some e).card ≤ n := by
  let g : SplitEdge N k n → Fin n := fun x => Sum.elim (fun p => p.2.1) (fun _ => ⟨0, hn⟩) x
  calc (Finset.univ.filter fun x : SplitEdge N k n => splitEdgeMap x = some e).card
      ≤ (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_le_card_of_injOn g (by intro x _; exact Finset.mem_univ _) ?_
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        rcases x with ⟨e₁, j₁, _ | _⟩ | ⟨i₁, a₁, b₁⟩ <;>
          rcases y with ⟨e₂, j₂, _ | _⟩ | ⟨i₂, a₂, b₂⟩ <;>
          simp_all [splitEdgeMap, g]
    _ = n := by simp

theorem achievesRate_of_splitNetwork (hcap : ∀ e, N.cap e = 1) (hn : 0 < n) {K : Type*}
    [Field K] {a b : ℕ} (h : (splitNetwork N k n).AchievesRate K a b) :
    N.AchievesRate K (k * a) (n * b) := by
  obtain ⟨C, hC, hload⟩ := h
  have hC' : N.IsLinearCode (fun j : (N.S × Fin k) × Fin a => j.1.1)
      (C.flatMap (contractTransmission splitEdgeMap)) :=
    isLinearCode_contract (ψ := splitVertexMap) (fun x e h => splitEdgeMap_ends x e h)
      (fun x h => splitEdgeMap_none x h) (fun _ => rfl) (fun _ => rfl) hC
  let σ : (N.S × Fin k) × Fin a ≃ N.S × Fin (k * a) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  refine ⟨(C.flatMap (contractTransmission splitEdgeMap)).map (relabelTransmission σ),
    isLinearCode_relabel (owner := fun j : (N.S × Fin k) × Fin a => j.1.1) (owner' := Prod.fst)
      σ (fun _ => rfl) hC', fun e => ?_⟩
  rw [load_relabel, load_contract_eq_sum, hcap, one_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x : SplitEdge N k n => splitEdgeMap x = some e),
        (splitNetwork N k n).load C x
      ≤ (Finset.univ.filter fun x : SplitEdge N k n => splitEdgeMap x = some e).card • b :=
        Finset.sum_le_card_nsmul _ _ _ fun x _ => by simpa using hload x
    _ ≤ n * b := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_splitEdgeMap_le hn e)

theorem linearCodingCapacity_splitNetwork_le (hcap : ∀ e, N.cap e = 1) (hn : 0 < n)
    (K : Type*) [Field K] :
    (k : ℝ≥0∞) * (splitNetwork N k n).linearCodingCapacity K ≤
      n * N.linearCodingCapacity K := by
  have key : ∀ a b, 0 < b → (splitNetwork N k n).AchievesRate K a b →
      (k : ℝ≥0∞) * ((a : ℝ≥0∞) / b) ≤ n * N.linearCodingCapacity K := by
    intro a b hb h
    have hach := achievesRate_of_splitNetwork hcap hn h
    have hnb : 0 < n * b := Nat.mul_pos hn hb
    have hle : ((k * a : ℕ) : ℝ≥0∞) / ((n * b : ℕ) : ℝ≥0∞) ≤ N.linearCodingCapacity K := by
      unfold linearCodingCapacity
      exact le_iSup₂_of_le (k * a) (n * b) (le_iSup₂_of_le hnb hach le_rfl)
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : (n : ℝ≥0∞) * (((k * a : ℕ) : ℝ≥0∞) / ((n * b : ℕ) : ℝ≥0∞)) =
        k * ((a : ℝ≥0∞) / b) := by
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_div_assoc (n : ℝ≥0∞),
        ENNReal.mul_div_mul_left _ _ hn0 (ENNReal.natCast_ne_top n), mul_div_assoc]
    rw [← heq]
    exact mul_le_mul_right hle _
  calc (k : ℝ≥0∞) * (splitNetwork N k n).linearCodingCapacity K
      = ⨆ (a : ℕ) (b : ℕ) (_ : 0 < b) (_ : (splitNetwork N k n).AchievesRate K a b),
          (k : ℝ≥0∞) * ((a : ℝ≥0∞) / b) := by
        unfold linearCodingCapacity
        simp only [ENNReal.mul_iSup]
    _ ≤ n * N.linearCodingCapacity K :=
        iSup_le fun a => iSup_le fun b => iSup_le fun hb => iSup_le fun h => key a b hb h

end Network

end B0126
