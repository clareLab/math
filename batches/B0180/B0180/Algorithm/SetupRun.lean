module

public import B0180.Algorithm.SetupMain

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

def setupCost (d n r capN capD capL : ℕ) := headCost d + positiveStageCost d r + listCost n +
  (50 + nNb d * (47 + neighborStepCost d r capD capN)) + 100 + descentCost d d capL

theorem triple_setupCommand (hj : j ≤ K) (hx : x ∈ cent s K j) {θ Y H W N capN : ℕ}
    {capU cap : ℕ → ℕ} (hn : SetupNumbers s K j x Q base θ Y H W N capN capU cap) :
    Triple Q base setupCommand (BlockInput s K j x)
      (SetupOutput s K j x (BlockFrame s K j x) (radiusMultiplier d * scl K j) N W)
      (setupCost d n (scl K j) capN (capU d) (cap (levC s x (scl K j)))) := by
  classical
  have hb := hn.sizes
  have hq := hn.lattice
  let f0 : ℕ → Cut d := fun _ => (0, 0, 0)
  let cP := 2 * d * positiveCount d (scl K j)
  have head := triple_setupHead (s := s) (K := K) (j := j) (x := x) hb hn.constants hn.flags
  have pos := triple_positivePhase (positiveSetup_state (s := s) (K := K) (j := j) (x := x) hb)
    hb (cent_spec hx).1 (one_le_scl K j) hq hn.positive f0
  have lst := triple_listCommand (listInput_state (s := s) (K := K) (j := j) (x := x)
    (c := cP) (f0 := f0) (P := (· ∈ positiveBoxes s x (scl K j))) hb) hx hn.pairs
  have rest : Triple Q base (.seq neighborLoop (.seq descentPrep descentCommand))
      (fun σ => (SetupState s K j x σ ∧ CutList 50 0 cP f0 (· ∈ positiveBoxes s x (scl K j)) σ) ∧
        CenterListBelow s K j x n σ)
      (SetupOutput s K j x (BlockFrame s K j x) (radiusMultiplier d * scl K j) N W)
      (50 + nNb d * (47 + neighborStepCost d (scl K j) (capU d) capN) + 100 +
        descentCost d d (cap (levC s x (scl K j)))) := by
    rintro σ ⟨⟨hS, hA⟩, g, m, h195, hmn, htab, hinj, hmem⟩
    have hgE : ∀ u < m, g u ∈ earlierCenters s K j x := fun u hu =>
      ((hmem (g u)).1 ⟨u, hu, rfl⟩).1
    have hmN : m ≤ nNb d := by
      have hsub : (range m).image g ⊆ earlierCenters s K j x := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
        exact hgE u (mem_range.1 hu)
      have hcard : ((range m).image g).card = m := by
        rw [card_image_of_injOn (fun u hu u' hu' he => hinj u (mem_range.1 hu) u'
          (mem_range.1 hu') he), card_range]
      have h1 := card_le_card hsub
      have h2 := card_earlierCenters_le hj hx
      omega
    have hmc : m * capN ≤ nNb d * capN := Nat.mul_le_mul_right _ hmN
    have hM : (cP + m * capN + 1) * (d + 2) ≤ Q :=
      (Nat.mul_le_mul_right _ (by omega)).trans hn.rows
    have lp := triple_neighborLoop (G := NeighborState s K j x g m) (f0 := f0)
      (P0 := (· ∈ positiveBoxes s x (scl K j))) (cP := cP) (stepFrame_state hb)
      (fun σ h => h.2) (neighborState_var (by unfold SetupVar; omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)) hb hq hj hx hmn hgE hn.shift
      (fun u hu => hn.upper (g u) (hgE u hu)) hn.boxes hn.boxRows hn.neighbor hM
    have lp' := lp.mono (R' := fun σ => NeighborState s K j x g m σ ∧
        CutList 50 0 (cP + m * capN) f0 (· ∈ blockCuts s K j x) σ) (fun _ h => h)
      (fun σ h => ⟨h.1, h.2.mono le_rfl fun e => by
        rw [blockCuts, mem_latticeCuts_iff]
        refine or_congr_right ⟨fun ⟨u, hu, he⟩ => ⟨g u, hgE u hu, he⟩, fun ⟨y, hy, he⟩ => ?_⟩
        obtain ⟨u, hu, hgu⟩ := (hmem y).2 ⟨hy, y.2⟩
        exact ⟨u, hu, by rw [hgu]; exact he⟩⟩) le_rfl
    have pr := triple_descentPrep (Q := Q) (base := base) (s := s) (K := K) (j := j) (x := x)
      (g := g) (m := m) (c := cP + m * capN)
      (f0 := f0) (A := blockCuts s K j x) (cap := cap) (by have := hn.start; omega)
    have ds := triple_descent (descentFrame_ready hb) hn.descent
    obtain ⟨hpost, hcost⟩ := (lp'.seq (pr.seq ds)) σ ⟨⟨⟨hS, htab⟩, h195⟩, hA⟩
    refine ⟨setupOutput_of_done hn.descent hn.values hn.records hpost, hcost.trans ?_⟩
    have h1 : m * (47 + neighborStepCost d (scl K j) (capU d) capN) ≤
        nNb d * (47 + neighborStepCost d (scl K j) (capU d) capN) := Nat.mul_le_mul_right _ hmN
    have h2 : descentCost d (levC s x (scl K j)) (cap (levC s x (scl K j))) ≤
        descentCost d d (cap (levC s x (scl K j))) := by
      unfold descentCost
      have hl : levC s x (scl K j) ≤ d := lev_le_d _ _
      have := Nat.mul_le_mul_right (47 + stepCost d (cap (levC s x (scl K j)))) hl
      omega
    omega
  refine (head.seq (pos.seq (lst.seq rest))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [setupCost]
  omega

end B0180.Ram
