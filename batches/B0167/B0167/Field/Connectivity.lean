module

public import B0167.Field.ReducedProfile

@[expose] public section

namespace B0167

open Finset Real B0118

noncomputable section

variable {n : ℕ}

theorem eq_of_edgeEnergy_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) {g : Fin n → ℝ} (h : edgeEnergy w g = 0) (u v : Fin n) :
    g u = g v := by
  have hc' : (SimpleGraph.fromRel fun i j => w i j ≠ 0).Connected := hc
  obtain ⟨p⟩ := hc'.preconnected u v
  have h1 := abs_sub_le_length_mul_sqrt hw g p
  rw [h, mul_zero, Real.sqrt_zero, mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

theorem isConnectedWeight_of_edgeEnergy {m : ℕ} {v : Matrix (Fin m) (Fin m) ℝ}
    (_hv : IsWeight v) (hm : 1 ≤ m)
    (h : ∀ g : Fin m → ℝ, edgeEnergy v g = 0 → ∀ u u', g u = g u') : IsConnectedWeight v := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  unfold IsConnectedWeight
  refine ⟨fun u u' => ?_⟩
  by_contra hnr
  set G := SimpleGraph.fromRel fun i j => v i j ≠ 0 with hG
  set g : Fin m → ℝ := fun z => if G.Reachable u z then 1 else 0 with hg
  have hE : edgeEnergy v g = 0 := by
    unfold edgeEnergy
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hxy
    · by_cases hv0 : v x y = 0
      · rw [hv0, zero_mul]
      · have hadj : G.Adj x y := by
          rw [hG, SimpleGraph.fromRel_adj]
          exact ⟨ne_of_lt hxy, Or.inl hv0⟩
        have hiff : G.Reachable u x ↔ G.Reachable u y :=
          ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
        have : g x = g y := by
          simp only [hg]
          by_cases hr : G.Reachable u x
          · rw [ite_eq_left hr, ite_eq_left (hiff.1 hr)]
          · rw [ite_eq_right hr, ite_eq_right fun h' => hr (hiff.2 h')]
        rw [this, sub_self]
        ring
    · rfl
  have h1 := h g hE u u'
  simp only [hg] at h1
  rw [ite_eq_left (SimpleGraph.Reachable.refl u), ite_eq_right hnr] at h1
  exact one_ne_zero h1

theorem isConnectedWeight_reducedWeight {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) (hb1 : 1 ≤ b) :
    IsConnectedWeight (reducedWeight w B hb) := by
  have hs : ∀ i j, reducedWeight w B hb i j = reducedWeight w B hb j i := fun i j =>
    (isWeight_kronReduction hw B).1.apply _ _
  have hv : IsWeight (reducedWeight w B hb) := by
    refine ⟨Matrix.IsSymm.ext fun i j => hs j i, fun i => ?_, fun i j =>
      (isWeight_kronReduction hw B).2.2 _ _⟩
    exact (isWeight_kronReduction hw B).2.1 _
  refine isConnectedWeight_of_edgeEnergy hv hb1 fun g hg u u' => ?_
  obtain ⟨G, hGB, hGE⟩ := exists_extension_eliminateList hw
    ((List.finRange n).filter (· ∉ B)) (extendFrom B hb g)
  have hws : ∀ i j, w i j = w j i := fun i j => hw.1.apply j i
  have h0 : edgeEnergy w G = 0 := by
    rw [← dirichletEnergy_eq_edgeEnergy hws, ← hGE]
    have := dirichletEnergy_kronReduction_extendFrom hw hb g
    unfold kronReduction at this
    rw [this, hg]
  have hval : ∀ i, g i = G (B.orderEmbOfFin hb i) := fun i => by
    rw [hGB _ ((mem_filter_finRange_iff B _).not.2 (not_not.2 (B.orderEmbOfFin_mem hb i))),
      extendFrom_orderEmbOfFin]
  rw [hval u, hval u']
  exact eq_of_edgeEnergy_eq_zero hw hc h0 _ _

end

end B0167
