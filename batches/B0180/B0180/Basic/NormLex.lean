module

public import B0041.Basic.Vec
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find

@[expose] public section

open B0041

namespace B0180

open Finset

variable {d : ℕ}

theorem ofLex_min'_mem {S : Finset (Fin d → ℤ)} (hS : (S.map toLex.toEmbedding).Nonempty) :
    ofLex ((S.map toLex.toEmbedding).min' hS) ∈ S := by
  obtain ⟨u, hu, hux⟩ := mem_map.1 (min'_mem _ hS)
  rw [← hux]
  exact hu

theorem exists_nrm_eq {P : (Fin d → ℤ) → Prop} (h : ∃ u, P u) : ∃ N, ∃ u, P u ∧ nrm u = N := by
  obtain ⟨u, hu⟩ := h
  exact ⟨nrm u, u, hu, rfl⟩

open Classical in
noncomputable def minNormLex (P : (Fin d → ℤ) → Prop) : Fin d → ℤ :=
  if h : ∃ u, P u then
    ofLex ((((box (Nat.find (exists_nrm_eq h))).filter P).map toLex.toEmbedding).min'
      (by
        obtain ⟨u, hu, hN⟩ := Nat.find_spec (exists_nrm_eq h)
        exact ⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_box.2 hN.le, hu⟩)⟩))
  else 0

theorem min'_spec_of {P : (Fin d → ℤ) → Prop} {inst : DecidablePred P} {N : ℕ}
    (hN : ∀ v, P v → N ≤ nrm v)
    (hS : (((box N).filter P).map toLex.toEmbedding).Nonempty) :
    P (ofLex ((((box N).filter P).map toLex.toEmbedding).min' hS)) ∧
      (∀ v, P v → nrm (ofLex ((((box N).filter P).map toLex.toEmbedding).min' hS)) ≤ nrm v) ∧
      ∀ v, P v → nrm v ≤ nrm (ofLex ((((box N).filter P).map toLex.toEmbedding).min' hS)) →
        toLex (ofLex ((((box N).filter P).map toLex.toEmbedding).min' hS)) ≤ toLex v := by
  have hm := mem_filter.1 (ofLex_min'_mem hS)
  have hmN := mem_box.1 hm.1
  refine ⟨hm.2, fun v hv => hmN.trans (hN v hv), fun v hv hle => ?_⟩
  exact min'_le _ _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_box.2 (hle.trans hmN), hv⟩))

open Classical in
theorem minNormLex_spec {P : (Fin d → ℤ) → Prop} (h : ∃ u, P u) :
    P (minNormLex P) ∧ (∀ v, P v → nrm (minNormLex P) ≤ nrm v) ∧
      ∀ v, P v → nrm v ≤ nrm (minNormLex P) → toLex (minNormLex P) ≤ toLex v := by
  unfold minNormLex
  rw [dite_eq_left h]
  exact min'_spec_of (fun v hv => Nat.find_min' (exists_nrm_eq h) ⟨v, hv, rfl⟩) _

end B0180
