module

public import B0074.Graph.Incidence
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0074

open Statements

abbrev Coordinates (k m : ℕ) := ZMod m × (Fin k → ZMod m)

namespace TriangleFreeGraph

variable {n k : ℕ} (B : TriangleFreeGraph n k)

theorem exists_isIncident_ne_ne (v : Fin n) (e f : Fin k) :
    ∃ g, IsIncident B.tail B.head v g ∧ g ≠ e ∧ g ≠ f := by
  have h3 := B.three_le_degree v
  unfold degree at h3
  have h1 := Finset.pred_card_le_card_erase
    (s := Finset.univ.filter fun g => B.tail g = v ∨ B.head g = v) (a := e)
  have h2 := Finset.pred_card_le_card_erase
    (s := (Finset.univ.filter fun g => B.tail g = v ∨ B.head g = v).erase e) (a := f)
  have hc : 0 < (((Finset.univ.filter fun g => B.tail g = v ∨ B.head g = v).erase e).erase
      f).card := by
    omega
  obtain ⟨g, hg⟩ := Finset.card_pos.1 hc
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  exact ⟨g, hg.2.2, hg.2.1, hg.1⟩

theorem exists_isIncident (v : Fin n) : ∃ e, IsIncident B.tail B.head v e := by
  have h3 := B.three_le_degree v
  unfold degree at h3
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega :
    0 < (Finset.univ.filter fun g => B.tail g = v ∨ B.head g = v).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
  exact ⟨g, hg⟩

noncomputable def baseEdge (v : Fin n) : Fin k :=
  (B.exists_isIncident v).choose

theorem baseEdge_isIncident (v : Fin n) : IsIncident B.tail B.head v (B.baseEdge v) :=
  (B.exists_isIncident v).choose_spec

def sign (m : ℕ) (v : Fin n) (e : Fin k) : ZMod m :=
  (incidence B.tail B.head v e : ZMod m)

theorem sign_mul_self (m : ℕ) {v : Fin n} {e : Fin k} (he : IsIncident B.tail B.head v e) :
    B.sign m v e * B.sign m v e = 1 := by
  unfold sign
  rw [← Int.cast_mul, incidence_mul_self B.loopless he, Int.cast_one]

variable {m : ℕ} (c : Fin n → ZMod m)

noncomputable def edgeVector (v : Fin n) (e : Fin k) : Coordinates k m :=
  if e = B.baseEdge v then
    B.sign m v e • (c v, fun f => if f = B.baseEdge v then 0 else -B.sign m v f)
  else (0, Pi.single e 1)

theorem edgeVector_fst_of_ne {v : Fin n} {e : Fin k} (he : e ≠ B.baseEdge v) :
    (B.edgeVector c v e).1 = 0 := by
  simp [edgeVector, he]

theorem edgeVector_snd_of_ne {v : Fin n} {e : Fin k} (he : e ≠ B.baseEdge v) (g : Fin k) :
    (B.edgeVector c v e).2 g = if g = e then 1 else 0 := by
  simp [edgeVector, he, Pi.single_apply]

theorem edgeVector_fst_baseEdge (v : Fin n) :
    (B.edgeVector c v (B.baseEdge v)).1 = B.sign m v (B.baseEdge v) * c v := by
  simp [edgeVector]

theorem edgeVector_snd_baseEdge (v : Fin n) (g : Fin k) :
    (B.edgeVector c v (B.baseEdge v)).2 g =
      B.sign m v (B.baseEdge v) * (if g = B.baseEdge v then 0 else -B.sign m v g) := by
  simp [edgeVector]

theorem sum_sign_smul_edgeVector (v : Fin n) :
    ∑ e, B.sign m v e • B.edgeVector c v e = (c v, 0) := by
  have hs := B.sign_mul_self m (B.baseEdge_isIncident v)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (B.baseEdge v))]
  refine Prod.ext ?_ (funext fun g => ?_)
  · rw [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, edgeVector_fst_baseEdge,
      Finset.sum_eq_zero fun e he => by
        rw [Prod.smul_fst, B.edgeVector_fst_of_ne c (Finset.ne_of_mem_erase he), smul_zero]]
    simp only [smul_eq_mul, add_zero]
    linear_combination c v * hs
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Prod.smul_snd,
      Pi.smul_apply, edgeVector_snd_baseEdge, smul_eq_mul]
    rw [Finset.sum_congr rfl fun e he => by
      rw [Prod.smul_snd, Pi.smul_apply, B.edgeVector_snd_of_ne c (Finset.ne_of_mem_erase he),
        smul_eq_mul, mul_ite, mul_one, mul_zero]]
    rw [Finset.sum_ite_eq]
    by_cases hg : g = B.baseEdge v
    · simp [hg]
    · have hmem : g ∈ Finset.univ.erase (B.baseEdge v) :=
        Finset.mem_erase.2 ⟨hg, Finset.mem_univ _⟩
      simp only [hmem, hg, ↓reduceIte, Pi.zero_apply]
      linear_combination (-B.sign m v g) * hs

theorem fst_eq_of_eq {a a' j j' : ZMod m} {x y : Coordinates k m}
    (heq : ((a, 0) : Coordinates k m) + j • x = (a', 0) + j' • y) :
    a + j * x.1 = a' + j' * y.1 := by
  simpa using congrArg Prod.fst heq

theorem snd_eq_of_eq {a a' j j' : ZMod m} {x y : Coordinates k m}
    (heq : ((a, 0) : Coordinates k m) + j • x = (a', 0) + j' • y) (g : Fin k) :
    j * x.2 g = j' * y.2 g := by
  simpa using congrArg (fun z : Coordinates k m => z.2 g) heq

theorem eq_of_add_smul_edgeVector {v : Fin n} {e : Fin k} {a a' j j' : ZMod m}
    (heq : ((a, 0) : Coordinates k m) + j • B.edgeVector c v e =
      (a', 0) + j' • B.edgeVector c v e) : a = a' ∧ j = j' := by
  have h1 := fst_eq_of_eq heq
  by_cases hb : e = B.baseEdge v
  · subst hb
    obtain ⟨g, hg, hgb, -⟩ := B.exists_isIncident_ne_ne v (B.baseEdge v) (B.baseEdge v)
    have h2 := snd_eq_of_eq heq g
    rw [edgeVector_snd_baseEdge, ite_eq_right hgb] at h2
    rw [edgeVector_fst_baseEdge] at h1
    have hsb := B.sign_mul_self m (B.baseEdge_isIncident v)
    have hsg := B.sign_mul_self m hg
    have hj : j = j' := by
      linear_combination (-(B.sign m v (B.baseEdge v) * B.sign m v g)) * h2 -
        (j - j') * B.sign m v g * B.sign m v g * hsb - (j - j') * hsg
    subst hj
    exact ⟨by linear_combination h1, rfl⟩
  · have h2 := snd_eq_of_eq heq e
    rw [B.edgeVector_snd_of_ne c hb, ite_eq_left rfl] at h2
    rw [B.edgeVector_fst_of_ne c hb] at h1
    exact ⟨by linear_combination h1, by linear_combination h2⟩

theorem eq_zero_of_eq_add_smul {v : Fin n} {e : Fin k} {a a' j' : ZMod m}
    (heq : ((a, 0) : Coordinates k m) = (a', 0) + j' • B.edgeVector c v e) :
    a = a' ∧ j' = 0 := by
  obtain ⟨h1, h2⟩ := B.eq_of_add_smul_edgeVector c (a := a) (a' := a') (j := 0) (j' := j')
    (by rw [zero_smul, add_zero]; exact heq)
  exact ⟨h1, h2.symm⟩

theorem eq_zero_of_add_smul_eq {v : Fin n} {e : Fin k} {a a' j : ZMod m}
    (heq : ((a, 0) : Coordinates k m) + j • B.edgeVector c v e = (a', 0)) :
    a = a' ∧ j = 0 := by
  obtain ⟨h1, h2⟩ := B.eq_zero_of_eq_add_smul c heq.symm
  exact ⟨h1.symm, h2⟩

theorem eq_zero_of_baseEdge {v : Fin n} {f : Fin k}
    (hfb : f ≠ B.baseEdge v) {a a' j j' : ZMod m}
    (heq : ((a, 0) : Coordinates k m) + j • B.edgeVector c v (B.baseEdge v) =
      (a', 0) + j' • B.edgeVector c v f) : j = 0 ∧ j' = 0 ∧ a = a' := by
  obtain ⟨g, hg, hgb, hgf⟩ := B.exists_isIncident_ne_ne v (B.baseEdge v) f
  have h1 := fst_eq_of_eq heq
  have h2 := snd_eq_of_eq heq g
  have h3 := snd_eq_of_eq heq f
  rw [edgeVector_snd_baseEdge, ite_eq_right hgb, B.edgeVector_snd_of_ne c hfb,
    ite_eq_right hgf] at h2
  rw [edgeVector_snd_baseEdge, ite_eq_right hfb, B.edgeVector_snd_of_ne c hfb,
    ite_eq_left rfl] at h3
  rw [edgeVector_fst_baseEdge, B.edgeVector_fst_of_ne c hfb] at h1
  have hsb := B.sign_mul_self m (B.baseEdge_isIncident v)
  have hsg := B.sign_mul_self m hg
  have hj : j = 0 := by
    linear_combination (-(B.sign m v (B.baseEdge v) * B.sign m v g)) * h2 -
      j * B.sign m v g * B.sign m v g * hsb - j * hsg
  subst hj
  refine ⟨rfl, by linear_combination -h3, by linear_combination h1⟩

theorem eq_zero_of_ne {v : Fin n} {e f : Fin k} (hef : e ≠ f) {a a' j j' : ZMod m}
    (heq : ((a, 0) : Coordinates k m) + j • B.edgeVector c v e =
      (a', 0) + j' • B.edgeVector c v f) : j = 0 ∧ j' = 0 ∧ a = a' := by
  by_cases heb : e = B.baseEdge v
  · subst heb
    exact B.eq_zero_of_baseEdge c (Ne.symm hef) heq
  by_cases hfb : f = B.baseEdge v
  · subst hfb
    obtain ⟨h1, h2, h3⟩ := B.eq_zero_of_baseEdge c heb heq.symm
    exact ⟨h2, h1, h3.symm⟩
  have h1 := fst_eq_of_eq heq
  have h2 := snd_eq_of_eq heq e
  have h3 := snd_eq_of_eq heq f
  rw [B.edgeVector_snd_of_ne c heb, ite_eq_left rfl, B.edgeVector_snd_of_ne c hfb,
    ite_eq_right hef] at h2
  rw [B.edgeVector_snd_of_ne c heb, ite_eq_right (Ne.symm hef), B.edgeVector_snd_of_ne c hfb,
    ite_eq_left rfl] at h3
  rw [B.edgeVector_fst_of_ne c heb, B.edgeVector_fst_of_ne c hfb] at h1
  exact ⟨by linear_combination h2, by linear_combination -h3, by linear_combination h1⟩

end TriangleFreeGraph

end B0074
