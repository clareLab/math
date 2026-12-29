module

public import B0180.Center.Dup
public import B0180.Lattice.IntegerElim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} {s : Fin d → Equiv.Perm X} {x : X} {r : ℕ}

theorem mem_QC_iff_fixed {z : Fin d → ℤ} :
    z ∈ QC s x r ↔ nrm z ≤ c0B d * r ∧ redS (latC s x r) (levC s x r) z = z := by
  have h := secOK_C (s := s) x r
  refine ⟨fun hz => ⟨nrm_le_of_mem_QC hz, h.red_eq_self (mem_QC_iff.1 hz).1⟩, ?_⟩
  rintro ⟨hn, he⟩
  have hc := h.red_mem z
  rw [he] at hc
  exact mem_QC_iff.2 ⟨hc, fun t _ => (natAbs_le_nrm z t).trans hn⟩

theorem mem_QS_of_maximum (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)
    {z : Fin d → ℤ} (hz : z ∈ QC s x r)
    (hmax : ∀ w ∈ QC s x r, orbitMap s x w = orbitMap s x z → piC s x r w ≤ piC s x r z) :
    z ∈ QS s x r := by
  classical
  refine mem_filter.2 ⟨hz, ?_⟩
  rintro ⟨v, hv, hw⟩
  obtain ⟨hv', hp⟩ := mem_filter.1 hv
  obtain ⟨hn, hm⟩ := mem_filter.1 ((repOf_spec _ hr _).1 hv')
  have bound : nrm (z + v) ≤ 3 * c0B d * r := by
    have := mem_box.1 hn
    linarith [nrm_add_le z v, nrm_le_of_mem_QC hz]
  have hsub := (secOK_C (s := s) x r).red_sub (z + v)
  have e1 := (orbitMap_eq_of_nrm hx (nrm_le_three_of_mem_QC hw) bound).2 hsub.1
  have e2 := (orbitMap_eq_of_nrm hx bound (nrm_le_three_of_mem_QC hz)).2
    (by rw [add_sub_cancel_left]; exact hm)
  have hle := hmax _ hw (e1.trans e2)
  rw [piC_congr hsub, piC_add] at hle
  exact absurd hle (not_le.2 (lt_add_of_pos_right _ hp))

theorem mem_QS_iff_maximum (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) {z : Fin d → ℤ} :
    z ∈ QS s x r ↔ z ∈ QC s x r ∧
      ∀ w ∈ QC s x r, orbitMap s x w = orbitMap s x z → piC s x r w ≤ piC s x r z := by
  classical
  refine ⟨fun hz => ?_, fun h => mem_QS_of_maximum hx hr h.1 h.2⟩
  obtain ⟨hz', hnd⟩ := mem_filter.1 hz
  refine ⟨hz', fun w hw he => le_of_not_gt fun hlt => ?_⟩
  have hne : z ≠ w := fun e => (ne_of_lt hlt) (by rw [e])
  obtain ⟨-, v, hv, hp, hred⟩ := dup_witness hx hr hz' hw he.symm hne
  exact hnd ⟨v, mem_filter.2 ⟨hv, by rw [hp]; exact sub_pos.2 hlt⟩, by rw [hred]; exact hw⟩

def projectionNum (v : ℕ → Fin d → ℤ) (i : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun t => elimDen v i * elimNum v i z t

theorem projectionNum_spec {v : ℕ → Fin d → ℤ} {i : ℕ} (hg : HasPivots v i)
    (z : Fin d → ℤ) (t : Fin d) :
    El v i (toQ z) t = (projectionNum v i z t : ℚ) / (elimDen v i : ℚ) ^ 2 := by
  have hD : (elimDen v i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero v hg
  rw [El_toQ_eq v hg, Pi.smul_apply, smul_eq_mul, toQ_apply]
  unfold projectionNum
  push_cast
  field_simp

theorem projectionNum_lt_iff {v : ℕ → Fin d → ℤ} {i : ℕ} (hg : HasPivots v i)
    {z w : Fin d → ℤ} :
    toLex (projectionNum v i z) < toLex (projectionNum v i w) ↔
      toLex (El v i (toQ z)) < toLex (El v i (toQ w)) := by
  have hD : (elimDen v i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero v hg
  have hpos : (0 : ℚ) < (elimDen v i : ℚ) ^ 2 := by positivity
  change Pi.Lex (· < ·) (· < ·) _ _ ↔ Pi.Lex (· < ·) (· < ·) _ _
  have eq : ∀ j, El v i (toQ z) j = El v i (toQ w) j ↔
      projectionNum v i z j = projectionNum v i w j := by
    intro j
    rw [projectionNum_spec hg, projectionNum_spec hg, div_left_inj₀ hpos.ne']
    norm_cast
  have lt : ∀ j, El v i (toQ z) j < El v i (toQ w) j ↔
      projectionNum v i z j < projectionNum v i w j := by
    intro j
    rw [projectionNum_spec hg, projectionNum_spec hg, div_lt_div_iff_of_pos_right hpos]
    norm_cast
  exact ⟨fun ⟨j, h, h'⟩ => ⟨j, fun k hk => (eq k).2 (h k hk), (lt j).2 h'⟩,
    fun ⟨j, h, h'⟩ => ⟨j, fun k hk => (eq k).1 (h k hk), (lt j).1 h'⟩⟩

noncomputable def centerProjection (s : Fin d → Equiv.Perm X) (x : X) (r : ℕ) :=
  projectionNum (cv (latC s x r)) (levC s x r)

theorem centerProjection_lt_iff {z w : Fin d → ℤ} :
    toLex (centerProjection s x r z) < toLex (centerProjection s x r w) ↔
      piC s x r z < piC s x r w :=
  projectionNum_lt_iff (hasPivots_cv _ (fun _ hm => out_C hm))

end B0180
