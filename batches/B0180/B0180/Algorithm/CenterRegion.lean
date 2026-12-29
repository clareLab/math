module

public import B0180.Algorithm.RegionSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r A B : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

def centerRegion := Command.seq (.seq centerReduction regionSetup) regionCommand

def centerRegionCost (d n r B : ℕ) :=
  centerReductionCost d r B + (650 + d * 900) + regionCost d n r

theorem triple_centerRegion (hf : RegionInput s x r B F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (h1 : 2 * r ≤ B) (h2 : c0B d * r ≤ B)
    (hl : LatticeBounds d r Q) (hq : ReductionSizes d B Q) :
    Triple Q base centerRegion F
      (fun σ => RegionReady s x r B F σ ∧ RegionTable s x r σ) (centerRegionCost d n r B) := by
  have red := triple_centerReduction hf.toCenterSetup hb hx hl hq (by omega) h1
  have prep := triple_regionSetup hf hb hr hl hq
  exact (red.seq prep).seq (triple_region (regionReady_frame hf) (regionReady_projection hf hb)
    hb hr h2 hl hq)

omit [NeZero d] in
theorem regionCost_le_sq (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) :
    regionCost d n r ≤ regionCost d 1 1 * n ^ 2 := by
  have h : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right hr hd
  have hrn := h.trans hn
  have hn' := hr.trans hrn
  have hn2 := Nat.le_mul_self n
  have hN := (boxCount_le_mul d (c0B d) hr).trans (Nat.mul_le_mul_left _ hn)
  have ht : regionTestCost d r + regionCompareCost d + 220 ≤
      (regionTestCost d 1 + regionCompareCost d + 220) * n := by
    unfold regionTestCost
    nlinarith [Nat.mul_le_mul_left (regionCompareCost d) hn',
      Nat.mul_le_mul_left (d * c0B d * 500) hrn, Nat.mul_le_mul_left d hn']
  have hu := Nat.mul_le_mul hN ht
  unfold regionCost fiberCost
  rw [sq, Nat.mul_one (c0B d), Nat.add_mul _ _ (n * n)]
  conv_rhs => rhs; rw [Nat.add_mul]
  refine Nat.add_le_add (by nlinarith) (Nat.add_le_add (by nlinarith) ?_)
  exact hu.trans (le_of_eq (by ring))

omit [NeZero d] in
theorem centerRegionCost_le_sq (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) (A : ℕ) :
    centerRegionCost d n r (A * r) ≤ centerRegionCost d 1 1 A * n ^ 2 := by
  have hn' := (Nat.one_le_pow d r hr).trans hn
  unfold centerRegionCost
  rw [Nat.add_mul _ _ (n ^ 2), Nat.add_mul _ _ (n ^ 2)]
  exact Nat.add_le_add (Nat.add_le_add (centerReductionCost_le d A hd hr hn)
    (Nat.le_mul_of_pos_right _ (pow_pos hn' _))) (regionCost_le_sq hd hr hn)

theorem centerRegion_wf : centerRegion.wf 30 0 = true := by decide

theorem centerRegion_of_scale {c : ℕ} (hd : 2 ≤ d) (hc : 10 ≤ c)
    (hf : RegionInput s x r (A * r) F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (hn : r ^ d ≤ n)
    (h1 : 2 ≤ A) (h2 : c0B d ≤ A) (h3 : A * r ≤ (n + 2) ^ 2 ^ (d * 6))
    (hQ : Q = (n + 2) ^ 2 ^ (d * c)) :
    Triple Q base centerRegion F (fun σ => RegionReady s x r (A * r) F σ ∧ RegionTable s x r σ)
      (centerRegionCost d 1 1 A * n ^ 2) := by
  subst Q
  have hd' : 1 ≤ d := by omega
  have h : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right hr hd'
  have hl := latticeBounds_of_le hd (show 8 ≤ c by omega) (h.trans hn)
  have hq := reductionSizes_of_bound hd hc h3
  exact (triple_centerRegion hf hb hx hr (Nat.mul_le_mul_right _ h1)
    (Nat.mul_le_mul_right _ h2) hl hq).mono (fun _ h => h) (fun _ h => h)
    (centerRegionCost_le_sq hd' hr hn A)

end B0180.Ram
