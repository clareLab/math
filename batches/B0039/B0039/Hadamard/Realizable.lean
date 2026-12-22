module

public import B0039.Hadamard.Product
public import B0039.Hadamard.Ultralimit
public import Mathlib.Analysis.Convex.Cone.Basic

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

def realSpace : HadamardSpace := ⟨ℝ⟩

def prodSpace {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (Z : ι → HadamardSpace) :
    HadamardSpace :=
  haveI : Fact (∀ i, 0 < w i) := ⟨hw⟩
  { carrier := WProd w fun i => Z i }

theorem prodSpace_dist_sq {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (Z : ι → HadamardSpace) (F G : prodSpace w hw Z) :
    dist F G ^ 2 = ∑ i, w i * dist (WProd.val (w := w) (X := fun i => Z i) F i)
      (WProd.val (w := w) (X := fun i => Z i) G i) ^ 2 := by
  have : Fact (∀ i, 0 < w i) := ⟨hw⟩
  exact WProd.dist_sq (w := w) (X := fun i => Z i) F G

def ultraSpace (Z : ℕ → HadamardSpace) (p : ∀ k, Z k) : HadamardSpace := ⟨ULim p⟩

def Realizable {V : Type*} (D : V → V → ℝ) : Prop :=
  ∃ (X : HadamardSpace) (f : V → X), ∀ u v, D u v = dist (f u) (f v) ^ 2

theorem realizable_zero (V : Type*) : Realizable (fun _ _ : V => (0 : ℝ)) :=
  ⟨realSpace, fun _ => (0 : ℝ), fun u v => by
    show (0 : ℝ) = dist (0 : ℝ) (0 : ℝ) ^ 2
    simp⟩

theorem realizable_wsum {V : Type*} {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (D : ι → V → V → ℝ) (hD : ∀ i, Realizable (D i)) :
    Realizable (fun u v => ∑ i, w i * D i u v) := by
  choose Z f hf using hD
  refine ⟨prodSpace w hw Z, fun v => (⟨fun i => f i v⟩ : WProd w fun i => Z i), fun u v => ?_⟩
  have h := prodSpace_dist_sq w hw Z (⟨fun i => f i u⟩ : WProd w fun i => Z i) ⟨fun i => f i v⟩
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ => by rw [hf i u v]

theorem realizable_add {V : Type*} {D D' : V → V → ℝ} (hD : Realizable D) (hD' : Realizable D') :
    Realizable (D + D') := by
  have h := realizable_wsum (fun _ : Bool => (1 : ℝ)) (fun _ => one_pos)
    (fun b => cond b D D') (fun b => by cases b <;> assumption)
  have e : D + D' = fun u v => ∑ b : Bool, (fun _ => (1 : ℝ)) b * cond b D D' u v := by
    funext u v
    simp
  rw [e]
  exact h

theorem realizable_smul {V : Type*} {D : V → V → ℝ} (hD : Realizable D) {r : ℝ} (hr : 0 ≤ r) :
    Realizable (r • D) := by
  rcases hr.lt_or_eq with hr | rfl
  · have h := realizable_wsum (fun _ : Unit => r) (fun _ => hr) (fun _ => D) (fun _ => hD)
    have e : r • D = fun u v => ∑ i : Unit, (fun _ => r) i * (fun _ => D) i u v := by
      funext u v
      simp
    rw [e]
    exact h
  · have e : (0 : ℝ) • D = fun _ _ => 0 := by
      funext u v
      simp
    rw [e]
    exact realizable_zero V

theorem dist_le_of_sq_le {X : Type*} [PseudoMetricSpace X] {x y : X} {C : ℝ}
    (h : dist x y ^ 2 ≤ C) : dist x y ≤ √C := by
  calc dist x y = √(dist x y ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √C := Real.sqrt_le_sqrt h

theorem realizable_of_tendsto {V : Type*} [Nonempty V] {D : ℕ → V → V → ℝ} {L : V → V → ℝ}
    (hD : ∀ k, Realizable (D k)) (hL : ∀ u v, Tendsto (fun k => D k u v) atTop (𝓝 (L u v))) :
    Realizable L := by
  choose Z f hf using hD
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hb : ∀ v, ∃ C, ∀ k, dist (f k v) (f k v₀) ≤ C := by
    intro v
    obtain ⟨C, hC⟩ := (hL v v₀).bddAbove_range
    refine ⟨√C, fun k => dist_le_of_sq_le ?_⟩
    rw [← hf k v v₀]
    exact hC ⟨k, rfl⟩
  refine ⟨ultraSpace Z (fun k => f k v₀), fun v => (ULim.point f v (hb v) : ULim _),
    fun u v => ?_⟩
  have h1 := (ULim.tendsto_dist_point f u v (hb u) (hb v)).pow 2
  have h2 : Tendsto (fun k => dist (f k u) (f k v) ^ 2) uf (𝓝 (L u v)) := by
    refine tendsto_uf_of_tendsto ?_
    simpa only [hf] using hL u v
  exact tendsto_nhds_unique h2 h1

def realizableSet (V : Type*) : Set (V → V → ℝ) := {D | Realizable D}

theorem isClosed_realizableSet (V : Type*) [Finite V] [Nonempty V] :
    IsClosed (realizableSet V) := by
  refine isClosed_of_closure_subset fun L hL => ?_
  obtain ⟨D, hD, hlim⟩ := mem_closure_iff_seq_limit.1 hL
  refine realizable_of_tendsto hD fun u v => ?_
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim u) v

end

end B0039
