module

public import B0174.Cocycle.Action
public import B0174.Lattice.Tiling

@[expose] public section

namespace B0174

open Finset B0041

noncomputable section

variable {X : Type*} {r : ℕ} (t : Fin r → Equiv.Perm X) (ht : ∀ i j, t i * t j = t j * t i)
  {θ η' : ℝ} (b : X) (T : TilingData r (stabilizerLattice t ht b) θ η')

def InFundamental (z : Fin r → ℤ) : Prop := ∀ k, 0 ≤ T.φ k z ∧ T.φ k z < 1

theorem exists_lift (x : X) (hx : SameOrbit t ht b x) :
    ∃ z, InFundamental t ht b T z ∧ latticeAction t ht z b = x := by
  obtain ⟨z0, hz0⟩ := hx
  obtain ⟨l, hl, hlφ⟩ := T.φ_surj fun k => ⌊T.φ k z0⌋
  refine ⟨z0 - l, fun k => ?_, ?_⟩
  · rw [map_sub, hlφ k]
    exact ⟨by linarith [Int.floor_le (T.φ k z0)], by linarith [Int.lt_floor_add_one (T.φ k z0)]⟩
  · have hl' : latticeAction t ht (-l) b = b :=
      (mem_stabilizerLattice t ht b _).mp ((stabilizerLattice t ht b).neg_mem hl)
    rw [sub_eq_add_neg, latticeAction_add_apply, hl', hz0]

open Classical in
def liftPoint (x : X) : Fin r → ℤ :=
  if h : SameOrbit t ht b x then Classical.choose (exists_lift t ht b T x h) else 0

theorem liftPoint_spec (x : X) (hx : SameOrbit t ht b x) :
    InFundamental t ht b T (liftPoint t ht b T x) ∧
      latticeAction t ht (liftPoint t ht b T x) b = x := by
  unfold liftPoint
  rw [dite_eq_left hx]
  exact Classical.choose_spec (exists_lift t ht b T x hx)

theorem sub_mem_of_latticeAction_eq {z z' : Fin r → ℤ}
    (h : latticeAction t ht z b = latticeAction t ht z' b) : z - z' ∈ stabilizerLattice t ht b :=
  (latticeAction_eq_iff t ht z z' b).mp h

theorem lift_unique {z z' : Fin r → ℤ} (hz : InFundamental t ht b T z)
    (hz' : InFundamental t ht b T z') (h : latticeAction t ht z b = latticeAction t ht z' b) :
    ∃ n : Fin T.q → ℤ, z = z' + ∑ k, n k • T.gH k := by
  have hzz := sub_mem_of_latticeAction_eq t ht b h
  have hφ0 : ∀ k, T.φ k (z - z') = 0 := by
    intro k
    obtain ⟨n, hn⟩ := T.φ_int _ hzz k
    have h1 := hz k
    have h2 := hz' k
    rw [map_sub] at hn
    have h3 : |(n : ℝ)| < 1 := by
      rw [← hn, abs_lt]
      constructor <;> linarith
    have h4 : |n| < 1 := by exact_mod_cast h3
    have h5 : n = 0 := by rw [abs_lt] at h4; omega
    rw [map_sub, hn, h5, Int.cast_zero]
  obtain ⟨n, hn⟩ := T.φ_ker _ hzz hφ0
  exact ⟨n, by rw [← hn]; abel⟩

def tilePoint (x : X) : Fin r → ℤ := T.red (liftPoint t ht b T x)

def tileIndex (x : X) : Fin T.a → ℤ := T.coefC (liftPoint t ht b T x)

def tileCorner (x : X) : Fin r → ℤ := ∑ m, tileIndex t ht b T x m • T.gC m

theorem tile_of_lift (x : X) (hx : SameOrbit t ht b x) (z : Fin r → ℤ)
    (hz : InFundamental t ht b T z) (hzx : latticeAction t ht z b = x) :
    T.red z = tilePoint t ht b T x ∧ T.coefC z = tileIndex t ht b T x := by
  obtain ⟨hl1, hl2⟩ := liftPoint_spec t ht b T x hx
  obtain ⟨n, hn⟩ := lift_unique t ht b T hz hl1 (hzx.trans hl2.symm)
  have h := T.red_add_lattice (liftPoint t ht b T x) n 0
  simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at h
  rw [← hn] at h
  exact ⟨h.1, h.2.2⟩

theorem latticeAction_tile (x : X) (hx : SameOrbit t ht b x) :
    latticeAction t ht (tileCorner t ht b T x + tilePoint t ht b T x) b = x := by
  obtain ⟨_, hl2⟩ := liftPoint_spec t ht b T x hx
  have hmem : ∑ k, T.coefH (liftPoint t ht b T x) k • T.gH k ∈ stabilizerLattice t ht b :=
    (stabilizerLattice t ht b).sum_mem fun k _ => (stabilizerLattice t ht b).zsmul_mem
      (T.gH_mem k) _
  have e : liftPoint t ht b T x = (tileCorner t ht b T x + tilePoint t ht b T x) +
      ∑ k, T.coefH (liftPoint t ht b T x) k • T.gH k := by
    conv_lhs => rw [T.decomp (liftPoint t ht b T x)]
    simp only [tileCorner, tilePoint, tileIndex]
    abel
  calc latticeAction t ht (tileCorner t ht b T x + tilePoint t ht b T x) b
      = latticeAction t ht (tileCorner t ht b T x + tilePoint t ht b T x)
          (latticeAction t ht (∑ k, T.coefH (liftPoint t ht b T x) k • T.gH k) b) := by
        rw [(mem_stabilizerLattice t ht b _).mp hmem]
    _ = latticeAction t ht (liftPoint t ht b T x) b := by
        rw [← latticeAction_add_apply, ← e]
    _ = x := hl2

variable [Fintype X] {A : Type*} [CommGroup A] (w : Fin r → X → A)

open Classical in
def badSet : Finset X :=
  univ.filter fun x => ∃ i j, w i x * w j (t i x) ≠ w j x * w i (t j x)

def IsKept (x : X) : Prop := ∀ d ∈ T.D, InFundamental t ht b T (tileCorner t ht b T x + d)

def IsGood (x : X) : Prop :=
  ∀ u : Fin r → ℤ, nrm u ≤ T.ρ → latticeAction t ht (tileCorner t ht b T x + u) b ∉ badSet t w

def IsRegular (x : X) : Prop :=
  SameOrbit t ht b x ∧ IsKept t ht b T x ∧ IsGood t ht b T w x

theorem tile_of_regular (x : X) (hx : IsRegular t ht b T w x) (d : Fin r → ℤ) (hd : d ∈ T.D) :
    tilePoint t ht b T (latticeAction t ht (tileCorner t ht b T x + d) b) = d ∧
      tileCorner t ht b T (latticeAction t ht (tileCorner t ht b T x + d) b) =
        tileCorner t ht b T x ∧
      IsRegular t ht b T w (latticeAction t ht (tileCorner t ht b T x + d) b) := by
  set y := latticeAction t ht (tileCorner t ht b T x + d) b with hy
  have hyorb : SameOrbit t ht b y := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := tile_of_lift t ht b T y hyorb _ (hx.2.1 d hd) rfl
  have h3 := T.red_mem_of_unique (tileCorner t ht b T x + d) d hd 0 (tileIndex t ht b T x)
    (by simp only [tileCorner, Pi.zero_apply, zero_smul, sum_const_zero, add_zero]; abel)
  have hpt : tilePoint t ht b T y = d := h1.symm.trans h3.1
  have hidx : tileIndex t ht b T y = tileIndex t ht b T x := h2.symm.trans h3.2.2
  have hcor : tileCorner t ht b T y = tileCorner t ht b T x := by
    simp only [tileCorner, hidx]
  refine ⟨hpt, hcor, hyorb, fun d' hd' => ?_, fun u hu => ?_⟩
  · rw [hcor]
    exact hx.2.1 d' hd'
  · rw [hcor]
    exact hx.2.2 u hu

open Classical in
def newPerm (i : Fin r) (x : X) : X :=
  if IsRegular t ht b T w x then
    latticeAction t ht (tileCorner t ht b T x + T.red (tilePoint t ht b T x + Pi.single i 1)) b
  else x

theorem newPerm_of_regular (i : Fin r) (x : X) (hx : IsRegular t ht b T w x) :
    newPerm t ht b T w i x = latticeAction t ht
      (tileCorner t ht b T x + T.red (tilePoint t ht b T x + Pi.single i 1)) b := by
  unfold newPerm
  rw [ite_eq_left hx]

theorem newPerm_of_not_regular (i : Fin r) (x : X) (hx : ¬ IsRegular t ht b T w x) :
    newPerm t ht b T w i x = x := by
  unfold newPerm
  rw [ite_eq_right hx]

theorem newPerm_regular (i : Fin r) (x : X) (hx : IsRegular t ht b T w x) :
    IsRegular t ht b T w (newPerm t ht b T w i x) ∧
      tilePoint t ht b T (newPerm t ht b T w i x) =
        T.red (tilePoint t ht b T x + Pi.single i 1) ∧
      tileCorner t ht b T (newPerm t ht b T w i x) = tileCorner t ht b T x := by
  rw [newPerm_of_regular t ht b T w i x hx]
  obtain ⟨h1, h2, h3⟩ := tile_of_regular t ht b T w x hx _ (T.red_mem _)
  exact ⟨h3, h1, h2⟩

theorem sameOrbit_newPerm (i : Fin r) (x : X) (hx : SameOrbit t ht b x) :
    SameOrbit t ht b (newPerm t ht b T w i x) := by
  by_cases h : IsRegular t ht b T w x
  · exact (newPerm_regular t ht b T w i x h).1.1
  · rw [newPerm_of_not_regular t ht b T w i x h]
    exact hx

theorem newPerm_injective (i : Fin r) : Function.Injective (newPerm t ht b T w i) := by
  intro x y hxy
  by_cases hx : IsRegular t ht b T w x <;> by_cases hy : IsRegular t ht b T w y
  · obtain ⟨_, hx2, hx3⟩ := newPerm_regular t ht b T w i x hx
    obtain ⟨_, hy2, hy3⟩ := newPerm_regular t ht b T w i y hy
    rw [hxy] at hx2 hx3
    have hc : tileCorner t ht b T x = tileCorner t ht b T y := hx3.symm.trans hy3
    have hd : tilePoint t ht b T x = tilePoint t ht b T y :=
      T.eq_of_red_add_eq (T.red_mem _) (T.red_mem _) _ (hx2.symm.trans hy2)
    rw [← latticeAction_tile t ht b T x hx.1, ← latticeAction_tile t ht b T y hy.1, hc, hd]
  · exfalso
    apply hy
    rw [← newPerm_of_not_regular t ht b T w i y hy, ← hxy]
    exact (newPerm_regular t ht b T w i x hx).1
  · exfalso
    apply hx
    rw [← newPerm_of_not_regular t ht b T w i x hx, hxy]
    exact (newPerm_regular t ht b T w i y hy).1
  · rwa [newPerm_of_not_regular t ht b T w i x hx, newPerm_of_not_regular t ht b T w i y hy]
      at hxy

theorem newPerm_comm (i j : Fin r) (x : X) :
    newPerm t ht b T w i (newPerm t ht b T w j x) =
      newPerm t ht b T w j (newPerm t ht b T w i x) := by
  by_cases hx : IsRegular t ht b T w x
  · obtain ⟨hj1, hj2, hj3⟩ := newPerm_regular t ht b T w j x hx
    obtain ⟨hi1, hi2, hi3⟩ := newPerm_regular t ht b T w i x hx
    rw [newPerm_of_regular t ht b T w i _ hj1, newPerm_of_regular t ht b T w j _ hi1, hj2, hj3,
      hi2, hi3, T.red_red_add, T.red_red_add, add_right_comm]
  · rw [newPerm_of_not_regular t ht b T w j x hx, newPerm_of_not_regular t ht b T w i x hx,
      newPerm_of_not_regular t ht b T w j x hx]

end

end B0174
