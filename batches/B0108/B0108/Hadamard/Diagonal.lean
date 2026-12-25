module

public import B0108.Hadamard.PointedL2

@[expose] public section

namespace B0108

open B0039

noncomputable section

namespace PL2

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] {G : Type*} [Group G]
  (ρ : ∀ i, G →* (X i ≃ᵢ X i)) (o : ∀ i, X i)

def displacementSubgroup : Subgroup G where
  carrier := {g | Summable fun i => dist (o i) (ρ i g (o i)) ^ 2}
  one_mem' := by
    show Summable fun i => dist (o i) (ρ i 1 (o i)) ^ 2
    simp
  mul_mem' {g h} hg hh := by
    show Summable fun i => dist (o i) (ρ i (g * h) (o i)) ^ 2
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      ((Summable.mul_left 2 hg).add (Summable.mul_left 2 hh))
    have h1 := sq_dist_le (o i) (ρ i g (o i)) (ρ i (g * h) (o i))
    rw [map_mul, IsometryEquiv.mul_apply, (ρ i g).dist_eq] at h1
    rw [map_mul, IsometryEquiv.mul_apply]
    exact h1
  inv_mem' {g} hg := by
    show Summable fun i => dist (o i) (ρ i g⁻¹ (o i)) ^ 2
    refine hg.congr fun i => ?_
    have e : ρ i g (ρ i g⁻¹ (o i)) = o i := by
      rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one,
        id_eq]
    rw [← (ρ i g).dist_eq (o i) (ρ i g⁻¹ (o i)), e, dist_comm]

theorem summable_of_closure {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h : ∀ s ∈ S, Summable fun i => dist (o i) (ρ i s (o i)) ^ 2) (g : G) :
    Summable fun i => dist (o i) (ρ i g (o i)) ^ 2 := by
  have hle : Subgroup.closure S ≤ displacementSubgroup ρ o :=
    (Subgroup.closure_le _).2 fun s hs => h s hs
  rw [hS] at hle
  exact hle (Subgroup.mem_top g)

variable (hρ : ∀ g : G, Summable fun i => dist (o i) (ρ i g (o i)) ^ 2)

def diagMap (g : G) (y : PL2 o) : PL2 o where
  val i := ρ i g (y.val i)
  summable := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      ((Summable.mul_left 2 y.summable).add (Summable.mul_left 2 (hρ g)))
    have h1 := sq_dist_le (ρ i g (y.val i)) (ρ i g (o i)) (o i)
    rw [(ρ i g).dist_eq, dist_comm (ρ i g (o i))] at h1
    exact h1

theorem diagMap_val (g : G) (y : PL2 o) (i : ι) : (diagMap ρ o hρ g y).val i = ρ i g (y.val i) :=
  rfl

theorem diagMap_one (y : PL2 o) : diagMap ρ o hρ 1 y = y := by
  ext i
  simp [diagMap_val]

theorem diagMap_mul (g h : G) (y : PL2 o) :
    diagMap ρ o hρ (g * h) y = diagMap ρ o hρ g (diagMap ρ o hρ h y) := by
  ext i
  simp [diagMap_val]

theorem dist_diagMap (g : G) (y z : PL2 o) : dist (diagMap ρ o hρ g y) (diagMap ρ o hρ g z) =
    dist y z := by
  rw [dist_def, dist_def]
  congr 1
  exact tsum_congr fun i => by rw [diagMap_val, diagMap_val, (ρ i g).dist_eq]

def diagIso (g : G) : PL2 o ≃ᵢ PL2 o where
  toFun := diagMap ρ o hρ g
  invFun := diagMap ρ o hρ g⁻¹
  left_inv y := by rw [← diagMap_mul, inv_mul_cancel, diagMap_one]
  right_inv y := by rw [← diagMap_mul, mul_inv_cancel, diagMap_one]
  isometry_toFun := Isometry.of_dist_eq fun y z => dist_diagMap ρ o hρ g y z

def diagHom : G →* (PL2 o ≃ᵢ PL2 o) where
  toFun := diagIso ρ o hρ
  map_one' := IsometryEquiv.ext fun y => diagMap_one ρ o hρ y
  map_mul' g h := IsometryEquiv.ext fun y => diagMap_mul ρ o hρ g h y

theorem diagHom_val (g : G) (y : PL2 o) (i : ι) : (diagHom ρ o hρ g y).val i = ρ i g (y.val i) :=
  rfl

def basePoint : PL2 o where
  val := o
  summable := by
    simp

end PL2

end

end B0108
