module

public import B0198.RamifiedCharacters.Algebra.InflatedCup
import Mathlib.Algebra.GroupWithZero.Action.Defs

public section

namespace B0198.RamifiedCharacters

variable {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]

theorem quotient_action (K : Subgroup G) [K.Normal]
    (fix : ∀ g ∈ K, ∀ m : M, g • m = m) :
    ∃ _ : DistribMulAction (G ⧸ K) M, ∀ (g : G) (m : M), QuotientGroup.mk' K g • m = g • m := by
  let f : G ⧸ K →* AddMonoid.End M :=
    QuotientGroup.lift K (DistribMulAction.toAddMonoidEnd G M)
      (fun g hg => AddMonoidHom.ext (fix g hg))
  let a : DistribMulAction (G ⧸ K) M :=
    { smul := fun x m => f x m
      one_smul := fun m => by change f 1 m = m; rw [map_one]; rfl
      mul_smul := fun x y m => by change f (x * y) m = f x (f y m); rw [map_mul]; rfl
      smul_zero := fun x => (f x).map_zero
      smul_add := fun x => (f x).map_add }
  exact ⟨a, fun _ _ => rfl⟩

theorem quotient_cup {G M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    [AddCommGroup M] [AddCommGroup N] [Module Binary M] [Module Binary N]
    [DistribMulAction G M] [DistribMulAction G N]
    (K : Subgroup G) [K.Normal] (cl : IsClosed (K : Set G)) (ho : oddFiniteQuotients K)
    (zd : ZeroDimensionalSpace (G ⧸ K)) (x y : G) (n : ℕ)
    (km : ∀ g ∈ K, ∀ m : M, g • m = m) (kn : ∀ g ∈ K, ∀ t : N, g • t = t)
    (xm : ∀ m : M, x • m = m) (xn : ∀ t : N, x • t = t)
    (B : M →+ N →+ Binary) (inv : ∀ (g : G) m t, B (g • m) (g • t) = B m t)
    (c : G → M) (d : G → N) (cc : IsLocallyConstant c) (cd : IsLocallyConstant d)
    (hc : ∀ g h, c (g * h) = c g + g • c h) (hd : ∀ g h, d (g * h) = d g + g • d h) :
    let π := QuotientGroup.mk' K
    infiniteTwoPart (π x) → infiniteTwoPart (π y) →
    Function.Bijective (fun z : procyclicSubgroup (π x) × procyclicSubgroup (π y) =>
      (z.1 : G ⧸ K) * (z.2 : G ⧸ K)) → π y * π x = π x ^ (2 * n + 1) * π y →
    ((∃ b : G → Binary, IsLocallyConstant b ∧
        ∀ g h, B (c g) (g • d h) = b g + b h - b (g * h)) ↔
      B (c y) (d x) + B (c x) (d y) + n • B (c x) (d x) = 0) := by
  intro π it ip fac rel
  obtain ⟨am, em⟩ := quotient_action K km
  obtain ⟨an, en⟩ := quotient_action K kn
  have cp : Continuous π := continuous_quotient_mk'
  have sp : Function.Surjective π := QuotientGroup.mk'_surjective K
  have ok : oddFiniteQuotients π.ker := by
    unfold π
    rw [QuotientGroup.ker_mk']
    exact ho
  have bm (g : G) (m : M) : π g • m = g • m := em g m
  have bn (g : G) (t : N) : π g • t = g • t := en g t
  have bi (z : G ⧸ K) (m : M) (t : N) : B (z • m) (z • t) = B m t := by
    obtain ⟨g, rfl⟩ := sp z
    rw [bm, bn, inv]
  simpa only [bn] using inflated_cup π cp sp ok (π x) (π y) n it ip fac rel
    (fun m => (bm x m).trans (xm m)) (fun t => (bn x t).trans (xn t)) B bi x y rfl rfl
    c d cc cd (by simpa only [bm] using hc) (by simpa only [bn] using hd)

end B0198.RamifiedCharacters
