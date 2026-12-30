module

public import B0192.Tree.OrbitCharacter
public import Mathlib.GroupTheory.ResiduallyFinite

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

theorem exists_neighbor_of_noncommuting (N : Subgroup G) [N.Normal]
    (x y : T.V) (h : T.graph.Adj x y)
    (hc : ∀ a b : G, a • x = x → a • y = y → b • x = x → b • y = y → a * b = b * a)
    (a b : G) (ha : a • x = x) (hb : b • x = x)
    (hn : (a * b)⁻¹ * (b * a) ∉ N) :
    ∃ z, T.graph.Adj x z ∧ ∀ g : N, g.val • x = x → g.val • y ≠ z := by
  by_contra! hh
  let q := QuotientGroup.mk' N
  have he (c : G) (hc : c • x = x) : ∃ d : G, d • x = x ∧ d • y = y ∧ q d = q c := by
    have hu := T.map_adj c h
    rw [hc] at hu
    obtain ⟨g, hg, hy⟩ := hh _ hu
    refine ⟨g.val⁻¹ * c, by rw [mul_smul, hc]; exact inv_smul_eq_iff.mpr hg.symm,
      by rw [mul_smul, ← hy, inv_smul_smul], ?_⟩
    have hz : q g.val = 1 := (QuotientGroup.eq_one_iff _).mpr g.2
    rw [map_mul, map_inv, hz, inv_one, one_mul]
  obtain ⟨a', h₁, h₂, h₃⟩ := he a ha
  obtain ⟨b', h₄, h₅, h₆⟩ := he b hb
  apply hn
  apply QuotientGroup.eq.mp
  change q (a * b) = q (b * a)
  rw [map_mul, map_mul, ← h₃, ← h₆, ← map_mul, ← map_mul, hc a' b' h₁ h₂ h₄ h₅]

theorem exists_finiteIndex_character [Group.ResiduallyFinite G]
    (F : Finset T.V) (hF : ∀ v, ∃ g : G, ∃ f ∈ F, v = g • f)
    (he : ∀ x ∈ F, ∃ y, T.graph.Adj x y ∧
      ∀ a b : G, a • x = x → a • y = y → b • x = x → b • y = y → a * b = b * a)
    (hv : ∀ x ∈ F, ∃ a b : G, a • x = x ∧ b • x = x ∧ a * b ≠ b * a) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∃ χ : N →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  choose a b ha hb hn using fun x : F => hv x x.2
  choose D hd using fun x : F => Group.exists_finiteIndexNormalSubgroup_notMem
    ((a x * b x)⁻¹ * (b x * a x)) (mt inv_mul_eq_one.mp (hn x))
  let N := ⨅ x : F, (D x).toSubgroup
  have hN : N.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  have hI : N.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  refine ⟨N, hN, hI, (T.compHom N.subtype).exists_character_of_neighbor_orbits
    (T.finite_vertex_orbits_subgroup N F hF) ?_⟩
  intro v
  obtain ⟨g, x, hx, rfl⟩ := hF v
  let i : F := ⟨x, hx⟩
  obtain ⟨y, hy, hc⟩ := he x hx
  have hh : (a i * b i)⁻¹ * (b i * a i) ∉ N := fun h =>
    hd i (show _ ∈ (D i).toSubgroup from (Subgroup.mem_iInf.mp h) i)
  obtain ⟨z, hz, hne⟩ :=
    T.exists_neighbor_of_noncommuting N x y hy hc (a i) (b i) (ha i) (hb i) hh
  refine ⟨g • y, g • z, T.map_adj g hy, T.map_adj g hz, ?_⟩
  intro k hk hk'
  change k.val • g • x = g • x at hk
  change k.val • g • y = g • z at hk'
  let m : N := ⟨g⁻¹ * k.val * g, by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem _ k.2 g⁻¹⟩
  exact hne m (by change (g⁻¹ * k.val * g) • x = x
                  rw [mul_smul, mul_smul, hk, inv_smul_smul])
    (by change (g⁻¹ * k.val * g) • y = z
        rw [mul_smul, mul_smul, hk', inv_smul_smul])

end B0192.TreeAction
