module

public import B0192.Tree.KernelTransversal

public section

namespace B0192.TreeAction

universe u

variable {P G : Type u} [Group P] [Group G] (T : TreeAction P) (q : P →* G)

theorem exists_orbit_projection
    (hg : Subgroup.closure {g : q.ker | ∃ v : T.V, g.val • v = v} = ⊤) :
    ∃ (R : Set T.V) (p : T.V → R), (T.graph.induce R).Connected ∧
      (∀ r : R, p r.val = r) ∧ (∀ x, ∃ k : q.ker, k.val • (p x).val = x) ∧
      (∀ (k : q.ker) x, p (k.val • x) = p x) ∧
      ∀ x y, T.graph.Adj x y → ∃ k : q.ker, k.val • (p x).val = x ∧ k.val • (p y).val = y := by
  obtain ⟨S, hr, hc, he⟩ := (T.compHom q.ker.subtype).exists_fundamental_domain hg
  let R : Set T.V := S
  have hh (x : T.V) : ∃ r : R, ∃ k : q.ker, k.val • r.val = x := by
    obtain ⟨k, r, h, h'⟩ := hc x
    exact ⟨⟨r, h⟩, k, h'.symm⟩
  choose p hp using hh
  have hu (x : T.V) (r : R) (k : q.ker) (h : k.val • r.val = x) : p x = r := by
    obtain ⟨l, hl⟩ := hp x
    refine Subtype.ext (hr.1 _ (p x).2 _ r.2 (k⁻¹ * l) ?_)
    change (k.val⁻¹ * l.val) • (p x).val = r.val
    rw [mul_smul, hl, ← h, inv_smul_smul]
  refine ⟨R, p, hr.2, fun r => hu _ r 1 (one_smul P _), hp, ?_, ?_⟩
  · intro k x
    obtain ⟨l, hl⟩ := hp x
    apply hu _ _ (k * l)
    rw [Subgroup.coe_mul, mul_smul, hl]
  intro x y hxy
  obtain ⟨l, hl⟩ := hp x
  have ha := T.map_adj l.val⁻¹ hxy
  rw [← hl, inv_smul_smul] at ha
  obtain ⟨k, hk, z, hz, heq⟩ := he _ (p x).2 _ ha
  change T.V at z
  have hk' : k.val • (p x).val = (p x).val := hk
  have hy : (l * k).val • z = y := by
    change k.val • z = l.val⁻¹ • y at heq
    rw [Subgroup.coe_mul, mul_smul, heq, smul_inv_smul]
  exact ⟨l * k, by rw [Subgroup.coe_mul, mul_smul, hk', hl],
    by rw [hu y ⟨z, hz⟩ (l * k) hy]; exact hy⟩

end B0192.TreeAction

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} [Group P] [Group G] (T : TreeAction P) (q : P →* G)

theorem exists_orbit_tree (hq : Function.Surjective q)
    (hg : Subgroup.closure {g : q.ker | ∃ v : T.V, g.val • v = v} = ⊤) :
    ∃ (U : TreeAction G) (p : T.V → U.V), Function.Surjective p ∧
      (∀ a x, p (a • x) = q a • p x) ∧
      (∀ x y, T.graph.Adj x y → U.graph.Adj (p x) (p y)) ∧
      ∀ x, stabilizer G (p x) = (stabilizer P x).map q := by
  obtain ⟨R, p, hc, hr, hp, hi, he⟩ := T.exists_orbit_projection q hg
  choose s hs using fun g => hq g
  let f (g : G) (r : R) := p (s g • r.val)
  have hf (a : P) (x : T.V) : f (q a) (p x) = p (a • x) := by
    obtain ⟨k, hk⟩ := hp x
    have hm : s (q a) * (a * k.val)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, hs, map_inv, map_mul, MonoidHom.mem_ker.mp k.2, mul_one,
        mul_inv_cancel]
    have hh := hi ⟨_, hm⟩ (a • x)
    change p ((s (q a) * (a * k.val)⁻¹) • (a • x)) = _ at hh
    rw [mul_smul, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_eq_iff.mpr hk.symm] at hh
    exact hh
  have hf' (a : P) (r : R) : f (q a) r = p (a • r.val) := by
    simpa only [hr] using hf a r.val
  let m : MulAction G R :=
    { smul := f
      one_smul := fun r => by
        change f 1 r = r
        rw [← map_one q, hf', one_smul, hr]
      mul_smul := by
        intro g h r
        obtain ⟨a, rfl⟩ := hq g
        obtain ⟨b, rfl⟩ := hq h
        change f (q a * q b) r = f (q a) (f (q b) r)
        rw [← map_mul, hf', hf' b, hf, mul_smul] }
  have hm (x y : T.V) (h : T.graph.Adj x y) : T.graph.Adj (p x).val (p y).val := by
    obtain ⟨k, hx, hy⟩ := he x y h
    exact T.adj_of_smul (h := k.val) (by rw [hx, hy]; exact h)
  let U : TreeAction G :=
    { V := R
      graph := T.graph.induce R
      isTree := ⟨hc, T.isTree.isAcyclic.induce R⟩
      action := m
      map_adj := fun g {_ _} h => hm _ _ (T.map_adj (s g) h)
      no_inversion := by
        intro g x y h h₁ h₂
        change p (s g • x.val) = y at h₁
        change p (s g • y.val) = x at h₂
        change T.graph.Adj x.val y.val at h
        obtain ⟨k, hx, hy⟩ := he _ _ (T.map_adj (s g) h)
        rw [h₁] at hx
        rw [h₂] at hy
        exact T.no_inversion (k.val⁻¹ * s g) h
          (by rw [mul_smul, ← hx, inv_smul_smul]) (by rw [mul_smul, ← hy, inv_smul_smul]) }
  refine ⟨U, p, fun r => ⟨_, hr r⟩, fun a x => (hf a x).symm, hm, fun x => ?_⟩
  ext g
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := hq g
    have heq : p (a • x) = p x := (hf a x).symm.trans h
    obtain ⟨k, hk⟩ := hp (a • x)
    obtain ⟨l, hl⟩ := hp x
    rw [heq] at hk
    refine ⟨l.val * k.val⁻¹ * a, ?_, ?_⟩
    · change (l.val * k.val⁻¹ * a) • x = x
      rw [mul_smul, ← hk, mul_smul, inv_smul_smul, hl]
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp l.2,
      MonoidHom.mem_ker.mp k.2, inv_one, one_mul, one_mul]
  rintro ⟨a, ha, rfl⟩
  change f (q a) (p x) = p x
  rw [hf, mem_stabilizer_iff.mp ha]

end B0192.TreeAction
