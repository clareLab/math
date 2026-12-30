module

public import B0192.Tree.VirtualIndicability
public import B0192.Tree.GroupPushout

public section

namespace B0192

open MulAction

universe u

variable {A B C G : Type u} [Group A] [Group B] [Group C] [Group G]

theorem IsGroupPushout.exists_finiteIndex_character [Group.ResiduallyFinite G]
    {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G} (h : IsGroupPushout i j l r)
    (hc : ∀ a b : C, a * b = b * a)
    (ha : ∃ a b : A, l a * l b ≠ l b * l a) (hb : ∃ a b : B, r a * r b ≠ r b * r a) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∃ χ : N →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  let L := l.range
  let R := r.range
  let T := cosetTreeAction L R h.isTree
  let x : T.V := leftVertex L R 1
  let y : T.V := rightVertex L R 1
  let F : Finset T.V := {x, y}
  have hx (a : G) : a • x = x ↔ a ∈ L := by
    change leftVertex L R (a * 1) = leftVertex L R 1 ↔ _
    simp [leftVertex, QuotientGroup.eq]
  have hy (a : G) : a • y = y ↔ a ∈ R := by
    change rightVertex L R (a * 1) = rightVertex L R 1 ↔ _
    simp [rightVertex, QuotientGroup.eq]
  have he (a : G) (ha : a • x = x) (hb : a • y = y) : ∃ c, l (i c) = a := by
    have hh : a ∈ l.range ⊓ r.range := ⟨(hx a).mp ha, (hy a).mp hb⟩
    rw [h.intersection] at hh
    exact hh
  have hm (a b : G) (h₁ : a • x = x) (h₂ : a • y = y) (h₃ : b • x = x)
      (h₄ : b • y = y) : a * b = b * a := by
    obtain ⟨a, rfl⟩ := he a h₁ h₂
    obtain ⟨b, rfl⟩ := he b h₃ h₄
    rw [← map_mul, ← map_mul, hc, map_mul, map_mul]
  have hxy : T.graph.Adj x y := cosetGraph_adj L R 1
  refine T.exists_finiteIndex_character F ?_ ?_ ?_
  · intro v
    change CosetVertex L R at v
    rcases v with v | v
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective v
      refine ⟨a, x, by simp [F], ?_⟩
      change leftVertex L R a = leftVertex L R (a * 1)
      rw [mul_one]
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective v
    refine ⟨a, y, by simp [F], ?_⟩
    change rightVertex L R a = rightVertex L R (a * 1)
    rw [mul_one]
  · intro v hv
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨y, hxy, hm⟩
    exact ⟨x, hxy.symm, fun a b ha hb hc hd => hm a b hb ha hd hc⟩
  intro v hv
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · obtain ⟨a, b, hab⟩ := ha
    exact ⟨l a, l b, (hx _).mpr ⟨a, rfl⟩, (hx _).mpr ⟨b, rfl⟩, hab⟩
  obtain ⟨a, b, hab⟩ := hb
  exact ⟨r a, r b, (hy _).mpr ⟨a, rfl⟩, (hy _).mpr ⟨b, rfl⟩, hab⟩

end B0192
