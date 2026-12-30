module

public import B0192.Propositions

public section

namespace B0192

open MulAction

variable {X : Type*}

theorem exists_stabilizer_cocycle (G : Type*) [Group G] [MulAction G X] (o : X) :
    ∃ F : G → X → stabilizer G o,
      (∀ g h x, F (g * h) x = F g (h • x) * F h x) ∧
      (∀ g : stabilizer G o, F g.val o = g) ∧
      ∀ x, x ∉ orbit G o → ∀ g, F g x = 1 := by
  classical
  let s (x : X) := if h : x ∈ orbit G o ∧ x ≠ o then (mem_orbit_iff.mp h.1).choose else 1
  have ho : s o = 1 := by simp [s]
  have hs (x) (hx : x ∈ orbit G o) : s x • o = x := by
    by_cases h : x = o
    · rw [h, ho, one_smul]
    unfold s
    rw [dite_eq_left (And.intro hx h)]
    exact (mem_orbit_iff.mp hx).choose_spec
  have he (g : G) (x : X) : g • x ∈ orbit G o ↔ x ∈ orbit G o := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_orbit_iff.mp h
      exact mem_orbit_iff.mpr ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
    intro h
    obtain ⟨k, rfl⟩ := mem_orbit_iff.mp h
    exact mem_orbit_iff.mpr ⟨g * k, mul_smul _ _ _⟩
  let f (g : G) (x : X) := if x ∈ orbit G o then (s (g • x))⁻¹ * g * s x else 1
  have hf (g : G) (x : X) : f g x ∈ stabilizer G o := by
    by_cases h : x ∈ orbit G o
    · unfold f
      rw [ite_eq_left h, mem_stabilizer_iff, mul_smul, hs x h, mul_smul,
        inv_smul_eq_iff, hs _ ((he g x).mpr h)]
    unfold f
    rw [ite_eq_right h]
    exact Subgroup.one_mem _
  refine ⟨fun g x => ⟨f g x, hf g x⟩, ?_, ?_, ?_⟩
  · intro g k x
    apply Subtype.ext
    change f (g * k) x = f g (k • x) * f k x
    by_cases h : x ∈ orbit G o <;> simp [f, he, h, mul_smul, mul_assoc]
  · intro g
    apply Subtype.ext
    change f g.val o = g.val
    simp [f, mem_orbit_self, mem_stabilizer_iff.mp g.2, ho]
  intro x hx g
  exact Subtype.ext (show f g x = 1 from ite_eq_right hx)

end B0192
