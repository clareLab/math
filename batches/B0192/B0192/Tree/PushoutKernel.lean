module

public import B0192.Tree.PushoutCoordinates

public section

namespace B0192

universe u

variable {A B C P G D : Type u} [Group A] [Group B] [Group C] [Group P]
  [Group G] [Group D]

theorem IsGroupPushout.exists_kernel_generators {i : C →* A} {j : C →* B}
    {l : D →* G} {r : B →* G} {L : A →* P} {R : B →* P}
    {p : A →* D} (h : IsGroupPushout (p.comp i) j l r)
    (h₀ : IsGroupPushout i j L R)
    (q : P →* G) (hl : ∀ a, q (L a) = l (p a)) (hr : ∀ b, q (R b) = r b)
    (hp : Function.Surjective p) (hi : Function.Injective (p.comp i))
    (ht : Function.Injective l) :
    ∃ (u : G → D) (c : G → P), (∀ g d, u (g * l d) = u g * d) ∧
      (∀ g d, c (g * l d) = c g) ∧ (∀ g, q (c g) = g * (l (u g))⁻¹) ∧
      (∀ T : Subgroup P, (∀ g (k : p.ker), c g * L k.val * (c g)⁻¹ ∈ T) → q.ker ≤ T) ∧
      ∀ (F : Type u) [Group F] (φ : G → p.ker →* F), (∀ g d, φ (g * l d) = φ g) →
        ∃ f : P → F, f 1 = 1 ∧ (∀ k ∈ q.ker, ∀ x, f (k * x) = f k * f x) ∧
          ∀ g (k : p.ker), f (c g * L k.val * (c g)⁻¹) = φ g k := by
  obtain ⟨u, hu⟩ := exists_equivariant_coordinate l ht
  obtain ⟨v, hv, hc⟩ := exists_equivariant_lift p hp i hi
  obtain ⟨s, hs, he, ha, hb⟩ := h.exists_section h₀ q hl hr u hu v hv hc
  let c (g : G) := s g * (L (v (u g)))⁻¹
  have hq (g) : q (c g) = g * (l (u g))⁻¹ := by
    unfold c
    rw [map_mul, he, map_inv, hl, hv]
  refine ⟨u, c, hu, ?_, hq, ?_, ?_⟩
  · intro g d
    simp [c, ha, hu, mul_assoc]
  · intro T hT
    have hm (x : P) : x * (s (q x))⁻¹ ∈ T := by
      induction x using h₀.induction_right with
      | h1 => simp [hs]
      | hr x b ih =>
        rw [map_mul, hr, hb, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
        exact ih
      | hl x a ih =>
        have hh := T.mul_mem ih (hT (q x) (sectionCocycle v hv (u (q x)) a))
        rw [map_mul, hl, ha]
        simpa only [c, sectionCocycle, map_mul, map_inv, mul_inv_rev, inv_inv,
          mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using hh
    intro x hx
    simpa [MonoidHom.mem_ker.mp hx, hs] using hm x
  intro F _ φ hφ
  obtain ⟨f, hf, hx, hy, hm⟩ :=
    h₀.exists_coordinates q hl u hu v hv hc φ hφ
  have hs' (g : G) : f (s g) = 1 := by
    induction g using h.induction_right with
    | h1 => rw [hs, hf]
    | hl g d ih =>
      rw [ha, hx, he, sectionCocycle_section, map_one, ih, one_mul]
    | hr g b ih => rw [hb, hy, ih]
  refine ⟨f, hf, hm, fun g k => ?_⟩
  have hk : c g * L k.val * (c g)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hl, MonoidHom.mem_ker.mp k.2,
      map_one, mul_one, mul_inv_cancel]
  have hh := hm _ hk (s g)
  have he' : c g * L k.val * (c g)⁻¹ * s g =
      s g * L ((v (u g))⁻¹ * k.val * v (u g)) := by
    simp [c, mul_assoc]
  rw [he', hx, he, sectionCocycle_conjugate, hs', one_mul, mul_one] at hh
  exact hh.symm

end B0192
