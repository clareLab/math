module

public import B0192.Tree.PushoutCocycle

public section

namespace B0192

universe u

variable {A B C P G D : Type u} [Group A] [Group B] [Group C] [Group P] [Group G] [Group D]

theorem exists_equivariant_coordinate (l : D →* G) (hl : Function.Injective l) :
    ∃ u : G → D, ∀ g d, u (g * l d) = u g * d := by
  let c (g : G) := (QuotientGroup.mk g : G ⧸ l.range).out
  have hh (g) : ∃ d, c g * l d = g := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (s := l.range) g
    obtain ⟨d, hd⟩ := x.2
    exact ⟨d⁻¹, by unfold c; rw [hx, map_inv, hd, mul_inv_cancel_right]⟩
  choose u hu using hh
  refine ⟨u, fun g d => hl ?_⟩
  have he : c (g * l d) = c g := by
    unfold c
    rw [QuotientGroup.mk_mul_of_mem g (show l d ∈ l.range from ⟨d, rfl⟩)]
  apply mul_left_cancel (a := c (g * l d))
  rw [hu, he, map_mul, ← mul_assoc, hu]

theorem exists_equivariant_lift (p : A →* D) (hp : Function.Surjective p) (i : C →* A)
    (hi : Function.Injective (p.comp i)) :
    ∃ v : D → A, (∀ d, p (v d) = d) ∧ ∀ d c, v (d * p (i c)) = v d * i c := by
  obtain ⟨u, hu⟩ := exists_equivariant_coordinate _ hi
  choose s hs using hp
  refine ⟨fun d => s (d * (p (i (u d)))⁻¹) * i (u d), ?_, ?_⟩
  · intro d
    simp [hs]
  intro d c
  have he : u (d * p (i c)) = u d * c := hu d c
  simp [he, mul_assoc]

theorem IsGroupPushout.exists_section {i : C →* A} {j : C →* B}
    {l : D →* G} {r : B →* G} {L : A →* P} {R : B →* P}
    {p : A →* D} (h : IsGroupPushout (p.comp i) j l r)
    (h₀ : IsGroupPushout i j L R)
    (q : P →* G) (hl : ∀ a, q (L a) = l (p a)) (hr : ∀ b, q (R b) = r b)
    (u : G → D) (hu : ∀ g d, u (g * l d) = u g * d)
    (v : D → A) (hv : ∀ d, p (v d) = d) (hc : ∀ d c, v (d * p (i c)) = v d * i c) :
    ∃ s : G → P, s 1 = 1 ∧ (∀ g, q (s g) = g) ∧
      (∀ g d, s (g * l d) = s g * L ((v (u g))⁻¹ * v (u g * d))) ∧
      ∀ g b, s (g * r b) = s g * R b := by
  let d (g : G) (a : D) := L ((v (u g))⁻¹ * v (u g * a))
  have hd (g a b) : d g (a * b) = d g a * d (g * l a) b := by
    simp [d, hu, ← map_mul, mul_assoc]
  have he (g c) : d g (p (i c)) = R (j c) := by
    unfold d
    rw [hc, inv_mul_cancel_left, h₀.eq]
  obtain ⟨s, hs, ha, hb, _⟩ :=
    h.exists_cocycle (MonoidHom.id G) d (fun _ b => R b) hd (fun _ => map_mul R) he
  refine ⟨s, hs, ?_, ha, hb⟩
  intro g
  induction g using h.induction_right with
  | h1 => rw [hs, map_one]
  | hl g a ih =>
    rw [ha, map_mul, ih]
    change g * q (d g a) = _
    unfold d
    rw [hl, map_mul, map_inv, hv, hv, inv_mul_cancel_left]
  | hr g b ih => rw [hb, map_mul, ih, hr]

end B0192
