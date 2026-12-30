module

public import B0192.Tree.PushoutSection

@[expose] public section

namespace B0192

universe u

variable {A B C P G D F : Type u} [Group A] [Group B] [Group C] [Group P]
  [Group G] [Group D] [Group F]

def sectionCocycle {p : A →* D} (v : D → A) (hv : ∀ d, p (v d) = d) (d : D) (a : A) :
    p.ker :=
  ⟨v d * a * (v (d * p a))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hv, hv, mul_inv_cancel]⟩

theorem sectionCocycle_mul {p : A →* D} (v : D → A) (hv : ∀ d, p (v d) = d)
    (d : D) (a b : A) :
    sectionCocycle v hv d (a * b) =
      sectionCocycle v hv d a * sectionCocycle v hv (d * p a) b := by
  apply Subtype.ext
  simp [sectionCocycle, mul_assoc]

theorem IsGroupPushout.exists_coordinates {i : C →* A} {j : C →* B}
    {l : D →* G} {L : A →* P} {R : B →* P} {p : A →* D}
    (h : IsGroupPushout i j L R)
    (q : P →* G) (hl : ∀ a, q (L a) = l (p a))
    (u : G → D) (hu : ∀ g d, u (g * l d) = u g * d)
    (v : D → A) (hv : ∀ d, p (v d) = d) (hc : ∀ d c, v (d * p (i c)) = v d * i c)
    (φ : G → p.ker →* F) (hφ : ∀ g d, φ (g * l d) = φ g) :
    ∃ f : P → F, f 1 = 1 ∧
      (∀ x a, f (x * L a) = f x * φ (q x) (sectionCocycle v hv (u (q x)) a)) ∧
      (∀ x b, f (x * R b) = f x) ∧ ∀ k ∈ q.ker, ∀ x, f (k * x) = f k * f x := by
  let d (g : G) (a : A) := φ g (sectionCocycle v hv (u g) a)
  have hd (g a b) : d g (a * b) = d g a * d (g * q (L a)) b := by
    unfold d
    rw [hl, hu, hφ, sectionCocycle_mul, map_mul]
  have he (g c) : d g (i c) = 1 := by
    have hh : sectionCocycle v hv (u g) (i c) = 1 := by
      apply Subtype.ext
      simp [sectionCocycle, hc]
    unfold d
    rw [hh, map_one]
  obtain ⟨f, hf, ha, hb, hm⟩ := h.exists_cocycle q d (fun _ _ => 1) hd (by simp) he
  exact ⟨f, hf, ha, fun x b => (hb x b).trans (mul_one _), hm⟩

theorem sectionCocycle_section {p : A →* D} (v : D → A) (hv : ∀ d, p (v d) = d)
    (d e : D) : sectionCocycle v hv d ((v d)⁻¹ * v (d * e)) = 1 := by
  apply Subtype.ext
  simp [sectionCocycle, hv]

theorem sectionCocycle_conjugate {p : A →* D} (v : D → A) (hv : ∀ d, p (v d) = d)
    (d : D) (k : p.ker) :
    sectionCocycle v hv d ((v d)⁻¹ * k.val * v d) = k := by
  apply Subtype.ext
  simp [sectionCocycle, hv, MonoidHom.mem_ker.mp k.2, mul_assoc]

end B0192
