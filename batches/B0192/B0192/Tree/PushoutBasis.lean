module

public import B0192.Tree.PushoutKernel

@[expose] public section

namespace B0192

universe u

variable {A B C P G D : Type u} [Group A] [Group B] [Group C] [Group P]
  [Group G] [Group D]

def HasConjugateBasis (p : A →* D) (w : A) : Prop :=
  ∃ (s : D → A) (e : FreeGroup D ≃* p.ker), (∀ g, p (s g) = g) ∧
    ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹

theorem IsGroupPushout.hasConjugateBasis {i : C →* A} {j : C →* B}
    {l : D →* G} {r : B →* G} {L : A →* P} {R : B →* P}
    {p : A →* D} (h : IsGroupPushout (p.comp i) j l r)
    (h₀ : IsGroupPushout i j L R)
    (q : P →* G) (hl : ∀ a, q (L a) = l (p a)) (hr : ∀ b, q (R b) = r b)
    (hi : Function.Injective (p.comp i)) (ht : Function.Injective l)
    {w : A} (hw : HasConjugateBasis p w) : HasConjugateBasis q (L w) := by
  obtain ⟨s, e, hs, he⟩ := hw
  obtain ⟨u, c, hu, hc, hq, hgen, hcoord⟩ :=
    h.exists_kernel_generators h₀ q hl hr (fun d => ⟨s d, hs d⟩) hi ht
  let z (g : G) (d : D) := q (c g) * l d
  have hz (g d) : u (z g d) = d := by
    unfold z
    rw [hu, hq, ← map_inv, hu, mul_inv_cancel, one_mul]
  have hc' (g d) : c (z g d) = c g := by
    unfold z
    rw [hc, hq, ← map_inv, hc]
  have hz' (g) : z g (u g) = g := by
    unfold z
    rw [hq, inv_mul_cancel_right]
  let b (g : G) := c g * L (s (u g))
  have hb (g) : q (b g) = g := by
    unfold b
    rw [map_mul, hl, hs]
    exact hz' g
  let a (g : G) := c g * L (e (FreeGroup.of (u g))).val * (c g)⁻¹
  have ha (g) : a g ∈ q.ker := by
    unfold a
    rw [MonoidHom.mem_ker, map_mul, map_mul, hl, MonoidHom.mem_ker.mp (e _).2,
      map_one, mul_one, map_inv, mul_inv_cancel]
  let t := FreeGroup.lift fun g => (⟨a g, ha g⟩ : q.ker)
  have he' (g) : (t (FreeGroup.of g)).val = a g := FreeGroup.lift_apply_of
  let φ (g : G) := (FreeGroup.map (z g)).comp e.symm.toMonoidHom
  have hφ (g d) : φ (g * l d) = φ g := by
    have hh : z (g * l d) = z g := by unfold z; rw [hc]
    unfold φ
    rw [hh]
  obtain ⟨f, hf, hm, hφ'⟩ := hcoord _ φ hφ
  let m : q.ker →* FreeGroup G :=
    { toFun := fun k => f k.val
      map_one' := hf
      map_mul' := fun x y => hm _ x.2 _ }
  have hm' : m.comp t = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun g => by
    change f (t (FreeGroup.of g)).val = FreeGroup.of g
    rw [he']
    unfold a
    rw [hφ']
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      FreeGroup.map.of, hz']
  have hinj : Function.Injective t := Function.LeftInverse.injective
    (g := m) (fun x => DFunLike.congr_fun hm' x)
  have hsurj : Function.Surjective t := by
    have hle : q.ker ≤ (q.ker.subtype.comp t).range := by
      apply hgen
      intro g k
      let F := (MulAut.conj (c g)).toMonoidHom.comp (L.comp p.ker.subtype)
      have hh : (q.ker.subtype.comp t).comp (FreeGroup.map (z g)) = F.comp e.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro d
        rw [MonoidHom.comp_apply, FreeGroup.map.of]
        change (t (FreeGroup.of (z g d))).val = c g * L (e (FreeGroup.of d)).val * (c g)⁻¹
        rw [he']
        unfold a
        rw [hz, hc']
      obtain ⟨x, rfl⟩ := e.surjective k
      exact ⟨FreeGroup.map (z g) x, DFunLike.congr_fun hh x⟩
    intro x
    obtain ⟨y, hy⟩ := hle x.2
    exact ⟨y, Subtype.ext hy⟩
  refine ⟨b, MulEquiv.ofBijective t ⟨hinj, hsurj⟩, hb, fun g => ?_⟩
  change (t (FreeGroup.of g)).val = _
  rw [he']
  simp [a, b, he, mul_assoc]

end B0192
