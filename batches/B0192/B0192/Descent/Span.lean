module

public import B0192.CrossedProduct.Uniqueness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace B0192

universe u

theorem span_eq_top_of_mul_mem {D : Type*} [DivisionRing D] {F : Subfield D}
    (V : Submodule F D) [FiniteDimensional F V] (h1 : (1 : D) ∈ V) {S : Set D}
    (hS : Subfield.closure S = ⊤) (hm : ∀ a ∈ S, ∀ b ∈ V, b * a ∈ V) : V = ⊤ := by
  have stable : ∀ a ∈ Subfield.closure S, ∀ b ∈ V, b * a ∈ V := by
    intro a ha
    induction ha using Subfield.closure_induction with
    | mem a ha => exact hm a ha
    | one => simpa only [mul_one] using fun b (hb : b ∈ V) => hb
    | add a c _ _ ha hc =>
      intro b hb
      rw [mul_add]
      exact V.add_mem (ha b hb) (hc b hb)
    | neg a _ ha =>
      intro b hb
      rw [mul_neg]
      exact V.neg_mem (ha b hb)
    | mul a c _ _ ha hc =>
      intro b hb
      rw [← mul_assoc]
      exact hc _ (ha b hb)
    | inv a _ ha =>
      intro b hb
      by_cases h : a = 0
      · simp [h]
      let f : V →ₗ[F] V :=
        { toFun := fun x => ⟨x.val * a, ha x.val x.2⟩
          map_add' := fun x y => Subtype.ext (add_mul x.val y.val a)
          map_smul' := fun r x => Subtype.ext (mul_assoc r.val x.val a) }
      have hf : Function.Injective f := fun x y hxy =>
        Subtype.ext (mul_right_cancel₀ h (congrArg Subtype.val hxy))
      obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hf ⟨b, hb⟩
      have he : c.val * a = b := congrArg Subtype.val hc
      rw [← he, mul_inv_cancel_right₀ h]
      exact c.2
  refine eq_top_iff.2 fun a _ => ?_
  simpa only [one_mul] using stable a (by rw [hS]; exact Subfield.mem_top _) 1 h1

namespace CrossedProduct

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M : Subgroup G} {i : DivRep (X.sub L)} {ι : Type u} {s : ι → L}

theorem unitHom_mul_inv_mem (i : DivRep (X.sub L)) {v w : X.homogeneousUnits L}
    (h : (X.degree L v : G) * (X.degree L w : G)⁻¹ ∈ M) :
    (X.unitHom i (v * w⁻¹) : i.D) ∈ X.coefficientField i M := by
  apply X.unitClosure_le_coefficientField i M
  apply unit_mem_unitClosure
  rw [map_mul, map_inv]
  exact h

theorem span_transversal [Finite ι] (hi : i.IsEpic)
    (hs : ∀ g : L, ∃ a, (g : G) * (s a : G)⁻¹ ∈ M) :
    Submodule.span (X.coefficientField i M)
      (Set.range fun a => i.map (X.subUnit L (s a))) = ⊤ := by
  let F := X.coefficientField i M
  let f := fun a => i.map (X.subUnit L (s a))
  let V := Submodule.span F (Set.range f)
  let _ : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range f)
  have hmem : ∀ v : X.homogeneousUnits L, (X.unitHom i v : i.D) ∈ V := by
    intro v
    obtain ⟨a, ha⟩ := hs (X.degree L v)
    let w := X.lift L (s a)
    have hw : (X.unitHom i w : i.D) ∈ V := Submodule.subset_span ⟨a, rfl⟩
    have hc : (X.unitHom i (v * w⁻¹) : i.D) ∈ F :=
      X.unitHom_mul_inv_mem i (by rw [show X.degree L w = s a from X.degree_lift L _]; exact ha)
    have h := V.smul_mem (⟨_, hc⟩ : F) hw
    change (X.unitHom i (v * w⁻¹) : i.D) * (X.unitHom i w : i.D) ∈ V at h
    rwa [← Units.val_mul, ← map_mul, inv_mul_cancel_right] at h
  refine span_eq_top_of_mul_mem V ?_ (X.unitClosure_top i hi) ?_
  · simpa only [map_one, Units.val_one] using hmem 1
  rintro _ ⟨v, _, rfl⟩ b hb
  change b * (X.unitHom i v : i.D) ∈ V
  change b ∈ Submodule.span F (Set.range f) at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact (show (X.unitHom i (X.lift L (s a)) : i.D) * (X.unitHom i v : i.D) ∈ V by
      rw [← Units.val_mul, ← map_mul]
      exact hmem _)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact V.add_mem hx hy
  | smul c x _ hx =>
    change c.val * x * _ ∈ V
    rw [mul_assoc]
    exact V.smul_mem c hx

theorem linearIndependent_transversal [Finite ι] (h : M ≤ L) (hi : X.IsLinnell L i)
    (hs : ∀ a b, (s a : G) * (s b : G)⁻¹ ∈ M → a = b) :
    LinearIndependent (X.coefficientField i M) (fun a => i.map (X.subUnit L (s a))) := by
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  apply (linearIndependent_equiv e).mp
  exact hi.2.2 _ h _ (s ∘ e) (fun a b hab => e.injective (hs _ _ hab))

theorem finiteIndexSpan : FiniteIndexSpan.{u} := by
  intro G K _ _ Y L M i _ hi ι _ s hs
  exact Y.span_transversal hi hs

theorem linnellTransversalBasis : LinnellTransversalBasis.{u} := by
  intro G K _ _ Y L M i h hi ι _ s hs hd
  exact ⟨Y.linearIndependent_transversal h hi hd, Y.span_transversal hi.2.1 hs⟩

end CrossedProduct

end B0192
