module

public import B0192.GraphRing.FaithfulRepresentation

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct

open MulAction VertexDiagram

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

def IsVertexEntry (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (x y : T.V) (a : X.treeRing T i) : Prop :=
  a = 0 ∨ (orbitRep G y = orbitRep G x ∧ ∃ c : (i (orbitRep G y)).D,
    (frame T X i x : X.treeRing T i) * a * ↑(frame T X i y)⁻¹ =
      X.vertexMap T i (orbitRep G y) c)

namespace IsVertexEntry

variable {x y z : T.V} {a b : X.treeRing T i}

theorem zero : IsVertexEntry T X i x y 0 := Or.inl rfl

theorem add (ha : IsVertexEntry T X i x y a) (hb : IsVertexEntry T X i x y b) :
    IsVertexEntry T X i x y (a + b) := by
  rcases ha with rfl | ⟨h, c, hc⟩
  · rwa [zero_add]
  rcases hb with rfl | ⟨-, d, hd⟩
  · rw [add_zero]; exact .inr ⟨h, c, hc⟩
  exact .inr ⟨h, c + d, by rw [mul_add, add_mul, hc, hd, map_add]⟩

theorem neg (ha : IsVertexEntry T X i x y a) : IsVertexEntry T X i x y (-a) := by
  rcases ha with rfl | ⟨h, c, hc⟩
  · exact .inl neg_zero
  exact .inr ⟨h, -c, by rw [mul_neg, neg_mul, hc, map_neg]⟩

theorem mul (ha : IsVertexEntry T X i x y a) (hb : IsVertexEntry T X i y z b) :
    IsVertexEntry T X i x z (a * b) := by
  rcases ha with rfl | ⟨h, c, hc⟩
  · exact .inl (zero_mul _)
  rcases hb with rfl | ⟨k, d, hd⟩
  · exact .inl (mul_zero _)
  have he : ∃ t, X.vertexMap T i (orbitRep G y) c = X.vertexMap T i (orbitRep G z) t := by
    rw [k]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := he
  refine .inr ⟨k.trans h, t * d, ?_⟩
  rw [map_mul, ← ht, ← hc, ← hd]
  simp [mul_assoc]

theorem sum {α : Type*} (s : Finset α) (f : α → X.treeRing T i)
    (h : ∀ j ∈ s, IsVertexEntry T X i x y (f j)) :
    IsVertexEntry T X i x y (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

theorem vertex (P : VertexDiagram T X i) (x : T.V) (c : (i x).D) :
    IsVertexEntry T X i x x (X.vertexMap T i x c) :=
  .inr ⟨rfl, _, (P.vertex_eq x c).symm⟩

theorem unit (u : X.homogeneousUnits ⊤) (hu : X.totalDegree u • y = x) :
    IsVertexEntry T X i x y (X.treeRingOf T i (X.homogeneousValue u)) := by
  have h : orbitRep G y = orbitRep G x := by rw [← hu, orbitRep_smul]
  let v := X.vertexLift T x * u * (X.vertexLift T y)⁻¹
  have hv : X.totalDegree v • orbitRep G y = orbitRep G y := by
    unfold v
    rw [map_mul, map_mul, map_inv, mul_smul, ← X.vertexLift_smul T y, inv_smul_smul,
      mul_smul, hu, X.vertexLift_smul, X.vertexLift_smul, h]
  refine .inr ⟨h, (i _).map (X.stabilizerElement T _ _ hv), ?_⟩
  rw [X.vertexMap_apply]
  change _ = X.treeRingOf T i (X.homogeneousValue v)
  unfold v
  rw [X.homogeneousValue_mul, X.homogeneousValue_mul, map_mul, map_mul]
  rfl

theorem inverse (ha : IsVertexEntry T X i x y a) (hn : a ≠ 0) :
    ∃ b, IsVertexEntry T X i y x b ∧ b * a = 1 ∧ a * b = 1 := by
  obtain ⟨h, c, hc⟩ := ha.resolve_left hn
  have he : a = (↑(frame T X i x)⁻¹ : X.treeRing T i) *
      X.vertexMap T i (orbitRep G y) c * frame T X i y := by
    rw [← hc]
    simp [mul_assoc]
  have hne : c ≠ 0 := fun h0 => hn (by rw [he, h0, map_zero, mul_zero, zero_mul])
  let b := (↑(frame T X i y)⁻¹ : X.treeRing T i) *
    X.vertexMap T i (orbitRep G y) c⁻¹ * frame T X i x
  refine ⟨b, .inr ⟨h.symm, ?_⟩, ?_, ?_⟩
  · have hb : (frame T X i y : X.treeRing T i) * b * ↑(frame T X i x)⁻¹ =
        X.vertexMap T i (orbitRep G y) c⁻¹ := by simp [b, mul_assoc]
    rw [hb, ← h]
    exact ⟨_, rfl⟩
  · rw [he]
    simp only [b, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (X.vertexMap _ _ _ _), ← map_mul, inv_mul_cancel₀ hne, map_one,
      one_mul, Units.inv_mul]
  · rw [he]
    simp only [b, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (X.vertexMap _ _ _ _), ← map_mul, mul_inv_cancel₀ hne, map_one,
      one_mul, Units.inv_mul]

theorem factor (P : VertexDiagram T X i) (ha : IsVertexEntry T X i x y a) (hn : a ≠ 0) :
    ∃ (u : X.homogeneousUnits ⊤) (c : (i y).D), X.totalDegree u • y = x ∧
      a = X.treeRingOf T i (X.homogeneousValue u) * X.vertexMap T i y c := by
  obtain ⟨h, c, hc⟩ := ha.resolve_left hn
  obtain ⟨d, rfl⟩ := (P.vertex y).surjective c
  refine ⟨(X.vertexLift T x)⁻¹ * X.vertexLift T y, d, ?_, ?_⟩
  · rw [map_mul, map_inv, mul_smul, X.vertexLift_smul, h, ← X.vertexLift_smul T x,
      inv_smul_smul]
  rw [P.vertex_eq] at hc
  rw [X.homogeneousValue_mul, map_mul]
  change a = (↑(frame T X i x)⁻¹ : X.treeRing T i) * frame T X i y * X.vertexMap T i y d
  have hh := congrArg (fun z => (↑(frame T X i x)⁻¹ : X.treeRing T i) * z * frame T X i y) hc
  simpa [mul_assoc] using hh

end IsVertexEntry

end B0192.CrossedProduct

end
