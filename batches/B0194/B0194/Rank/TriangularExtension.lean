module

public import B0194.Rank.TriangularRepresentation
public import B0194.Rank.DivisionExtension

@[expose] public noncomputable section

namespace B0194

open Matrix SylvesterRank

variable {R S D I J : Type*} [Ring R] [Ring S] [DivisionRing D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (φ : R →+* D) (f : D →+* Matrix I I S) (g : D →+* Matrix J J S)
  (d : R →+ Matrix I J S)
  (h : ∀ x y, d (x * y) = f (φ x) * d y + d x * g (φ y))
  (hc : Subfield.closure (Set.range φ) = ⊤)
  (F : D →+* Matrix (I ⊕ J) (I ⊕ J) S)

def upperRight : D →+ Matrix I J S where
  toFun x := (F x).toBlocks₁₂
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

include hc in
theorem triangular_of_extension
    (he : F.comp φ = triangularRepresentation (f.comp φ) (g.comp φ) d h)
    (x : D) : F x = fromBlocks (f x) (upperRight F x) 0 (g x) := by
  suffices ∃ y, F x = fromBlocks (f x) y 0 (g x) by
    obtain ⟨y, hy⟩ := this
    change F x = fromBlocks _ (F x).toBlocks₁₂ _ _
    rw [hy, toBlocks_fromBlocks₁₂]
  have hx : x ∈ Subfield.closure (Set.range φ) := hc.symm ▸ (Subfield.mem_top x)
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact ⟨d r, DFunLike.congr_fun he r⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb, fromBlocks_add]⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by simp [ha, fromBlocks_neg]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨f x * b + a * g y, by simp [ha, hb, fromBlocks_multiply]⟩
  | inv x _ hx =>
    by_cases hz : x = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨a, ha⟩ := hx
    let b := -(f x⁻¹ * a * g x⁻¹)
    let B := fromBlocks (f x⁻¹) b 0 (g x⁻¹)
    have hf : f x * f x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    have hg : g x * g x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    have hb : f x * b = -(a * g x⁻¹) := by
      unfold b
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf, Matrix.one_mul]
    have hu : F x * B = 1 := by
      rw [ha]
      simp [B, fromBlocks_multiply, hb, hf, hg]
    refine ⟨b, show F x⁻¹ = B from ?_⟩
    rw [← mul_one (F x⁻¹), ← hu, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul]

include hc in
theorem existsUnique_derivation_of_triangular
    (hf : ∃! F : D →+* Matrix (I ⊕ J) (I ⊕ J) S,
      F.comp φ = triangularRepresentation (f.comp φ) (g.comp φ) d h) :
    ∃! e : D →+ Matrix I J S, (∀ x y, e (x * y) = f x * e y + e x * g y) ∧
      ∀ r, e (φ r) = d r := by
  obtain ⟨F, he, hu⟩ := hf
  have ht := triangular_of_extension φ f g d h hc F he
  refine ⟨upperRight F, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    change (F (x * y)).toBlocks₁₂ = _
    rw [map_mul, ht x, ht y, fromBlocks_multiply, toBlocks_fromBlocks₁₂]
  · intro r
    change (F.comp φ r).toBlocks₁₂ = _
    rw [he]
    rfl
  rintro e ⟨he', hd⟩
  have hh := hu (triangularRepresentation f g e he') (by
    refine RingHom.ext fun r => ?_
    change fromBlocks (f (φ r)) (e (φ r)) 0 (g (φ r)) = _
    rw [hd]
    rfl)
  rw [← hh]
  rfl

end B0194
