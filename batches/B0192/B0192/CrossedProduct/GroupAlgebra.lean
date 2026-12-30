module

public import B0192.GraphRing.TransportRank
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace B0192

open MonoidAlgebra

universe u

variable (K G : Type u) [DivisionRing K] [Group G]

noncomputable def groupAlgebra : CrossedProduct K G where
  R := MonoidAlgebra K G
  coeff := singleOneRingHom
  unit g := ⟨of K G g, of K G g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩
  bijective := by
    have he (f : G →₀ K) : f.sum (fun g d => single (1 : G) d * of K G g) = ofCoeff f := by
      simpa only [of_apply, single_mul_single, one_mul, mul_one] using
        (sum_coeff_single (ofCoeff f))
    change Function.Bijective (fun f : G →₀ K => f.sum fun g d => single (1 : G) d * of K G g)
    simp_rw [he]
    exact coeffEquiv.symm.bijective
  conj g d := by
    refine ⟨d, ?_⟩
    change of K G g * single (1 : G) d = single (1 : G) d * of K G g
    simp [of_apply]
  mul g h := by
    refine ⟨1, ?_⟩
    change of K G g * of K G h = single (1 : G) 1 * of K G (g * h)
    rw [← map_mul, show single (1 : G) (1 : K) = 1 from rfl, one_mul]

theorem exists_divisionRing_groupAlgebra (hg : IsHughesFreeEmbeddable G) :
    ∃ (D : Type u) (_ : DivisionRing D) (f : MonoidAlgebra K G →+* D),
      Function.Injective f ∧ Subfield.closure (Set.range f) = ⊤ ∧
        ∀ (L : Subgroup G) (n : ℕ) (g : Fin n → G),
          (∀ a b, g a * (g b)⁻¹ ∈ L → a = b) →
          LinearIndependent
            (Subfield.closure (f '' {x | x ∈ (groupAlgebra K G).sub L}))
            (fun j => f (of K G (g j))) := by
  let X := groupAlgebra K G
  obtain ⟨E, he⟩ := hg.2 K X
  have hl := X.isLinnell_of_isHughesFree he
  refine ⟨E.D, E.divisionRing, X.totalMap E, ?_, ?_, fun L n g h => ?_⟩
  · intro x y heq
    exact congrArg Subtype.val (hl.1 heq)
  · have h : Set.range (X.totalMap E) = Set.range E.map :=
      Set.ext fun _ => ⟨fun ⟨x, hx⟩ => ⟨X.topInclusion x, hx⟩, fun ⟨x, hx⟩ => ⟨x.val, hx⟩⟩
    exact (congrArg Subfield.closure h).trans hl.2.1
  · have hF : Subfield.closure (X.totalMap E '' {x | x ∈ X.sub L}) =
        X.coefficientField E L := by
      unfold CrossedProduct.coefficientField
      congr 1
      ext z
      exact ⟨fun ⟨x, hx, hz⟩ => ⟨X.topInclusion x, hx, hz⟩,
        fun ⟨x, hx, hz⟩ => ⟨x.val, hx, hz⟩⟩
    change LinearIndependent (Subfield.closure (X.totalMap E '' {x | x ∈ X.sub L}))
      (fun j => X.totalMap E (X.unit (g j)))
    rw [hF]
    exact hl.2.2 L le_top n (fun j => ⟨g j, Subgroup.mem_top _⟩) h

end B0192
