module

public import B0194.Rank.LeadingDegree
public import B0194.Rank.UltraproductRank

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

universe u v w

variable {G : Type u} [Group G] {E D : Type*} [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) {m n : ℕ}

def divisionSum (T : Finset G) (A : G → Mat E m n) : Mat D m n :=
  Matrix.of fun i j => ∑ g ∈ T, φ (single g (A g i j))

theorem rowRank_translation (a : G) (M : Mat D m n) :
    rowRank (M * Matrix.diagonal (fun _ => φ (single a 1))) = rowRank M := by
  let L : G → Mat D n n := fun b => Matrix.diagonal (fun _ => φ (single b 1))
  have he : M * L a * L a⁻¹ = M := by
    ext i j
    unfold L
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_assoc, ← map_mul, single_mul_single,
      mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, map_one, mul_one]
  exact le_antisymm (rowRank_mul_le _ _).1
    ((congrArg rowRank he.symm).le.trans (rowRank_mul_le _ _).1)

theorem rowRank_divisionSum_singleton (a : G) (A : G → Mat E m n) :
    rowRank (divisionSum φ {a} A) = rowRank (A a) := by
  let ψ := φ.comp (singleOneRingHom : E →+* MonoidAlgebra E G)
  have he : divisionSum φ {a} A =
      (A a).map ψ * Matrix.diagonal (fun _ => φ (single a 1)) := by
    ext i j
    simp only [divisionSum, Matrix.of_apply, Finset.sum_singleton, Matrix.mul_diagonal,
      Matrix.map_apply]
    change _ = φ (single 1 _) * _
    rw [← map_mul, single_mul_single, one_mul, mul_one]
  rw [he, rowRank_translation, rowRank_map_division]

theorem rowRank_characterMatrix_eq {H : Subgroup G} (r : G → H) (T : Finset G)
    (A : G → Mat E m n) (a : G) (hr : ∀ g ∈ T, (r g).val = g * a⁻¹) :
    rowRank (characterMatrix φ r T A) = rowRank (divisionSum φ T A) := by
  have he : characterMatrix φ r T A =
      divisionSum φ T A * Matrix.diagonal (fun _ => φ (single a⁻¹ 1)) := by
    ext i j
    simp only [Matrix.mul_diagonal, divisionSum, Matrix.of_apply, characterMatrix,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hr g hg, ← map_mul, single_mul_single, mul_one]
  rw [he, rowRank_translation]

theorem LocallyIndicable.exists_proper_face (hl : LocallyIndicable G)
    (T : Finset G) (a : G) (ha : a ∈ T) (hn : ∃ g ∈ T, g ≠ a) :
    ∃ V : Finset G, V ⊂ T ∧ V.Nonempty ∧
      ∀ (E : Type v) (D : Type w) [DivisionRing E] [DivisionRing D]
        (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ m n (A : G → Mat E m n), rowRank (divisionSum φ V A) ≤ rowRank (divisionSum φ T A) := by
  let F := T.image (· * a⁻¹)
  let H := Subgroup.closure (F : Set G)
  have hs : ∀ g ∈ T, g * a⁻¹ ∈ H :=
    fun g hg => Subgroup.subset_closure (Finset.mem_image_of_mem (· * a⁻¹) hg)
  have hne : H ≠ ⊥ := by
    obtain ⟨g, hg, hg'⟩ := hn
    intro he
    have hh := hs g hg
    rw [he] at hh
    exact hg' (mul_inv_eq_one.mp hh)
  have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨F, rfl, F.finite_toSet⟩
  obtain ⟨χ, hc⟩ := hl H hne hfg
  let r (g : G) : H := if hg : g ∈ T then ⟨g * a⁻¹, hs g hg⟩ else 1
  have hr (g : G) (hg : g ∈ T) : (r g).val = g * a⁻¹ := by simp [r, hg]
  let f := fun g => (χ (r g)).toAdd
  have ha' : f a = 0 := by
    have h : r a = 1 := Subtype.ext ((hr a ha).trans (mul_inv_cancel a))
    simp [f, h]
  have hnon : ∃ g ∈ T, f g ≠ 0 := by
    by_contra! hz
    have hh : H ≤ χ.ker.map H.subtype := by
      unfold H
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨r g, Multiplicative.toAdd.injective (hz g hg), hr g hg⟩
    obtain ⟨x, hx⟩ := hc (Multiplicative.ofAdd 1)
    obtain ⟨y, hy, he⟩ := hh x.2
    have hxy : y = x := Subtype.ext he
    have hu : χ x = 1 := hxy ▸ (show χ y = 1 from hy)
    rw [hx] at hu
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hu)
  obtain ⟨z, hz, hm⟩ := T.exists_max_image f ⟨a, ha⟩
  let V := T.filter fun g => f g = f z
  have hv : V ⊂ T := by
    obtain ⟨y, hy, hy'⟩ := hnon
    refine ⟨Finset.filter_subset _ _, fun hh => hy' ?_⟩
    exact (Finset.mem_filter.mp (hh hy)).2.trans
      ((Finset.mem_filter.mp (hh ha)).2.symm.trans ha')
  refine ⟨V, hv, ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩, ?_⟩
  intro E D _ _ φ hf m n A
  rw [← rowRank_characterMatrix_eq φ r T A a hr,
    ← rowRank_characterMatrix_eq φ r V A a (fun g hg => hr g (hv.1 hg))]
  exact rowRank_leading_degree_le φ χ r T A (f z) hm hf hfg hc

theorem LocallyIndicable.exists_coefficient (hl : LocallyIndicable G)
    (T : Finset G) (ht : T.Nonempty) :
    ∃ g ∈ T, ∀ (E : Type v) (D : Type w) [DivisionRing E] [DivisionRing D]
      (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
      ∀ m n (A : G → Mat E m n), rowRank (A g) ≤ rowRank (divisionSum φ T A) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨a, ha⟩ := ht
    by_cases hn : ∃ g ∈ T, g ≠ a
    · obtain ⟨V, hv, hv', he⟩ := hl.exists_proper_face T a ha hn
      obtain ⟨g, hg, hg'⟩ := ih V hv hv'
      exact ⟨g, hv.1 hg, fun E D _ _ φ hf m n A =>
        (hg' E D φ hf m n A).trans (he E D φ hf m n A)⟩
    · push Not at hn
      refine ⟨a, ha, ?_⟩
      intro E D _ _ φ _ m n A
      rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, hn⟩, rowRank_divisionSum_singleton]

end B0194
