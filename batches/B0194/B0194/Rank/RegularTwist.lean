module

public import B0194.Rank.RegularRestriction
public import B0194.Rank.CosetHeight
public import B0194.Rank.AmenableWindow

@[expose] public noncomputable section

namespace B0194

open Module MonoidAlgebra Filter Topology
open scoped Classical

variable {H Q C E : Type*} [Group H] [Group Q] [Fintype Q] [Group C] [Fintype C]
  [DivisionRing E] {m n : ℕ}

theorem regularRank_nonneg (A : Mat (MonoidAlgebra E Q) m n) : 0 ≤ regularRank A := by
  unfold regularRank
  positivity

theorem regularRank_le (A : Mat (MonoidAlgebra E Q) m n) : regularRank A ≤ n := by
  let M : Matrix (Fin m × Q) (Fin n × Q) E := fun p r =>
    (A p.1 r.1).coeff (p.2 * r.2⁻¹)
  have hl := (Submodule.span E (Set.range M)).finrank_le
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin] at hl
  change (rowRank M : ℝ) / Fintype.card Q ≤ _
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card Q : ℝ))]
  unfold rowRank
  exact_mod_cast hl

def inverseSupport (A : Mat (MonoidAlgebra E H) m n) : Finset H :=
  Finset.univ.biUnion fun p : Fin m × Fin n => (A p.1 p.2).coeff.support.image Inv.inv

theorem regularRank_twist_bounds (A : Mat (MonoidAlgebra E H) m n)
    (q : H →* Q) (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C)
    (δ : ℝ) (h : HasLocalHeight q χ (inverseSupport A) δ) :
    let r := regularRank (A.map (mapDomain q))
    let r' := regularRank (A.map (mapDomain (q.prod (t.comp χ))))
    r ≤ (1 + δ) * r' ∧ r' ≤ (1 + δ) * r := by
  obtain ⟨S, U, b, hn, _, hu, hb⟩ := h
  have hh (i j g) (hg : g ∈ (A i j).coeff.support) (x) (hx : x ∈ S) :
      (q g)⁻¹ * x ∈ U ∧ t (b ((q g)⁻¹ * x)) = (t (χ g))⁻¹ * t (b x) := by
    have hm : g⁻¹ ∈ inverseSupport A := Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem Inv.inv hg⟩
    obtain ⟨h₁, h₂⟩ := hb _ hm x hx
    rw [map_inv] at h₁ h₂
    exact ⟨h₁, by rw [h₂, map_mul, map_inv, map_inv]⟩
  let f := q.prod (t.comp χ)
  have h₀ (i j g) (hg : g ∈ (A i j).coeff.support) (x : Q × C)
      (hx : x ∈ S ×ˢ Finset.univ) : (f g)⁻¹ * x ∈ U ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨(hh i j g hg _ (Finset.mem_product.mp hx).1).1, Finset.mem_univ _⟩
  have hr := regularRank_restricted q A
    (S := S) (U := U) (fun i j g hg x hx => (hh i j g hg x hx).1)
  have hr' := regularRank_restricted f A h₀
  have he := finiteImageMatrix_prod_row q (t.comp χ) A (S := S) (fun x => t (b x))
    (fun i j g hg x hx => (hh i j g hg x hx).2)
  rw [finrank_rowsOn_product _ _ _ _ he, Finset.card_product, Finset.card_product,
    Finset.card_univ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hr'
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm (S.card : ℝ), mul_comm (U.card : ℝ), mul_assoc, mul_assoc (Fintype.card C : ℝ)
    (U.card : ℝ), mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc] at hr'
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  exact ⟨window_comparison hp hu (regularRank_nonneg _) hr.1 hr'.2,
    window_comparison hp hu (regularRank_nonneg _) hr'.1 hr.2⟩

theorem regularRank_twist_error (A : Mat (MonoidAlgebra E H) m n)
    (q : H →* Q) (χ : H →* Multiplicative ℤ) (t : Multiplicative ℤ →* C)
    {δ : ℝ} (hd : 0 < δ) (h : HasLocalHeight q χ (inverseSupport A) δ) :
    |regularRank (A.map (mapDomain (q.prod (t.comp χ)))) -
      regularRank (A.map (mapDomain q))| ≤ δ * n := by
  obtain ⟨hl, hu⟩ := regularRank_twist_bounds A q χ t δ h
  rw [abs_le]
  have h₁ := regularRank_le (A.map (mapDomain (q.prod (t.comp χ))))
  have h₂ := regularRank_le (A.map (mapDomain q))
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ hd.le],
    by linarith [mul_le_mul_of_nonneg_left h₂ hd.le]⟩

end B0194
