module

public import B0192.Criteria.CommutingSquares.Conjugation
public import B0192.Criteria.CommutingSquares.IntegerLine

public section

namespace B0192.CommutingSquares

universe u

variable {G Q : Type u} [Group G] [Group Q] {p : G →* Q}
  (s : Q → G) (hs : ∀ q, p (s q) = q)

include hs in
theorem exists_sign (hc : ∀ a b : p.ker, a * b = b * a)
    (χ : Character p.ker) (hn : ∃ x, (χ x).toAdd ≠ 0) (h : ∀ q, Eigen p s χ q) :
    ∃ ε : Q → ℤ, (∀ q, ε q = 1 ∨ ε q = -1) ∧ ε 1 = 1 ∧
      (∀ q r, ε (q * r) = ε q * ε r) ∧
      ∀ q x, (χ (conjugation p (s q) x)).toAdd = ε q * (χ x).toAdd := by
  unfold Eigen at h
  choose ε he ha using h
  obtain ⟨x, hx⟩ := hn
  refine ⟨ε, he, ?_, ?_, ha⟩
  · apply mul_right_cancel₀ hx
    rw [← ha, one_mul, conjugation_eq hc (g := s 1) (h := 1) (by rw [hs, map_one])]
    rw [show conjugation p 1 x = x from
      Subtype.ext (show 1 * x.val * (1 : G)⁻¹ = x.val by simp)]
  intro q r
  apply mul_right_cancel₀ hx
  rw [← ha, conjugation_eq hc (g := s (q * r)) (h := s q * s r)
    (by rw [hs, map_mul, hs, hs]), conjugation_mul, ha, ha, mul_assoc]

include hs in
theorem exists_action [Finite Q] (hc : ∀ a b : p.ker, a * b = b * a)
    (χ : Character p.ker) (hn : ∃ x, (χ x).toAdd ≠ 0) (h : ∀ q, Eigen p s χ q) :
    ∃ T : TreeAction G, ∀ (x : p.ker) (v : T.V), x.val • v = v → χ x = 1 := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨ε, he, ho, hm, ha⟩ := exists_sign s hs hc χ hn h
  have sq (q) : ε q * ε q = 1 := by
    rcases he q with hq | hq <;> rw [hq] <;> ring
  let b (g : G) (q : Q) := ε q * (χ (sectionCocycle s hs q g)).toAdd
  have hb (g k : G) (q : Q) : b (g * k) q = b g q + ε (p g) * b k (q * p g) := by
    unfold b
    rw [sectionCocycle_mul, map_mul, toAdd_mul, hm, mul_add,
      show ε (p g) * (ε q * ε (p g) * (χ (sectionCocycle s hs (q * p g) k)).toAdd) =
        ε q * (χ (sectionCocycle s hs (q * p g) k)).toAdd from by
          rw [← mul_assoc, mul_left_comm (ε (p g)) (ε q), sq, mul_one]]
  let c (g : G) := ∑ q, b g q
  have hmul (g k : G) : c (g * k) = c g + ε (p g) * c k := by
    unfold c
    simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ q, b k (q * p g) = ∑ q, b k q from Equiv.sum_comp (Equiv.mulRight (p g)) (b k)]
  let T := IntegerLine.action (fun g => ε (p g)) c (fun g => he (p g))
    (by rw [map_one, ho]) (fun g k => by rw [map_mul, hm]) hmul
  refine ⟨T, fun x v hv => ?_⟩
  have hx : p x.val = 1 := x.2
  have hc' : c x.val = (Fintype.card Q : ℤ) * (χ x).toAdd := by
    have hg (q) : b x.val q = (χ x).toAdd := by
      have hh : sectionCocycle s hs q x.val = conjugation p (s q) x := by
        apply Subtype.ext
        change s q * x.val * (s (q * p x.val))⁻¹ = s q * x.val * (s q)⁻¹
        rw [hx, mul_one]
      unfold b
      rw [hh, ha, ← mul_assoc, sq, one_mul]
    simp only [c, hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let y : ULift.{u} ℤ := v
  have ht : 2 * c x.val + ε (p x.val) * y.down = y.down :=
    congrArg (fun z : T.V => (show ULift.{u} ℤ from z).down) hv
  rw [hx, ho, one_mul] at ht
  have hz : c x.val = 0 := by omega
  rw [hc'] at hz
  have hp : (Fintype.card Q : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz' := (mul_eq_zero.mp hz).resolve_left hp
  exact congrArg Multiplicative.ofAdd hz'

end B0192.CommutingSquares
