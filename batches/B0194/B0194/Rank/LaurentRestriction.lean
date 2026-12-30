module

public import B0194.Rank.CharacterDescent

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {M E D : Type*} [Group M] [DivisionRing E] [DivisionRing D]
  {φ : MonoidAlgebra E M →+* D} {G : Subgroup M} {H : Subgroup G}
  {χ : H →* Multiplicative ℤ} {x y : D} {X : ℤ → D}

theorem LaurentEvaluation.mul_right_constant {ψ : G →* Multiplicative ℤ}
    (hx : LaurentEvaluation φ ψ x X) (hy : LaurentEvaluation φ ψ y (laurentMonomial 0 y)) :
    LaurentEvaluation φ ψ (x * y) (fun i => X i * y) := by
  obtain ⟨a, ha⟩ := hx.boundedBelow
  have he : laurentProduct X (laurentMonomial 0 y) a 0 = fun i => X i * y := by
    funext i
    simp only [laurentProduct, Nat.cast_zero, neg_zero]
    by_cases h : i < -(a : ℤ)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ha i h, zero_mul]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    · simp [laurentMonomial]
    · intro k _ hk
      simp [laurentMonomial, hk]
  rw [← he]
  exact hx.mul a 0 hy ha (fun i hi => ite_eq_right (by omega))

theorem LaurentEvaluation.restrict_lift
    (p : M →* G) (hp : ∀ t : G, p t = t)
    (hx : LaurentEvaluation (φ.comp (mapDomainRingHom E G.subtype)) χ x X) :
    LaurentEvaluation φ (χ.comp (p.subgroupComap H)) x X := by
  induction hx with
  | monomial g a =>
    let t : H.comap p := ⟨g.val.val, by rw [Subgroup.mem_comap, hp]; exact g.property⟩
    have he : p.subgroupComap H t = g := Subtype.ext (hp g.val)
    have hh := LaurentEvaluation.monomial (φ := φ) (χ := χ.comp (p.subgroupComap H)) t a
    simp only [MonoidHom.comp_apply, he] at hh
    simp only [RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single]
    exact hh
  | add _ _ h k => exact h.add k
  | mul a b _ _ ha hb h k => exact h.mul a b k ha hb
  | inv a b _ he hf ha hb hv h => exact h.inv a b he hf ha hb hv

theorem LaurentEvaluation.intertwines
    (p : M →* G) (hp : ∀ t : G, p t = t)
    (hc : ∀ K : Subgroup M, ∀ ψ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap φ) ψ)
    (hx : LaurentEvaluation (φ.comp (mapDomainRingHom E G.subtype)) χ x X)
    (b c : M) (hb : p b = 1) (hd : p c = 1)
    (he : x * φ (single b 1) = φ (single c 1) * x) :
    ∀ d, X d * φ (single b 1) = φ (single c 1) * X d := by
  let ψ := χ.comp (p.subgroupComap H)
  have hv (t : M) (ht : p t = 1) :
      LaurentEvaluation φ ψ (φ (single t 1)) (laurentMonomial 0 (φ (single t 1))) := by
    let u : H.comap p := ⟨t, by rw [Subgroup.mem_comap, ht]; exact H.one_mem⟩
    have hu : p.subgroupComap H u = 1 := Subtype.ext ht
    have hw : ψ u = 1 := by rw [show ψ u = χ _ from rfl, hu, map_one]
    have hh := LaurentEvaluation.monomial (φ := φ) (χ := ψ) u (1 : E)
    rw [hw] at hh
    exact hh
  have hl := hx.restrict_lift p hp
  have hh := ((hl.mul_right_constant (hv b hb)).eq_iff (divisionRank D)
    (divisionRank_faithful D) (divisionRank_isUnit D)
    (fun _ _ _ => rfl) (hc _ ψ) ((hv c hd).mul_constant hl)).mp he
  exact congrFun hh

end B0194
