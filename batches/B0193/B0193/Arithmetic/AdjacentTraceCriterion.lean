module

public import B0193.Arithmetic.CyclicTraceLowerBound
public import B0193.Arithmetic.UnramifiedSpecialization
public import B0193.Arithmetic.PlaneInertia

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology Pointwise

theorem finite_inertia_image {p d : ℕ} [Fact p.Prime] {K Ω D : Type}
    [Field K] [Field Ω] [Algebra K Ω] [CommGroup D]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p))
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (n : ℕ)
    (hw : ∃ w ∈ finiteInertia K Ω, π w ≠ 1)
    (hi : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) :
    ∃ w ∈ finiteInertia K Ω, q w ≠ 1 := by
  obtain ⟨w, ⟨P, hm, h⟩, hn⟩ := hw
  have he := inertia_image_ne_bot π (I := P.inertia (Ω ≃ₐ[K] Ω)) (Ideal.mem_inertia.mpr h) hn
  let a : Multiplicative (PadicInt p) := .ofAdd 1
  obtain ⟨g, hg, eg⟩ := hi P hm he (show axisHom p D n a ∈ (axisHom p D n).range from ⟨a, rfl⟩)
  refine ⟨g, ⟨P, hm, Ideal.mem_inertia.mp hg⟩, ?_⟩
  rw [eg]
  intro hz
  have ha : a = 1 := axis_injective p D n (hz.trans (map_one _).symm)
  exact one_ne_zero (α := PadicInt p) (congrArg Multiplicative.toAdd ha)

theorem adjacent_trace_criterion : Statements.AdjacentTraceCriterion := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ hw G V X j R T W U
  obtain ⟨ν, cν, μ, cμ, ha, hi, fg, all⟩ :=
    unramified_specialization p d K Ω π cπ sπ
  obtain ⟨ν', μ', cν', cμ', ha', hi', fg', lower⟩ :=
    cyclic_trace_lower_bound p d K Ω π cπ sπ
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) :=
    (isClosed_singleton (x := (1 : Multiplicative V))).preimage cπ
  obtain ⟨_, _, _, _, _, uniq⟩ := unramified_module p K Ω π.ker hc
  obtain ⟨ν₀, c₀, _, _, unique⟩ := unramified_finite_generation p (d + 2) K Ω π cπ sπ
  have hv : ν' = ν := (uniq ν' cν').trans (uniq ν cν).symm
  subst ν'
  have hv : ν₀ = ν := (uniq ν₀ c₀).trans (uniq ν cν).symm
  subst ν₀
  have hm : μ' = μ := (unique μ' ⟨cμ', ha', hi', fg'⟩).trans
    (unique μ ⟨cμ, ha, hi, fg⟩).symm
  subst μ'
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  have hwx : W → Statements.PseudoNull R X := by
    rintro ⟨m, q, n, cq, sq, hk, hq, hI, τ, hτ, hd, k, hk₀, hk₁, he⟩
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    let : TopologicalSpace D := ⊥
    let : DiscreteTopology D := ⟨rfl⟩
    by_contra hn
    have hl := ((lower hn m q cq sq hk n hq hI τ hτ hd).2 k hk₁).2
    have hl' : p ≤ 1 := Nat.le_of_mul_le_mul_right
      (hl.trans (he.symm.le.trans (one_mul _).symm.le)) Nat.card_pos
    exact hp.out.one_lt.not_ge hl'
  have huw : U → W := by
    rintro ⟨b, _, B, m₀, hu⟩
    exact ⟨m₀, _, m₀ + 1 + B, hu m₀ le_rfl _ le_rfl⟩
  suffices hxu : Statements.PseudoNull R X → U from
    ⟨ν, μ, cν, cμ, ha, hi, fg, ⟨huw ∘ hxu, hwx⟩, ⟨hxu, hwx ∘ huw⟩⟩
  intro hx
  obtain ⟨S, hs, hdim, hS⟩ := plane_inertia p d K Ω π cπ sπ
  obtain ⟨b, r, t, hb, _, _, m₀, hf⟩ := (all S hs hdim).mp hx
  obtain ⟨hb₀, _, hu, _, hv, _, _⟩ := hb
  obtain ⟨B, L, hB⟩ := hS b hu hv
  obtain ⟨cb, _, hcoord⟩ := plane_coordinates p d G π cπ sπ b
  refine ⟨b, hb₀, B, max m₀ L, ?_⟩
  intro m hm n hn
  let D := Multiplicative (ZMod (p ^ (m + 1)))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let q := (planeReduction p (m + 1)).comp (planeCoordinates π b)
  have cq : Continuous q := (plane_reduction p (m + 1)).1.comp cb
  obtain ⟨sq, he, ht⟩ := hcoord (m + 1)
  have hk : π.ker ≤ q.ker := by
    intro g hg
    unfold q
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have hz : planeCoordinates π b g = 1 := by
      simp [planeCoordinates, MonoidHom.mem_ker.mp hg]
    rw [hz, map_one]
  have hI (P : Ideal (integralClosure ℤ Ω)) (hP : P.IsMaximal)
      (hp' : (P.inertia G).map π ≠ ⊥) : (axisHom p D n).range ≤ (P.inertia G).map q :=
    (hB (m + 1) n hn P hP hp').1
  have hq := finite_inertia_image π q n hw hI
  obtain ⟨τ, hτ⟩ := sπ (.ofAdd ((p ^ m) • b 1))
  have eq : q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) := by
    have hz := ht ((p ^ m : ℕ) : PadicInt p) τ (by
      rw [Nat.cast_smul_eq_nsmul]
      exact hτ)
    rw [map_natCast, Nat.cast_pow] at hz
    exact hz
  have hd (P : Ideal (integralClosure ℤ Ω)) (hP : P.IsMaximal)
      (_ : (p : integralClosure ℤ Ω) ∈ P) :
      (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q := by
    by_cases hz : (P.inertia G).map π = ⊥
    · exact Or.inl (bot_unique ((Subgroup.map_mono inf_le_left).trans hz.le))
    have hL : L < m + 1 := Nat.lt_succ_of_le ((le_max_right m₀ L).trans hm)
    rcases (hB (m + 1) n hn P hP hz).2 hL with h | h
    · exact Or.inl h
    · right
      rw [eq]
      exact Subgroup.map_mono P.inertia_le_stabilizer h
  refine ⟨cq, sq, hk, hq, hI, τ, eq, hd, ?_⟩
  apply (coinvariant_trace_orders p (d + 2) K Ω π cπ D q cq sq hk (b.coord 0)
    (fun _ => rfl) n hq hI τ p hp.out.pos hd ν cν).1.mp
  unfold q
  rw [he]
  exact hf m ((le_max_left m₀ L).trans hm) τ hτ

end B0193
