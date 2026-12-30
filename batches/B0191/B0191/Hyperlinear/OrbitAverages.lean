module

public import B0191.Hyperlinear.OrbitLimits

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal
open scoped InnerProductSpace

variable {G : Type} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]

def orbitAverage (S : Finset G) (v : G → E) : ℕ → G → E
  | 0, g => v g
  | m + 1, g => (S.card : ℂ)⁻¹ • ∑ s ∈ S, orbitAverage S v m (g * s)

theorem orbitAverage_representation (S : Finset G) (π : UnitaryRepresentation G E)
    (x : E) (m : ℕ) (g : G) :
    orbitAverage S (fun a => π a x) m g = π g ((unitaryFinsetMarkov π S)^[m] x) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [orbitAverage, Function.iterate_succ_apply']
    simp only [ih, unitaryFinsetMarkov, map_mul, map_smul, map_sum]
    rfl

theorem tendsto_inner_orbitAverage (S : Finset G)
    {v : ∀ n, G → H n} {u : G → E}
    (ht : ∀ g h : G, Tendsto (fun n => ⟪v n g, v n h⟫_ℂ)
      (hyperfilter ℕ) (𝓝 ⟪u g, u h⟫_ℂ)) (i j : ℕ) (g h : G) :
    Tendsto (fun n => ⟪orbitAverage S (v n) i g, orbitAverage S (v n) j h⟫_ℂ)
      (hyperfilter ℕ) (𝓝 ⟪orbitAverage S u i g, orbitAverage S u j h⟫_ℂ) := by
  induction i generalizing g with
  | zero =>
    induction j generalizing h with
    | zero => exact ht g h
    | succ j ih =>
      simp only [orbitAverage, inner_smul_right, inner_sum]
      exact (tendsto_finsetSum _ fun s _ => ih (h * s)).const_mul _
  | succ i ih =>
    simp only [orbitAverage, inner_smul_left, sum_inner]
    exact (tendsto_finsetSum _ fun s _ => ih (g * s)).const_mul _

theorem tendsto_norm_orbitAverage_sub (S : Finset G)
    {v : ∀ n, G → H n} {u : G → E}
    (ht : ∀ g h : G, Tendsto (fun n => ⟪v n g, v n h⟫_ℂ)
      (hyperfilter ℕ) (𝓝 ⟪u g, u h⟫_ℂ)) (i j : ℕ) (g h : G) :
    Tendsto (fun n => ‖orbitAverage S (v n) i g - orbitAverage S (v n) j h‖)
      (hyperfilter ℕ) (𝓝 ‖orbitAverage S u i g - orbitAverage S u j h‖) := by
  have he := tendsto_inner_orbitAverage S ht
  have hh := ((he i i g g).sub (he i j g h)).sub ((he j i h g).sub (he j j h h))
  simp only [← inner_sub_right, ← inner_sub_left] at hh
  have hh' := hh.norm.sqrt
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs,
    abs_norm, Real.sqrt_sq (norm_nonneg _)] using hh'

theorem exists_average_limit (v : ∀ n, G → H n) (B : G → ℝ)
    (hb : ∀ n g, ‖v n g‖ ≤ B g) (hi : HasInvariantGram v) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (π : UnitaryRepresentation G E) (x : E),
      ∀ (S : Finset G) (i j : ℕ) (g h : G),
      Tendsto (fun n => ‖orbitAverage S (v n) i g - orbitAverage S (v n) j h‖)
        (hyperfilter ℕ)
        (𝓝 ‖π g ((unitaryFinsetMarkov π S)^[i] x) - π h ((unitaryFinsetMarkov π S)^[j] x)‖) := by
  obtain ⟨K, _, _, _, π, x, hx⟩ := exists_orbit_limit v B hb hi
  refine ⟨K, inferInstance, inferInstance, inferInstance, π, x, fun S i j g h => ?_⟩
  have he := tendsto_norm_orbitAverage_sub S (u := fun a => π a x) hx i j g h
  rwa [orbitAverage_representation, orbitAverage_representation] at he

end

end B0191
