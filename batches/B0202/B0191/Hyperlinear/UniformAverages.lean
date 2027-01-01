module

public import B0191.Hyperlinear.FixedVectors

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal
open scoped InnerProductSpace

variable {G : Type} [Group G] {H : ℕ → Type*}
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  (Q : KazhdanPair.{0,0} G) (S : Finset G) (hs : 1 ∈ S) (hq : Q.generators ⊆ S)

def AverageBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : G → E) (ε : ℝ) (m : ℕ) (T : Finset G) (g : G) : Prop :=
  ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, ∀ u ∈ T, ∀ w ∈ T,
    Q.kazhdanConstant * ‖orbitAverage S v i u - orbitAverage S v j w‖ <
      (kazhdanMarkovContractionFactor Q S ^ i + kazhdanMarkovContractionFactor Q S ^ j) *
        ‖v g - v 1‖ + ε

include hs hq in
theorem eventually_average_bound (v : ∀ n, G → H n) (B : G → ℝ)
    (hb : ∀ n g, ‖v n g‖ ≤ B g) (hi : HasInvariantGram v)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) (T : Finset G) :
    ∃ g ∈ S, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), AverageBound Q S (v n) ε m T g := by
  obtain ⟨E, _, _, _, π, x, ht⟩ := exists_average_limit v B hb hi
  obtain ⟨g, hg, he⟩ := kazhdan_average_distance π S Q hs hq x
  refine ⟨g, hg, ?_⟩
  unfold AverageBound
  refine (eventually_all_finset _).mpr fun i _ =>
    (eventually_all_finset _).mpr fun j _ =>
    (eventually_all_finset _).mpr fun u _ =>
    (eventually_all_finset _).mpr fun w _ => ?_
  have h₁ := (ht S i j u w).const_mul Q.kazhdanConstant
  have h₂ : Tendsto (fun n => ‖v n g - v n 1‖) (hyperfilter ℕ) (𝓝 ‖π g x - x‖) := by
    simpa [orbitAverage] using ht S 0 0 g 1
  exact h₁.eventually_lt ((h₂.const_mul _).add_const ε)
    ((he i j u w).trans_lt (lt_add_of_pos_right _ hε))

variable {X : ℕ → Type*} [∀ n, Nonempty (X n)]

include hs hq in
theorem uniform_average_bound (v : ∀ n, X n → G → H n) (B : G → ℝ)
    (hb : ∀ n x g, ‖v n x g‖ ≤ B g)
    (hi : ∀ x : ∀ n, X n, HasInvariantGram (fun n => v n (x n)))
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) (T : Finset G) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ x, ∃ g ∈ S, AverageBound Q S (v n x) ε m T g := by
  classical
  let R (n) (x : X n) := ∃ g ∈ S, AverageBound Q S (v n x) ε m T g
  have aux (n) : ∃ x : X n, R n x → ∀ y, R n y := by
    by_cases h : ∀ y, R n y
    · exact ⟨Classical.choice inferInstance, fun _ => h⟩
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun h => (hx h).elim⟩
  choose x hx using aux
  obtain ⟨g, hg, he⟩ := eventually_average_bound Q S hs hq (fun n => v n (x n))
    B (fun n => hb n (x n)) (hi x) hε m T
  filter_upwards [he] with n hn
  exact hx n ⟨g, hg, hn⟩

end

end B0191
