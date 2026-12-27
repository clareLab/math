module

public import B0153.Parameter
public import B0153.Statements.Main
public import B0153.Corollaries
public import B0078.Twist.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

open KMod Curve

theorem _root_.B0153.kroneckerAgreeOnTestFamilies :
    B0153.Statements.KroneckerAgreeOnTestFamilies := by
  intro ι t T P hP U hU
  obtain ⟨Q, hQP, hQU, hQ, hC⟩ := B0153.exists_parameter_in
    (fun l => Rep.toKMod (T l)) Mk.V₀ Nk.V₀ P hP U hU
  refine ⟨Q, hQP, hQU, fun X => ?_, fun X => ?_, fun l => ?_, fun k hk {z₀ z₁} Z h => ?_⟩
  · rw [Rep.finrank_hom, Rep.finrank_hom,
      (isoTwistM Q).hdim_right, (isoTwistN Q).hdim_right]
    exact twist_hom_order_in Q _
  · rw [Rep.finrank_hom, Rep.finrank_hom,
      (isoTwistM Q).hdim_left, (isoTwistN Q).hdim_left]
    exact twist_hom_order_out Q _
  · obtain ⟨h1, h2⟩ := twist_hom_dims (Rep.toKMod (T l)) Q (hC l).1 (hC l).2
    refine ⟨?_, ?_⟩
    · rw [Rep.finrank_hom, Rep.finrank_hom,
        (isoTwistM Q).hdim_right, (isoTwistN Q).hdim_right]
      exact h1
    · rw [Rep.finrank_hom, Rep.finrank_hom,
        (isoTwistM Q).hdim_left, (isoTwistN Q).hdim_left]
      exact h2
  · obtain ⟨W', ⟨s⟩⟩ := OrbitClosure.exists_ses_of_degenerates h
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact (twist_no_ses hQ n (Rep.toKMod Z) W').false
      (s.ofIso (isoTwistNZ Q (n + 1) Z) ((isoTwistMZ Q (n + 1) Z).sumCongr (Iso.refl _))
        (Iso.refl _))

theorem _root_.B0153.kroneckerAgreeOnCountableTests :
    B0153.KroneckerAgreeOnCountableTests := by
  intro t T
  obtain ⟨Q, hQP, -, h⟩ := B0153.kroneckerAgreeOnTestFamilies ℕ t T
    (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp) (fun _ => Set.univ)
    (fun _ => B0153.univ_infinite_and_lt_of_countable)
  exact ⟨Q, fun i j hij => by rw [hQP i j hij]; simp, h⟩

theorem _root_.B0153.kroneckerAgreeOnFiniteTestsNaturalEntries :
    B0153.KroneckerAgreeOnFiniteTestsNaturalEntries := by
  intro m t T
  obtain ⟨Q, hQP, hQU, h⟩ := B0153.kroneckerAgreeOnTestFamilies (Fin m) t T
    (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp) (fun _ => Set.range (Nat.cast : ℕ → ℂ))
    (fun _ => B0153.infinite_and_lt_of_finite
      (Set.infinite_range_of_injective Nat.cast_injective))
  choose q hq using hQU
  let Qn : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => if i = j then q i else 1
  have hmap : Qn.map (Nat.cast : ℕ → ℂ) = Q := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Qn, hq]
    · simp [Qn, hij, hQP i j hij]
  refine ⟨Qn, fun i j hij => by simp [Qn, hij], ?_⟩
  rw [hmap]
  exact h

end

end B0078
