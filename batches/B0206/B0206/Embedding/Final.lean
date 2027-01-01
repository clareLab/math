module

public import B0206.Embedding.Spans
public import B0206.Embedding.Lattices

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base B0206.Statements

theorem carnotEmbeddingTheorems : Auxiliary.EmbeddingFinal := by
  intro hWN hFC hNC hG hUlt hPerm hType hEuclid hL2 hAbel hEucl hLat hD3 hFSF
  obtain ⟨X, _, _, _, Φ, hΦ, hloc, htc⟩ :=
    logTarget hWN hFC hNC hG hUlt hPerm hType hEuclid hL2 hAbel hEucl hFSF
  have hall : ContainsAllCarnotGroups X := fun 𝔤 _ _ _ σ => ⟨Φ 𝔤 σ, hΦ 𝔤 σ⟩
  refine ⟨⟨X, inferInstance, inferInstance, inferInstance, hall, hloc, htc⟩, fun ε hε => ?_,
    fun ε hε hε1 => ?_, ⟨⟨X, inferInstance, inferInstance, inferInstance, Φ, hΦ, hloc, htc,
      spanInherits hAbel Φ hΦ⟩, fun ε hε => ?_, fun ε hε hε1 => ?_⟩, fun hIn => ?_,
    fun hFD K _ A δ hmet hlf hemb => reflexiveTargetsFor hWN hFC hNC hG hPerm hType hEuclid hL2
      hAbel hEucl hFSF hFD.finiteDetermination A δ hmet hlf hemb,
    fun hFD => reflexiveTargetsFor hWN hFC hNC hG hPerm hType hEuclid hL2 hAbel hEucl hFSF
      hFD.finiteDetermination (fun k : ℕ => B0197.Statements.lattice (k + 1))
      (fun k g h => (B0197.Statements.wordDist g h : ℝ)) (fun k => (hLat (k + 1) (by omega)).1)
      (fun k => (hLat (k + 1) (by omega)).2.1) (fun k => (hLat (k + 1) (by omega)).2.2),
    carnotLatticeReflexiveTargets hWN hFC hNC hG hPerm hType hEuclid hL2 hAbel hEucl hFSF⟩
  · obtain ⟨Y, _, _, _, Ψ, hΨ, ht, hct⟩ :=
      typeTwoTarget hWN hFC hNC hG hUlt hPerm hType hL2 hAbel hEucl hFSF ε hε
    exact ⟨Y, inferInstance, inferInstance, inferInstance, fun 𝔤 _ _ _ σ => ⟨Ψ 𝔤 σ, hΨ 𝔤 σ⟩,
      ht, hct⟩
  · obtain ⟨Y, _, _, _, Ψ, hΨ, ht, hct⟩ :=
      cotypeTwoTarget hWN hFC hNC hG hUlt hPerm hType hL2 hAbel hEucl hFSF ε hε hε1
    exact ⟨Y, inferInstance, inferInstance, inferInstance, fun 𝔤 _ _ _ σ => ⟨Ψ 𝔤 σ, hΨ 𝔤 σ⟩,
      ht, hct⟩
  · obtain ⟨Y, _, _, _, Ψ, hΨ, ht, hct⟩ :=
      typeTwoTarget hWN hFC hNC hG hUlt hPerm hType hL2 hAbel hEucl hFSF ε hε
    exact ⟨Y, inferInstance, inferInstance, inferInstance, Ψ, hΨ, ht, hct,
      spanInherits hAbel Ψ hΨ⟩
  · obtain ⟨Y, _, _, _, Ψ, hΨ, ht, hct⟩ :=
      cotypeTwoTarget hWN hFC hNC hG hUlt hPerm hType hL2 hAbel hEucl hFSF ε hε hε1
    exact ⟨Y, inferInstance, inferInstance, inferInstance, Ψ, hΨ, ht, hct,
      spanInherits hAbel Ψ hΨ⟩
  · have hH : ContainsHeisenberg X := by
      obtain ⟨c, hc, hb⟩ := hΦ HeisenbergAlgebra HeisenbergAlgebra.stratification
      exact ⟨Φ HeisenbergAlgebra HeisenbergAlgebra.stratification, c, 4, hc, hb⟩
    exact ⟨X, inferInstance, inferInstance, inferInstance, hall,
      fun n hn => ⟨hloc n hn, fun D hD => hD3 hIn X (Or.inr hH) n hn D hD⟩, htc⟩

end

end B0206.Embedding
