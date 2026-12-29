module

public import B0189.Haemers.Ordinary
public import B0189.Haemers.TensorCode
public import B0189.Spectrum.RelativeCapacity

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G : Graph} {d s : ℕ}

theorem order_strongPower (G : Graph) (n : ℕ) : (strongPower G n).n = G.n ^ n := by
  induction n with
  | zero => simp [strongPower, edgeless]
  | succ n ih =>
    simp only [strongPower, strongProduct, ofRelation, Fintype.card_prod, Fintype.card_fin,
      ih, pow_succ]

theorem classicalCohomomorphism_power_one (G : Graph) :
    ClassicalCohomomorphism G (strongPower G 1) := by
  rw [strongPower, strongPower]
  let e : Fin 1 × Fin G.n ≃ Fin (strongProduct (edgeless 1) G).n := Fintype.equivFin _
  refine ⟨fun i => e (0, i), fun i j hij hr => hij ?_⟩
  have he : G.rel (e.symm (e (0, i))).2 (e.symm (e (0, j))).2 := hr.2
  simpa using he

theorem entanglementAssisted_classical_spectrum :
    complementProjectiveRank ∈ asymptoticSpectrum ClassicalCohomomorphism :=
  quantumSpectrum_subset_classicalSpectrum
    (entanglementAssistedSpectrum_subset_quantumSpectrum complementProjectiveRankSpectrum.1)

theorem bddAbove_entanglementAssisted (G : Graph) :
    BddAbove {m | EntanglementAssisted (edgeless m) G} := by
  refine ⟨G.n, fun m hm => ?_⟩
  have h := entanglementAssisted_classical_spectrum
  have hle := (complementProjectiveRankSpectrum.1.2.2.2 _ _ hm).trans (spectralPoint_le_order h G)
  rw [spectralPoint_edgeless h] at hle
  exact_mod_cast hle

theorem maximallyEntangledIndependenceNumber_le (G : Graph) :
    independenceNumber MaximallyEntangled G ≤ independenceNumber EntanglementAssisted G := by
  have hz : ClassicalCohomomorphism (edgeless 0) G :=
    ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  exact csSup_le_csSup (bddAbove_entanglementAssisted G)
    ⟨0, 1, maximallyEntangledInDimension_of_classical one_pos hz⟩
    (fun _ hm => entanglementAssisted_of_maximallyEntangled hm)

theorem le_maximallyEntangledIndependenceNumber
    (h : MaximallyEntangledInDimension d (edgeless s) G) :
    s ≤ independenceNumber MaximallyEntangled G := by
  have hb : BddAbove {m | MaximallyEntangled (edgeless m) G} :=
    (bddAbove_entanglementAssisted G).mono fun _ hm => entanglementAssisted_of_maximallyEntangled hm
  exact le_csSup hb ⟨d, h⟩

theorem entanglementAssistedIndependenceNumber_le_capacity (G : Graph) :
    (independenceNumber EntanglementAssisted G : ℝ) ≤ shannonCapacity EntanglementAssisted G := by
  have hs := complementProjectiveRankSpectrum.1
  have hc := entanglementAssisted_classical_spectrum
  have hb : BddAbove (capacityValues EntanglementAssisted G) := by
    refine ⟨complementProjectiveRank G, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hle := independenceNumber_le_spectralPoint hs hc (strongPower G n)
    rw [spectralPoint_strongPower hs] at hle
    exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast (spectralPoint_nonneg hc G) hn.ne')
  have hm : independenceNumber EntanglementAssisted G ≤
      independenceNumber EntanglementAssisted (strongPower G 1) := by
    have hz : ClassicalCohomomorphism (edgeless 0) G :=
      ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
    have hz' := entanglementAssisted_of_quantum (quantumCohomomorphism_of_classical hz)
    refine csSup_le_csSup (bddAbove_entanglementAssisted _) ⟨0, hz'⟩ ?_
    rintro m ⟨d, hd, W, hw, E, hp, he, ho⟩
    change EntanglementAssisted (edgeless m) (strongPower G 1)
    rw [strongPower, strongPower]
    let e : Fin (strongProduct (edgeless 1) G).n ≃ Fin 1 × Fin G.n :=
      (Fintype.equivFin (Fin 1 × Fin G.n)).symm
    refine ⟨d, hd, W, hw, fun i y => E i (e y).2, fun _ _ => hp _ _,
      fun i => ?_, fun i j y z hij hyz => ho i j _ _ hij hyz.2⟩
    rw [e.sum_comp (fun y => E i y.2), Fintype.sum_prod_type]
    simp [he]
  have h := le_csSup hb (show _ ∈ capacityValues EntanglementAssisted G from ⟨1, one_pos, rfl⟩)
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  exact le_trans (by exact_mod_cast hm) h

theorem one_le_commutingQuantumCapacity (hG : 0 < G.n) :
    1 ≤ shannonCapacity CommutingQuantumCohomomorphism G := by
  have hf : ClassicalCohomomorphism (edgeless 1) (strongPower G 1) :=
    ⟨fun _ => ⟨0, by simpa [order_strongPower] using hG⟩,
      fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩
  have hm := commutingQuantumCohomomorphism_of_quantum (quantumCohomomorphism_of_classical hf)
  have he : BddAbove {m | CommutingQuantumCohomomorphism (edgeless m) (strongPower G 1)} := by
    refine ⟨⌈fractionalHaemersBound ℂ (strongPower G 1)⌉₊, ?_⟩
    rintro m ⟨A, _, τ, P, hP, _⟩
    exact_mod_cast (le_fractionalHaemersBound_of_resolution τ hP).trans (Nat.le_ceil _)
  have hb : BddAbove (capacityValues CommutingQuantumCohomomorphism G) :=
    ⟨_, fun _ hx => le_fractionalHaemersBound_of_capacityValues hx⟩
  have h := le_csSup hb (show _ ∈ capacityValues CommutingQuantumCohomomorphism G from
    ⟨1, one_pos, rfl⟩)
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  exact le_trans (by exact_mod_cast le_csSup he hm) h

end B0189

end
