module

public import B0198.Moment.Means.Residues
public import B0198.RamifiedCharacters.Algebra.OpenLattice

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

def latticeSubgroup (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n) : AddSubgroup (Space D.n) where
  carrier := M '' integralPoints D.n
  zero_mem' := ⟨0, fun i => by simp, map_zero M⟩
  add_mem' hx hy := B0198.RamifiedCharacters.lattice_add_mem M hx hy
  neg_mem' {x} hx := by
    obtain ⟨s, hs, hsx⟩ := hx
    exact ⟨-s, fun i => by simpa using hs i, by rw [map_neg, hsx]⟩

theorem lat_eq_of_stable (hT : IsStableLattice D.ρ T) : ∀ y ∈ Lat D T, y ∈ T := by
  obtain ⟨⟨M, hM⟩, -⟩ := hT
  intro y hy
  have hle : Lat D T ≤ latticeSubgroup M :=
    (AddSubgroup.closure_le _).mpr fun x hx => by
      rw [hM] at hx
      exact hx
  have := hle hy
  rw [hM]
  exact this

theorem padic_digit (z : ℚ_[2]) (hz : ‖z‖ ≤ 1) :
    ∃ n : ℕ, n < 2 ∧ ∃ w : ℚ_[2], ‖w‖ ≤ 1 ∧ z - n = 2 * w := by
  obtain ⟨n, hn, h⟩ := PadicInt.exists_mem_range (p := 2) (x := ⟨z, hz⟩)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨n, hn, a, a.2, ?_⟩
  have h2 : (a : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) = z - (n : ℚ_[2]) :=
    congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) ha
  linear_combination -h2

theorem residue_finite (hT : IsStableLattice D.ρ T) : Finite (Residue D T 1) := by
  obtain ⟨M, hM⟩ := hT.1
  have hmem : ∀ x ∈ integralPoints D.n, M x ∈ Lat D T := fun x hx =>
    AddSubgroup.subset_closure (by rw [hM]; exact ⟨x, hx, rfl⟩)
  have hε : ∀ ε : Fin D.n → Fin 2,
      (fun i => (((ε i : ℕ)) : ℚ_[2])) ∈ integralPoints D.n := fun ε i => by
    simpa using Padic.norm_int_le_one (p := 2) ((ε i : ℕ) : ℤ)
  let f : (Fin D.n → Fin 2) → Residue D T 1 := fun ε =>
    toResidue D T 1 ⟨M fun i => (((ε i : ℕ)) : ℚ_[2]), hmem _ (hε ε)⟩
  refine Finite.of_surjective f fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hyT := lat_eq_of_stable hT y y.2
  have hyM : (y : Space D.n) ∈ M '' integralPoints D.n := by
    rw [← hM]
    exact hyT
  obtain ⟨z, hz, hzy⟩ := hyM
  choose n hn w hw hzw using fun i => padic_digit (z i) (hz i)
  refine ⟨fun i => ⟨n i, hn i⟩, ?_⟩
  change toResidue D T 1 _ = toResidue D T 1 y
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine AddSubgroup.mem_map.mpr ⟨M w, hmem w hw, ?_⟩
  change 2 ^ 1 • M w = -(M fun i => ((n i : ℕ) : ℚ_[2])) + (y : Space D.n)
  rw [← hzy, ← map_nsmul, ← map_neg, ← map_add]
  congr 1
  funext i
  simp only [pow_one, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul]
  linear_combination -(hzw i)

end B0198.Moment.Means
