module

public import B0197.Heis.Lattice
public import B0197.Heis.Inclusion

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

def inclusionHom (m : ℕ) : Heis k →* Heis (k + m) where
  toFun := inclusion m
  map_one' := inclusion_one m
  map_mul' := inclusion_mul m

theorem pad_single (m : ℕ) (i : Fin k) :
    pad m (Pi.single i (1 : ℝ)) = Pi.single (Fin.castAdd m i) 1 := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [pad, Pi.single_apply]
  · simp only [pad, Fin.append_right, Pi.zero_apply, Pi.single_apply]
    split_ifs with h
    · exfalso
      have h1 := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      have := i.isLt
      omega
    · rfl

theorem inclusion_mem_latticeGens (m : ℕ) {g : Heis k} (hg : g ∈ latticeGens k) :
    inclusion m g ∈ latticeGens (k + m) := by
  obtain ⟨i, rfl | rfl⟩ := hg
  · refine ⟨Fin.castAdd m i, Or.inl ?_⟩
    ext j
    · exact congrFun (pad_single m i) j
    · exact congrFun (pad_zero m) j
    · rfl
  · refine ⟨Fin.castAdd m i, Or.inr ?_⟩
    ext j
    · exact congrFun (pad_zero m) j
    · exact congrFun (pad_single m i) j
    · rfl

theorem IsWord.map_inclusion (m : ℕ) {n : ℕ} {g : Heis k} (hg : IsWord n g) :
    IsWord n (inclusion m g) := by
  obtain ⟨l, hl, hs, rfl⟩ := hg
  refine ⟨l.map (inclusion m), by simp [hl], fun s hs' => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    rcases hs u hu with h | h
    · exact Or.inl (inclusion_mem_latticeGens m h)
    · refine Or.inr ?_
      rw [← inclusion_inv]
      exact inclusion_mem_latticeGens m h
  · exact (map_list_prod (inclusionHom (k := k) m) l).symm

theorem inclusion_mem_lattice (m : ℕ) {g : Heis k} (hg : g ∈ lattice k) :
    inclusion m g ∈ lattice (k + m) := by
  obtain ⟨n, hn⟩ := exists_isWord hg
  exact (hn.map_inclusion m).mem_lattice

def latticeInclusion (m : ℕ) (g : lattice k) : lattice (k + m) :=
  ⟨inclusion m g, inclusion_mem_lattice m g.2⟩

theorem latticeInclusion_one (m : ℕ) : latticeInclusion m (1 : lattice k) = 1 :=
  Subtype.ext (inclusion_one m)

theorem wordDist_latticeInclusion_le (m : ℕ) (g h : lattice k) :
    wordDist (latticeInclusion m g) (latticeInclusion m h) ≤ wordDist g h := by
  apply wordDist_le
  have := (isWord_wordDist g h).map_inclusion m
  rwa [inclusion_mul, inclusion_inv] at this

theorem wordDist_le_latticeInclusion (hk : 0 < k) (m : ℕ) (g h : lattice k) :
    (wordDist g h : ℝ) ≤
      3 * (2 * k + 10) * wordDist (latticeInclusion m g) (latticeInclusion m h) := by
  have h1 := wordDist_le_heisDist hk g h
  have h2 := heisDist_le_three_inclusion hk m (g : Heis k) h
  have h3 := heisDist_le_wordDist (latticeInclusion m g) (latticeInclusion m h)
  have h4 : (0 : ℝ) ≤ 2 * k + 10 := by positivity
  have h5 : heisDist (inclusion m (g : Heis k)) (inclusion m (h : Heis k)) ≤
      wordDist (latticeInclusion m g) (latticeInclusion m h) := h3
  have h6 := mul_le_mul_of_nonneg_left h2 h4
  have h7 := mul_le_mul_of_nonneg_left h5 h4
  linarith

end

end B0197
