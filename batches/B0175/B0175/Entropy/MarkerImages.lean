module

public import B0175.Entropy.MarkerRandom

@[expose] public section

namespace B0175

section Images

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (N : Subgroup Γ) (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {C Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (J : ℕ)

variable (M) in
open Classical in
noncomputable def patternImage (L : Λ → MarkerClass p → Subgroup Γ)
    (Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)) (W : Finset Γ) :
    Finset (PatternData p M j Λ d J W) :=
  letI : Fintype (PatternData p M j Λ d J W) :=
    haveI : Finite (Λ → classesBelow (p := p) J → Fin d → ZMod p) := inferInstance
    haveI : Finite (W → Λ → classesBelow (p := p) J → Fin d → ZMod p) := inferInstance
    Fintype.ofFinite _
  Finset.univ.filter fun x => ∀ i (κ : classesBelow (p := p) J),
    (fun w : W => x.2 w i κ) ∈ cosetPatterns (L i κ) W (Y i κ : Set (L i κ → Fin d → ZMod p))

theorem mem_patternImage_iff {W : Finset Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
    {x : PatternData p M j Λ d J W} :
    x ∈ patternImage M j J L Y W ↔ ∀ i (κ : classesBelow (p := p) J),
      (fun w : W => x.2 w i κ) ∈
        cosetPatterns (L i κ) W (Y i κ : Set (L i κ → Fin d → ZMod p)) := by
  unfold patternImage
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fact p.Prime] in
theorem inv_smul_eq_orbitName {Lk : Subgroup Γ} (φ : Γ ⧸ N → Fin d → ZMod p) (w : Γ)
    (u : Γ ⧸ N) :
    φ (w⁻¹ • u) = orbitName Lk φ (((w : Γ ⧸ Lk).out)⁻¹ • u) (cosetOffset Lk w) := by
  conv_lhs => rw [← out_mul_cosetOffset Lk w]
  simp only [orbitName, mul_inv_rev, mul_smul]

theorem mem_patternImage_of_microData [N.Normal]
    {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
          (C i κ : Set _) =
        (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
          (Y i κ : Set _))
    (v : Γ ⧸ N) (e : MarkerRandomness M N j L C J) :
    microData M N j L C J (W := W) v e ∈ patternImage M j J L Y W := by
  classical
  refine (mem_patternImage_iff j J).mpr fun i κ => ?_
  rw [← cosetPatterns_eq W (offsetSet (L i κ) W) (cosetOffset_mem_offsetSet (L i κ) W)
    (hpat i κ)]
  have hφ := (e.2 i κ).2
  exact ⟨fun c => orbitName (L i κ) ((e.2 i κ : exactSubgroup N (L i κ) (C i κ)) :
      Γ ⧸ N → Fin d → ZMod p) (c.out⁻¹ • v), fun c => orbitName_mem _ hφ _,
    fun w => inv_smul_eq_orbitName N _ (w : Γ) v⟩

theorem block_mem_of_microData {W : Finset Γ} (c : windowBlocks M W) : ∃ w : W,
    ((w : Γ) : Γ ⧸ M) = c := by
  classical
  obtain ⟨w, hw, h⟩ := Finset.mem_image.mp (show (c : Γ ⧸ M) ∈ W.image fun w : Γ => (w : Γ ⧸ M)
    from c.2)
  exact ⟨⟨w, hw⟩, h⟩

end Images

end B0175
