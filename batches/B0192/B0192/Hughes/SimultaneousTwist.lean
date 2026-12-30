module

public import B0192.Hughes.EdgeMatrix

public section

namespace B0192

open SkewLaurentSeries MulAction Matrix
open LinearMap (range)

variable {G : Type*} [Group G] {H : Subgroup G}

theorem exists_character_of_finite_family (hi : IsLocallyIndicable G)
    (hn : H ≠ ⊥) (hf : H.FG) {I : Type*} [Finite I]
    {L : I → Subgroup G} (hl : ∀ i, (L i).FG) :
    ∃ (J : Subgroup G) (ψ : J →* Multiplicative ℤ), J.FG ∧ H ≤ J ∧
      (∀ i, L i ≤ J) ∧ Function.Surjective ψ ∧
      ((∀ i, L i ≤ kernelSubgroup ψ) → ∃ x ∈ H, characterExponent ψ x ≠ 0) := by
  let J := H ⊔ ⨆ i, L i
  have hj : H ≤ J := le_sup_left
  have hj' : J ≠ ⊥ := fun h => hn (bot_unique (h ▸ hj))
  have hfg : J.FG := hf.sup (fg_iSup_of_finite hl)
  obtain ⟨ψ, hs⟩ := hi J hj' hfg
  refine ⟨J, ψ, hfg, hj, fun i => (le_iSup L i).trans le_sup_right, hs, fun h => ?_⟩
  by_contra! h'
  apply not_le_kernelSubgroup hs
  refine sup_le ?_ (iSup_le h)
  intro x hx
  have he := h' x hx
  rw [characterExponent_eq _ (hj hx)] at he
  exact mem_kernelSubgroup.mpr ⟨hj hx, Multiplicative.toAdd.injective he⟩

variable {U D V : Type*} [Group U] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {ε : U}
  {I : Type*} [Finite I] {ι : I → Type*} [∀ i, Fintype (ι i)]
  {μ : Type*} [Fintype μ]

theorem exists_simultaneous_twist (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg) (hi : IsLocallyIndicable G) (hn : H ≠ ⊥) (hf : H.FG)
    (hv : ∀ (v : V) (P : Subgroup G), P ≤ stabilizer G v →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (E : I → Subgroup G) (he : ∀ i, ∃ v : V, E i ≤ stabilizer G v)
    (s : ∀ i, ι i → U) (X : ∀ i, Matrix (ι i) μ D) :
    ∃ (n : I → ℕ) (W : ∀ i, Matrix (ι i) (Fin (n i)) (unitClosure deg φ (E i)))
      (Z : ∀ i, Matrix (Fin (n i)) μ D) (r : ∀ i, Fin (n i) → ι i)
      (J : Subgroup G) (ψ : J →* Multiplicative ℤ)
      (B : ∀ i, Matrix (ι i) (Fin (n i)) (CentralLaurentSeries D)),
      J.FG ∧ H ≤ J ∧ Function.Surjective ψ ∧
      (∀ i, X i = (W i).map (unitClosure deg φ (E i)).subtype * Z i) ∧
      (∀ i, IndependentRowsOver (unitClosure deg φ (E i)).subtype (Z i)) ∧
      (∀ i, (W i).submatrix (r i) id = 1) ∧ (∀ i, (B i).submatrix (r i) id = 1) ∧
      (∀ i a b, IsEdgeTwist V deg φ (E i) ψ (s i a) (s i (r i b)) (W i a b) (B i a b)) ∧
      ((∀ i, range (mulVecRight ((X i).map (C 1))) ≤ range (mulVecRight (B i))) →
        ∃ x ∈ H, characterExponent ψ x ≠ 0) := by
  classical
  choose n W Z r hx hw hz using fun i =>
    exists_normalized_factorization (unitClosure deg φ (E i)).subtype (X i)
  have hc (i : I) (a : ι i) (P : Subgroup G)
      (hp : ∀ p ∈ P, (deg (s i a))⁻¹ * p * deg (s i a) ∈ E i) :
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β := by
    obtain ⟨v, h⟩ := he i
    apply hv (deg (s i a) • v)
    intro p h'
    have hm := mem_stabilizer_iff.mp (h (hp p h'))
    rw [mem_stabilizer_iff]
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hm
  choose L hL hL' using fun i => exists_edgeMatrix_twist V hε hφε hd (s i) (hc i)
    (W i) (Z i) (r i) (hw i) (hz i)
  obtain ⟨J, ψ, hJ, hj, hl, hs, hψ⟩ := exists_character_of_finite_family hi hn hf hL
  choose B hb hb' hkill using fun i => hL' i J (hl i) ψ
  refine ⟨n, W, Z, r, J, ψ, B, hJ, hj, hs, hx, hz, hw, hb, hb', fun h => hψ fun i => ?_⟩
  apply hkill i
  rw [← hx i]
  exact h i

end B0192
