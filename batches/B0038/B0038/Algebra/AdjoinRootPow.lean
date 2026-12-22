module

public import B0038.Algebra.Resultant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

section Padic

variable {S : Type*} [CommRing S] [Nontrivial S]

theorem exists_padicBasis (P : S[X]) (hP : P.Monic) (d : ℕ) (hd : P.natDegree = d) (hd0 : 0 < d)
    (j : ℕ) :
    ∃ b : Basis (Fin d × Fin j) S (AdjoinRoot (P ^ j)),
      ∀ i, b i = AdjoinRoot.root (P ^ j) ^ (i.1 : ℕ) * AdjoinRoot.mk (P ^ j) P ^ (i.2 : ℕ) := by
  classical
  have hPj : (P ^ j).Monic := hP.pow j
  have hdeg : (P ^ j).natDegree = d * j := by rw [hP.natDegree_pow, hd, mul_comm]
  let v : Fin d × Fin j → AdjoinRoot (P ^ j) := fun i =>
    AdjoinRoot.root (P ^ j) ^ (i.1 : ℕ) * AdjoinRoot.mk (P ^ j) P ^ (i.2 : ℕ)
  have hmk : ∀ q : S[X], AdjoinRoot.mk (P ^ j) q =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • AdjoinRoot.root (P ^ j) ^ i := by
    intro q
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  have key : ∀ e, e < d * j →
      AdjoinRoot.root (P ^ j) ^ e ∈ Submodule.span S (Set.range v) := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
    intro he
    have hb : e % d < d := Nat.mod_lt e hd0
    have hc : e / d < j := (Nat.div_lt_iff_lt_mul hd0).2 (by rw [mul_comm]; exact he)
    have hv : v (⟨e % d, hb⟩, ⟨e / d, hc⟩) ∈ Submodule.span S (Set.range v) :=
      Submodule.subset_span ⟨_, rfl⟩
    have hq : (X ^ (e % d) * P ^ (e / d) : S[X]).Monic := (monic_X_pow _).mul (hP.pow _)
    have hqdeg : (X ^ (e % d) * P ^ (e / d) : S[X]).natDegree = e := by
      rw [(monic_X_pow _).natDegree_mul (hP.pow _), natDegree_X_pow, hP.natDegree_pow, hd,
        mul_comm, Nat.mod_add_div]
    have hvq : v (⟨e % d, hb⟩, ⟨e / d, hc⟩) =
        AdjoinRoot.mk (P ^ j) (X ^ (e % d) * P ^ (e / d)) := by
      show AdjoinRoot.root (P ^ j) ^ (e % d) * AdjoinRoot.mk (P ^ j) P ^ (e / d) = _
      rw [map_mul, map_pow, map_pow, AdjoinRoot.mk_X]
    have hqe : (X ^ (e % d) * P ^ (e / d) : S[X]).coeff e = 1 := by
      have h := hq.coeff_natDegree
      rwa [hqdeg] at h
    have hlow : AdjoinRoot.mk (P ^ j) (X ^ (e % d) * P ^ (e / d) - X ^ e) ∈
        Submodule.span S (Set.range v) := by
      rw [hmk]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hci : (X ^ (e % d) * P ^ (e / d) - X ^ e : S[X]).coeff i = 0
      · rw [hci, zero_smul]
        exact Submodule.zero_mem _
      · have hie : i < e := by
          by_contra hie
          apply hci
          rw [coeff_sub, coeff_X_pow]
          rcases eq_or_lt_of_le (not_lt.1 hie) with h | h
          · rw [← h, hqe]
            simp
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [show i ≠ e by omega]
        exact Submodule.smul_mem _ _ (ih i hie (by omega))
    have e1 : AdjoinRoot.root (P ^ j) ^ e = v (⟨e % d, hb⟩, ⟨e / d, hc⟩) -
        AdjoinRoot.mk (P ^ j) (X ^ (e % d) * P ^ (e / d) - X ^ e) := by
      rw [hvq, map_sub, map_pow, AdjoinRoot.mk_X, sub_sub_cancel]
    rw [e1]
    exact Submodule.sub_mem _ hv hlow
  have hspan : ⊤ ≤ Submodule.span S (Set.range v) := by
    rw [← (AdjoinRoot.powerBasis' hPj).basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    have hdim : (AdjoinRoot.powerBasis' hPj).dim = d * j := by
      rw [AdjoinRoot.powerBasis'_dim, hdeg]
    have hi : (i : ℕ) < d * j := lt_of_lt_of_eq i.2 hdim
    exact key i hi
  have hcard : Fintype.card (Fin d × Fin j) = finrank S (AdjoinRoot (P ^ j)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      (AdjoinRoot.powerBasis' hPj).finrank, AdjoinRoot.powerBasis'_dim, hdeg]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hcard, fun i => by
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

end Padic

section AdjoinRootPow

variable {k : Type u} [Field k]

abbrev AdjoinRootPow (G : k[X]) (P : k[X][X]) (j : ℕ) : Type u :=
  AdjoinRoot ((P.map (AdjoinRoot.mk G)) ^ j)

theorem nontrivial_adjoinRoot (G : k[X]) (hG : G.Monic) (hG0 : 0 < G.natDegree) :
    Nontrivial (AdjoinRoot G) :=
  AdjoinRoot.nontrivial G (by rw [degree_eq_natDegree hG.ne_zero]; exact_mod_cast hG0.ne')

theorem exists_adjoinRootPow_basis (G : k[X]) (hG : G.Monic) (hG0 : 0 < G.natDegree) (P : k[X][X])
    (hP : P.Monic) (hd : 0 < P.natDegree) (j : ℕ) :
    ∃ b : Basis (Fin G.natDegree × (Fin P.natDegree × Fin j)) k (AdjoinRootPow G P j),
      ∀ i, b i = algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G ^ (i.1 : ℕ)) *
        AdjoinRoot.root _ ^ (i.2.1 : ℕ) *
        AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ (i.2.2 : ℕ) := by
  have := nontrivial_adjoinRoot G hG hG0
  have hPm : (P.map (AdjoinRoot.mk G)).Monic := hP.map _
  have hdm : (P.map (AdjoinRoot.mk G)).natDegree = P.natDegree := hP.natDegree_map _
  obtain ⟨b₂, hb₂⟩ := exists_padicBasis (P.map (AdjoinRoot.mk G)) hPm P.natDegree hdm hd j
  let bG : Basis (Fin G.natDegree) k (AdjoinRoot G) :=
    (AdjoinRoot.powerBasis' hG).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hG))
  have hbG : ∀ a : Fin G.natDegree, bG a = AdjoinRoot.root G ^ (a : ℕ) := by
    intro a
    simp [bG, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  refine ⟨bG.smulTower b₂, fun i => ?_⟩
  rw [Basis.smulTower_apply, hb₂, hbG, Algebra.smul_def, mul_assoc]

theorem root_mul_root_pow_natDegree_sub_one (G : k[X]) (hG : G.Monic) (hG0 : 0 < G.natDegree)
    (P : k[X][X]) (hP : P.Monic) (hd : 0 < P.natDegree) (H : ℕ)
    (hH : ∀ b, (P.coeff b).natDegree ≤ H) (j a c : ℕ) :
    AdjoinRoot.root ((P.map (AdjoinRoot.mk G)) ^ j) *
        (algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G) ^ a *
          AdjoinRoot.root ((P.map (AdjoinRoot.mk G)) ^ j) ^ (P.natDegree - 1) *
          AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ c) =
      algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G) ^ a *
          AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ (c + 1) -
        ∑ b ∈ Finset.range P.natDegree, ∑ e ∈ Finset.range (H + 1),
          (P.coeff b).coeff e •
            (algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G) ^ (a + e) *
              AdjoinRoot.root ((P.map (AdjoinRoot.mk G)) ^ j) ^ b *
              AdjoinRoot.mk _ (P.map (AdjoinRoot.mk G)) ^ c) := by
  have := nontrivial_adjoinRoot G hG hG0
  set M := AdjoinRootPow G P j
  set Pm := P.map (AdjoinRoot.mk G) with hPm
  set τ : M := algebraMap (AdjoinRoot G) M (AdjoinRoot.root G) with hτ
  set ρ : M := AdjoinRoot.root (Pm ^ j) with hρ
  set π : M := AdjoinRoot.mk (Pm ^ j) Pm with hπ
  have hPmon : Pm.Monic := hP.map _
  have hdm : Pm.natDegree = P.natDegree := hP.natDegree_map _
  have hsm : ∀ (c : k) (x : AdjoinRoot G),
      algebraMap (AdjoinRoot G) M (c • x) = c • algebraMap (AdjoinRoot G) M x := by
    intro c x
    exact map_smul (IsScalarTower.toAlgHom k (AdjoinRoot G) M) c x
  have hcoef : ∀ b, algebraMap (AdjoinRoot G) M (Pm.coeff b) =
      ∑ e ∈ Finset.range (H + 1), (P.coeff b).coeff e • τ ^ e := by
    intro b
    rw [hPm, coeff_map, ← AdjoinRoot.aeval_eq,
      aeval_eq_sum_range' (Nat.lt_succ_of_le (hH b)), map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsm, map_pow]
  have hπeq : π = ρ ^ P.natDegree +
      ∑ b ∈ Finset.range P.natDegree, algebraMap (AdjoinRoot G) M (Pm.coeff b) * ρ ^ b := by
    have h1 : π = aeval ρ Pm := (AdjoinRoot.aeval_eq Pm).symm
    rw [h1, aeval_eq_sum_range, hdm, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [← hdm, hPmon.coeff_natDegree, one_smul]
    · exact Finset.sum_congr rfl fun b _ => Algebra.smul_def _ _
  have hρd : ρ ^ P.natDegree =
      π - ∑ b ∈ Finset.range P.natDegree, algebraMap (AdjoinRoot G) M (Pm.coeff b) * ρ ^ b := by
    rw [hπeq, add_sub_cancel_right]
  have e0 : ρ * ρ ^ (P.natDegree - 1) = ρ ^ P.natDegree := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  calc ρ * (τ ^ a * ρ ^ (P.natDegree - 1) * π ^ c)
      = τ ^ a * (ρ * ρ ^ (P.natDegree - 1)) * π ^ c := by ring
    _ = τ ^ a * (π - ∑ b ∈ Finset.range P.natDegree,
          algebraMap (AdjoinRoot G) M (Pm.coeff b) * ρ ^ b) * π ^ c := by rw [e0, hρd]
    _ = τ ^ a * π ^ (c + 1) - ∑ b ∈ Finset.range P.natDegree,
          τ ^ a * (algebraMap (AdjoinRoot G) M (Pm.coeff b) * ρ ^ b) * π ^ c := by
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, pow_succ', mul_assoc]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hcoef b, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, pow_add, mul_assoc]

def padMonic (h : k[X]) (L : ℕ) : k[X] :=
  1 + X ^ (L - h.natDegree) * (h * C h.leadingCoeff⁻¹)

theorem padMonic_monic_natDegree (h : k[X]) (hh : h ≠ 0) (L : ℕ) (hL : h.natDegree < L) :
    (padMonic h L).Monic ∧ (padMonic h L).natDegree = L := by
  have hm : (X ^ (L - h.natDegree) * (h * C h.leadingCoeff⁻¹) : k[X]).Monic :=
    (monic_X_pow _).mul (monic_mul_leadingCoeff_inv hh)
  have hdeg : (X ^ (L - h.natDegree) * (h * C h.leadingCoeff⁻¹) : k[X]).natDegree = L := by
    rw [(monic_X_pow _).natDegree_mul (monic_mul_leadingCoeff_inv hh), natDegree_X_pow,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hh))]
    omega
  have hlt : (1 : k[X]).natDegree < (X ^ (L - h.natDegree) *
  (h * C h.leadingCoeff⁻¹)).natDegree := by
    rw [hdeg, natDegree_one]
    omega
  refine ⟨hm.add_of_right (degree_lt_degree hlt), ?_⟩
  rw [padMonic, natDegree_add_eq_right_of_natDegree_lt hlt, hdeg]

theorem isUnit_mk_padMonic (h : k[X]) (L : ℕ) : IsUnit (AdjoinRoot.mk (padMonic h L) h) := by
  set Q : k[X] := X ^ (L - h.natDegree) * C h.leadingCoeff⁻¹ with hQ
  have e : padMonic h L = 1 + h * Q := by
    simp only [padMonic, hQ]
    ring
  have h1 : AdjoinRoot.mk (padMonic h L) (1 + h * Q) = 0 := by
    rw [← e]
    exact AdjoinRoot.mk_self
  rw [map_add, map_one, map_mul] at h1
  refine IsUnit.of_mul_eq_one (-(AdjoinRoot.mk (padMonic h L) Q)) ?_
  linear_combination -h1

theorem isUnit_adjoinRootPow (h : k[X]) (L : ℕ) (P r : k[X][X]) (hd : 0 < P.natDegree)
    (hres : P.resultant r ∣ h) (j : ℕ) :
    IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk (padMonic h L))) ^ j)
      (r.map (AdjoinRoot.mk (padMonic h L)))) := by
  set G := padMonic h L
  set φ := AdjoinRoot.mk G
  set ψ := AdjoinRoot.mk ((P.map φ) ^ j)
  obtain ⟨p', q', -, -, e⟩ :=
    exists_mul_add_mul_eq_C_resultant P r le_rfl le_rfl (Or.inl hd.ne')
  have e2 : ψ (P.map φ) * ψ (p'.map φ) + ψ (r.map φ) * ψ (q'.map φ) =
      ψ (C (φ (P.resultant r))) := by
    have h := congrArg (fun F => ψ (F.map φ)) e
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add,
      map_mul] using h
  have hu : IsUnit (ψ (C (φ (P.resultant r)))) := by
    have h1 : IsUnit (φ (P.resultant r)) :=
      isUnit_of_dvd_unit (map_dvd φ hres) (isUnit_mk_padMonic h L)
    rw [AdjoinRoot.mk_C]
    exact h1.map (AdjoinRoot.of _)
  have hnil : IsNilpotent (ψ (P.map φ)) := ⟨j, by rw [← map_pow]; exact AdjoinRoot.mk_self⟩
  have h3 : ψ (r.map φ) * ψ (q'.map φ) =
      ψ (C (φ (P.resultant r))) + -(ψ (P.map φ) * ψ (p'.map φ)) := by
    rw [← e2]
    ring
  have h4 : IsUnit (ψ (r.map φ) * ψ (q'.map φ)) := by
    rw [h3]
    exact ((Commute.all (ψ (P.map φ)) (ψ (p'.map φ))).isNilpotent_mul_right
      hnil).neg.isUnit_add_left_of_commute hu (Commute.all _ _)
  exact isUnit_of_mul_isUnit_left h4

end AdjoinRootPow

end

end B0038
