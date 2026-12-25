module

public import SelbergOrthogonality.FixedPoint.TwFixed
public import SelbergOrthogonality.Interpolation.ManyErrorMain

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem X_eq {D : Data} {L : ℕ} (hDL : D.L = L) (I : Idx) : D.X I = Xof L I := by
  subst hDL
  rfl

theorem H_eq {D : Data} {L : ℕ} (hDL : D.L = L) (I : Idx) : D.H I = Hof L I := by
  subst hDL
  rfl

theorem retained_of_retI {D : Data} {L : ℕ} (hDL : D.L = L) {I : Idx} (h : RetI L I) :
    D.Retained I := by
  subst hDL
  exact retFin_retained h

theorem retI_of_retained {D : Data} {L : ℕ} (hDL : D.L = L) (hL : 1 ≤ L) {I : Idx}
    (h : D.Retained I) : RetI L I := by
  subst hDL
  exact mem_retFin hL h

theorem inPiece_iff {D : Data} {L : ℕ} (hDL : D.L = L) {I : Idx} {x : ℝ} :
    InPiece L I x ↔ RetI L I ∧ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 := by
  subst hDL
  rfl

theorem mem_primes_iff {L : ℕ} (hL : 1 ≤ L) {I : Idx} (hI : RetI L I) (p : ℕ) :
    (p.Prime ∧ L ≤ p ∧ pieceOf L p = I) ↔ p ∈ primesIn (Xof L I) (Hof L I) := by
  have hX : 0 ≤ Xof L I := le_trans (Nat.cast_nonneg L) (xof_ge hL hI)
  rw [mem_primesIn hX]
  constructor
  · rintro ⟨hp, hpL, rfl⟩
    have h := pieceOf_spec hL hpL
    exact ⟨hp, h.2.1, h.2.2⟩
  · rintro ⟨hp, h1, h2⟩
    have hin : InPiece L I p := ⟨hI, h1, h2⟩
    have hpL : L ≤ p := by
      obtain ⟨b1, b2, -⟩ := piece_bounds hL hin
      have := (lvP_ge (L := L) I.1).trans (b1.trans b2)
      exact_mod_cast this
    exact ⟨hp, hpL, pieceOf_eq hL hin⟩

theorem momA_eq {L : ℕ} (hL : 1 ≤ L) {I : Idx} (hI : RetI L I) (G : ℕ → ℂ) :
    momA (pieceOf L) (vOf L) L G I = moment 2 (Xof L I) (Hof L I) G := by
  funext r
  unfold momA moment
  rw [tsum_eq_sum (s := primesIn (Xof L I) (Hof L I))]
  swap
  · intro p hp
    exact ite_eq_right (fun h => hp ((mem_primes_iff hL hI p).mp h))
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_primes_iff hL hI p).mpr hp
  rw [ite_eq_left h]
  unfold vOf coord
  rw [h.2.2]

theorem momA_eq_mom {D : Data} {L : ℕ} (hDL : D.L = L) (hL : 1 ≤ L) {I : Idx} (hI : RetI L I)
    (G : ℕ → ℂ) : momA (pieceOf L) (vOf L) L G I = D.mom G I := by
  rw [momA_eq hL hI, Data.mom, X_eq hDL, H_eq hDL]

def recoverLin (X H x : ℝ) : (Fin 2 → ℂ) →ₗ[ℝ] ℂ where
  toFun z := recover 2 X H z x
  map_add' z z' := by
    simp only [recover, Matrix.mulVec_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c z := by
    have h : c • z = (c : ℂ) • z := by
      funext r
      simp [Complex.real_smul]
    simp only [recover, RingHom.id_apply]
    rw [h, Matrix.mulVec_smul, Complex.real_smul, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring

theorem recoverLin_apply (X H x : ℝ) (z : Fin 2 → ℂ) :
    recoverLin X H x z = recover 2 X H z x := rfl

def dop (L : ℕ) (I : Idx) (n : ℕ) : (Fin 2 → ℂ) →ₗ[ℝ] ℂ :=
  if InPiece L I n then recoverLin (Xof L I) (Hof L I) n else 0

theorem tsum_dop {D : Data} {L : ℕ} (hDL : D.L = L) (hL : 1 ≤ L) (z : Idx → Fin 2 → ℂ) (n : ℕ) :
    ∑' I, dop L I n (z I) = D.Dz z n := by
  by_cases hn : L ≤ n
  · have hin := pieceOf_spec hL hn
    rw [tsum_eq_single (pieceOf L n) (fun I hI => by
      unfold dop
      rw [ite_eq_right (fun h => hI (piece_unique hL h hin))]
      rfl)]
    unfold dop Data.Dz
    rw [ite_eq_left hin, D.pieceSum_eq (hDL ▸ hL) _ (retained_of_retI hDL hin.1)
      ((inPiece_iff hDL).mp hin).2, recoverLin_apply, X_eq hDL, H_eq hDL]
  · have h0 : ∀ I, dop L I n (z I) = 0 := fun I => by
      unfold dop
      rw [ite_eq_right]
      · rfl
      intro h
      obtain ⟨b1, b2, -⟩ := piece_bounds hL h
      have := (lvP_ge (L := L) I.1).trans (b1.trans b2)
      exact hn (by exact_mod_cast this)
    simp only [h0, tsum_zero]
    unfold Data.Dz Data.pieceSum
    rw [ite_eq_left (by rw [hDL]; exact_mod_cast not_le.mp hn)]

theorem dop_norm_le {L : ℕ} {I : Idx} {n : ℕ} (h : InPiece L I n) (hX : 1 < Xof L I)
    (hH : 0 < Hof L I) (hinv : ∀ r r', |(gram 2 (Xof L I) (Hof L I))⁻¹ r r'| ≤ gramK)
    (z : Fin 2 → ℂ) : ‖dop L I n z‖ ≤ 4 * gramK * Real.log (Xof L I) / Hof L I * ‖z‖ := by
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  unfold dop
  rw [ite_eq_left h, recoverLin_apply]
  refine (recover_norm_le 2 hX hH hK hinv z (fun r => norm_le_pi_norm z r) h.2.1 h.2.2).trans
    (le_of_eq ?_)
  push_cast
  ring

theorem dop_zero {L : ℕ} {I : Idx} {n : ℕ} (h : ¬ InPiece L I n) : dop L I n = 0 := by
  unfold dop
  rw [ite_eq_right h]

theorem S_eq (D : Data) (F : ℝ → ℂ) (n : ℕ) :
    ∑' m, D.A m * (fun k : ℕ => F k) (m * n) = D.S F n := by
  unfold Data.S
  refine tsum_congr fun m => ?_
  simp only [Nat.cast_mul]

theorem rcoef_small (S : LocalData) {L : ℕ} (ε : ℕ → ℤˣ) (c : ℕ → ℂ) {n : ℕ}
    (hn : ¬ (n = 1 ∨ L ≤ n)) : rcoef S L ε c n = 0 := by
  unfold rcoef
  split_ifs with hp
  · rfl
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, ArithmeticFunction.map_zero]
  have h1 : n ≠ 1 := fun h => hn (Or.inl h)
  have hL : n < L := not_le.mp fun h => hn (Or.inr h)
  change (if n = 0 then 0 else n.factorization.prod fun p k =>
    PowerSeries.coeff k (corrFactor S L ε c p)) = 0
  rw [ite_eq_right (by omega)]
  have hpm := Nat.minFac_prime h1
  unfold Finsupp.prod
  refine Finset.prod_eq_zero (i := n.minFac) ?_ ?_
  · rw [Nat.support_factorization]
    simp [hpm, Nat.minFac_dvd, show n ≠ 0 by omega]
  · have hlt : n.minFac < L := lt_of_le_of_lt (Nat.minFac_le hpos) hL
    change PowerSeries.coeff (n.factorization n.minFac) (corrFactor S L ε c n.minFac) = 0
    unfold corrFactor
    rw [ite_eq_left hlt, PowerSeries.coeff_one, ite_eq_right]
    exact (Nat.Prime.factorization_pos_of_dvd hpm (by omega) (Nat.minFac_dvd n)).ne'

end Selberg.FixedPoint
