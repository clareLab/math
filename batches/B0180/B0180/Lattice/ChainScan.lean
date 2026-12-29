module

public import B0180.Lattice.IntegerElim
public import B0180.Basic.BoxScan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

def ChainCand (i : ℕ) (w : Fin d → ℤ) : Prop := w ∈ Λ ∧ elimNum (cv Λ) i w ≠ 0

variable {Λ}

theorem chainCand_iff {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) {w : Fin d → ℤ} :
    ChainCand Λ i w ↔ w ∈ Λ ∧ toQ w ∉ Wc Λ i := by
  unfold ChainCand
  rw [← Wsp_cv, mem_Wsp_iff_elimNum (cv Λ) (hasPivots_cv Λ hout)]

theorem out_iff_exists_chainCand {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) :
    Out Λ (Wc Λ i) ↔ ∃ w, ChainCand Λ i w := by
  constructor
  · rintro ⟨u, hu, hu'⟩
    exact ⟨u, (chainCand_iff hout).2 ⟨hu, hu'⟩⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, ((chainCand_iff hout).1 hw).1, ((chainCand_iff hout).1 hw).2⟩

theorem cv_eq_minNormLex {i : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) (ho : Out Λ (Wc Λ i)) :
    cv Λ i = minNormLex (ChainCand Λ i) := by
  have hex : ∃ w, ChainCand Λ i w := (out_iff_exists_chainCand hout).1 ho
  obtain ⟨hb, hbmin, hblex⟩ := minNormLex_spec hex
  set b := minNormLex (ChainCand Λ i) with hbdef
  have hmo : MinOut Λ (Wc Λ i) b := by
    obtain ⟨h1, h2⟩ := (chainCand_iff hout).1 hb
    exact ⟨h1, h2, fun w hw hw' => hbmin w ((chainCand_iff hout).2 ⟨hw, hw'⟩)⟩
  show minNormLex (MinOut Λ (Wc Λ i)) = b
  refine minNormLex_eq_of_least (R := nrm b) (mem_box.2 le_rfl) hmo fun u _ hu => ?_
  have hcu : ChainCand Λ i u := (chainCand_iff hout).2 ⟨hu.1, hu.2.1⟩
  have h1 : nrm u = nrm b := le_antisymm (hu.2.2 b hmo.1 hmo.2.1) (hbmin u hcu)
  exact Or.inr ⟨h1.symm, hblex u hcu h1.le⟩

theorem cv_of_found {i R : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m)) {b : Fin d → ℤ}
    (hbR : b ∈ box R) (hb : ChainCand Λ i b) (hmin : minNormLex (ChainCand Λ i) = b) :
    Out Λ (Wc Λ i) ∧ cv Λ i = b ∧ cl Λ i ≤ R := by
  have ho : Out Λ (Wc Λ i) := (out_iff_exists_chainCand hout).2 ⟨b, hb⟩
  have hcv : cv Λ i = b := (cv_eq_minNormLex hout ho).trans hmin
  refine ⟨ho, hcv, ?_⟩
  unfold cl
  rw [hcv]
  exact mem_box.1 hbR

theorem not_found {i R : ℕ} (hout : ∀ m < i, Out Λ (Wc Λ m))
    (hnone : ∀ w ∈ box R, ¬ ChainCand Λ i w) : ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R) := by
  rintro ⟨ho, hcl⟩
  exact hnone (cv Λ i) (mem_box.2 hcl) ((chainCand_iff hout).2 ⟨cv_mem ho, cv_notMem ho⟩)

omit [NeZero d] in
theorem lev_eq_of {R L : ℕ} (h1 : ∀ m < L, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R)
    (h2 : ¬ (Out Λ (Wc Λ L) ∧ cl Λ L ≤ R)) : lev Λ R = L := by
  classical
  have hL : ¬ Out Λ (Wc Λ L) ∨ R < cl Λ L := by
    by_cases ho : Out Λ (Wc Λ L)
    · exact Or.inr (not_le.1 fun h => h2 ⟨ho, h⟩)
    · exact Or.inl ho
  refine le_antisymm (Nat.find_min' (exists_stop Λ R) hL) ?_
  by_contra hlt
  push Not at hlt
  have := h1 _ hlt
  rcases lev_spec Λ R with h | h
  · exact h this.1
  · omega

def elimBound (R : ℕ) : ℕ → ℕ
  | 0 => R
  | m + 1 => 2 * (elimBound R m * elimBound R m)

theorem abs_elimNum_le {v : ℕ → Fin d → ℤ} {R i : ℕ} (hv : ∀ m < i, nrm (v m) ≤ R) :
    ∀ m ≤ i, ∀ z : Fin d → ℤ, nrm z ≤ R → ∀ t, |elimNum v m z t| ≤ elimBound R m := by
  intro m
  induction m with
  | zero =>
    intro _ z hz t
    show |z t| ≤ (R : ℤ)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (natAbs_le_nrm z t).trans hz
  | succ m ih =>
    intro hm z hz t
    have hY := ih (by omega) (v m) (hv m (by omega))
    have hN := ih (by omega) z hz
    show |elimNum v m (v m) (maxIndex (elimNum v m (v m))) * elimNum v m z t -
      elimNum v m z (maxIndex (elimNum v m (v m))) * elimNum v m (v m) t| ≤
        ((2 * (elimBound R m * elimBound R m) : ℕ) : ℤ)
    have h1 : |elimNum v m (v m) (maxIndex (elimNum v m (v m))) * elimNum v m z t| ≤
        (elimBound R m : ℤ) * elimBound R m := by
      rw [abs_mul]
      exact mul_le_mul (hY _) (hN t) (abs_nonneg _) (by positivity)
    have h2 : |elimNum v m z (maxIndex (elimNum v m (v m))) * elimNum v m (v m) t| ≤
        (elimBound R m : ℤ) * elimBound R m := by
      rw [abs_mul]
      exact mul_le_mul (hN _) (hY t) (abs_nonneg _) (by positivity)
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    push_cast
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem two_mul_elimBound_le (R : ℕ) : ∀ m, 2 * elimBound R m ≤ (2 * R) ^ 2 ^ m
  | 0 => by simp [elimBound]
  | m + 1 => by
    have ih := two_mul_elimBound_le R m
    have e : (2 * R) ^ 2 ^ (m + 1) = (2 * R) ^ 2 ^ m * (2 * R) ^ 2 ^ m := by
      rw [pow_succ, pow_mul, sq]
    rw [e]
    show 2 * (2 * (elimBound R m * elimBound R m)) ≤ _
    nlinarith

end B0180
