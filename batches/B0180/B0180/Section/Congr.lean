module

public import B0180.Commuting.Product
import Mathlib.Tactic.Common
import Mathlib.Tactic.Abel

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d]

theorem El_eq_of_agree {v v' : ℕ → Fin d → ℤ} (i : ℕ) (h : ∀ k < i, v k = v' k) :
    El v i = El v' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [El]
    rw [ih fun k hk => h k (by omega), h i (Nat.lt_succ_self i)]

theorem yv_eq_of_agree {v v' : ℕ → Fin d → ℤ} {i : ℕ} (h : ∀ k ≤ i, v k = v' k) :
    yv v i = yv v' i := by
  unfold yv
  rw [El_eq_of_agree i fun k hk => h k hk.le, h i le_rfl]

theorem pv_eq_of_agree {v v' : ℕ → Fin d → ℤ} {i : ℕ} (h : ∀ k ≤ i, v k = v' k) :
    pv v i = pv v' i := by
  unfold pv
  rw [yv_eq_of_agree h]

theorem lam_eq_of_agree {v v' : ℕ → Fin d → ℤ} {i : ℕ} (h : ∀ k ≤ i, v k = v' k) :
    lam v i = lam v' i := by
  unfold lam
  rw [pv_eq_of_agree h, El_eq_of_agree i fun k hk => h k hk.le]

section Agree

variable {Λ Λ' : AddSubgroup (Fin d → ℤ)} {R r : ℕ}
  (hΛ : ∀ u, nrm u ≤ R → (u ∈ Λ ↔ u ∈ Λ')) (hrR : 2 ^ d * r ≤ R)
include hΛ hrR

omit [NeZero d] in
theorem agree_le : ∀ u, nrm u ≤ r → (u ∈ Λ ↔ u ∈ Λ') := fun u hu =>
  hΛ u (hu.trans ((Nat.le_mul_of_pos_left r (by positivity)).trans hrR))

omit [NeZero d] in
theorem lev_eq_of_agree : lev Λ' r = lev Λ r := lev_congr (agree_le hΛ hrR)

omit [NeZero d] in
theorem cv_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : cv Λ' i = cv Λ i :=
  cv_congr (agree_le hΛ hrR) hi

omit [NeZero d] in
theorem cl_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : cl Λ' i = cl Λ i := by
  unfold cl
  rw [cv_eq_of_agree hΛ hrR hi]

omit [NeZero d] in
theorem Wc_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : Wc Λ' i = Wc Λ i :=
  Wc_congr (agree_le hΛ hrR) i hi

theorem Hs_le_of_agree (i : ℕ) (hi : i ≤ lev Λ r) : Hs Λ i ≤ Hs Λ' i := by
  induction i with
  | zero =>
    intro h hh
    have h0 : toQ h = 0 := by
      have := ((mem_Hs Λ).1 hh).2
      rwa [Wc_zero, Submodule.mem_bot] at this
    have : h = 0 := toQ_injective (by rw [h0, map_zero])
    rw [this]
    exact (Hs Λ' 0).zero_mem
  | succ i ih =>
    intro h hh
    obtain ⟨ho, hcl⟩ := out_of_lt_lev Λ (r := r) (i := i) (by omega)
    obtain ⟨k, hk⟩ := exists_sub_hv_mem ho hh
    have h1 := ih (by omega) hk
    have hv1 : hv Λ i ∈ Hs Λ' (i + 1) := by
      obtain ⟨hvH, -, hvn⟩ := hv_spec ho
      have hid := lt_d_of_out Λ ho
      refine ⟨(hΛ _ (hvn.trans ?_)).1 hvH.1, ?_⟩
      · calc 2 ^ (i + 1) * cl Λ i ≤ 2 ^ d * r :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hid) hcl
          _ ≤ R := hrR
      · show toQ (hv Λ i) ∈ Wc Λ' (i + 1)
        rw [Wc_eq_of_agree hΛ hrR hi]
        exact hvH.2
    have e : h = (h - k • hv Λ i) + k • hv Λ i := by abel
    rw [e]
    exact (Hs Λ' (i + 1)).add_mem (Hs_mono Λ' (Nat.le_succ i) h1)
      ((Hs Λ' (i + 1)).zsmul_mem hv1 k)

theorem Hs_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : Hs Λ' i = Hs Λ i := by
  refine le_antisymm ?_ (Hs_le_of_agree hΛ hrR i hi)
  exact Hs_le_of_agree (fun u hu => (hΛ u hu).symm) hrR i
    (by rw [lev_eq_of_agree hΛ hrR]; exact hi)

omit [NeZero d] in
theorem cvs_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : ∀ k ≤ i, cv Λ' k = cv Λ k :=
  fun k hk => cv_eq_of_agree hΛ hrR (by omega)

theorem pv_cv_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : pv (cv Λ') i = pv (cv Λ) i :=
  pv_eq_of_agree (cvs_eq_of_agree hΛ hrR hi)

theorem lam_cv_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : lam (cv Λ') i = lam (cv Λ) i :=
  lam_eq_of_agree (cvs_eq_of_agree hΛ hrR hi)

theorem ht_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : ht Λ' i = ht Λ i := by
  unfold ht
  rw [Hs_eq_of_agree hΛ hrR (show i + 1 ≤ lev Λ r by omega), lam_cv_eq_of_agree hΛ hrR hi]

theorem hv_eq_of_agree {i : ℕ} (hi : i < lev Λ r) : hv Λ' i = hv Λ i := by
  unfold hv
  rw [Hs_eq_of_agree hΛ hrR (show i + 1 ≤ lev Λ r by omega), lam_cv_eq_of_agree hΛ hrR hi,
    ht_eq_of_agree hΛ hrR hi, cl_eq_of_agree hΛ hrR hi]

theorem sec_eq_of_agree (i : ℕ) (hi : i ≤ lev Λ r) : sec Λ' i = sec Λ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [sec]
    rw [ih (by omega), pv_cv_eq_of_agree hΛ hrR (show i < lev Λ r by omega),
      hv_eq_of_agree hΛ hrR (show i < lev Λ r by omega), Hs_eq_of_agree hΛ hrR hi]

theorem canS_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : canS Λ' i = canS Λ i := by
  unfold canS
  rw [sec_eq_of_agree hΛ hrR i hi]

theorem redS_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : redS Λ' i = redS Λ i := by
  unfold redS
  rw [sec_eq_of_agree hΛ hrR i hi]

theorem Piv_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : Piv Λ' i = Piv Λ i := by
  unfold Piv
  refine image_congr fun j hj => ?_
  exact pv_cv_eq_of_agree hΛ hrR (by have := mem_range.1 (mem_coe.1 hj); omega)

omit [NeZero d] in
theorem pbd_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) : pbd Λ' i = pbd Λ i := by
  unfold pbd
  refine sum_congr rfl fun j hj => ?_
  rw [cl_eq_of_agree hΛ hrR (by have := mem_range.1 hj; omega)]

theorem prism_eq_of_agree {i : ℕ} (hi : i ≤ lev Λ r) (lo hi' : Fin d → ℤ) :
    prism Λ' i lo hi' = prism Λ i lo hi' := by
  unfold prism
  rw [Piv_eq_of_agree hΛ hrR hi, pbd_eq_of_agree hΛ hrR hi, canS_eq_of_agree hΛ hrR hi]

end Agree

end B0180
