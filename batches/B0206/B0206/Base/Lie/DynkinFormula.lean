module

public import B0206.Base.Lie.BakerCampbellHausdorff
public import B0206.Base.Lie.PrimitiveLogarithm

@[expose] public section

namespace B0206.Base

open Finset
open scoped Nat

attribute [local instance 100] LieRing.ofAssociativeRing

theorem map_rightNormedBracket {L L' : Type*} [LieRing L] [LieRing L'] (f : L →+ L')
    (hf : ∀ u v, f ⁅u, v⁆ = ⁅f u, f v⁆) : ∀ l : List L,
    f (rightNormedBracket l) = rightNormedBracket (l.map f)
  | [] => map_zero f
  | [_] => rfl
  | x :: y :: l => by
    show f ⁅x, rightNormedBracket (y :: l)⁆ = ⁅f x, rightNormedBracket ((y :: l).map f)⁆
    rw [hf, map_rightNormedBracket f hf (y :: l)]

theorem dynkinWord_map {α β : Type*} (f : α → β) {n s : ℕ} (a b : α)
    (e : Fin n → Fin (s + 1) × Fin (s + 1)) :
    dynkinWord (f a) (f b) e = (dynkinWord a b e).map f := by
  simp [dynkinWord, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate]

theorem map_bchProduct {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L']
    [LieAlgebra ℝ L'] (f : L →ₗ[ℝ] L') (hf : ∀ u v, f ⁅u, v⁆ = ⁅f u, f v⁆) (s : ℕ) (a b : L) :
    f (bchProduct s a b) = bchProduct s (f a) (f b) := by
  simp only [bchProduct, map_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [map_smul, dynkinWord_map]
    exact congrArg _ (map_rightNormedBracket f.toAddMonoidHom hf (dynkinWord a b e))
  · exact map_zero f

theorem word_append {X : Type*} (u v : List X) : word (u ++ v) = word u * word v := by
  simp [word]

theorem word_replicate {X : Type*} (p : ℕ) (x : X) :
    word (List.replicate p x) = FreeAlgebra.ι ℝ x ^ p := by
  simp [word, List.map_replicate]

theorem sum_fin_succ_pi {M T : Type*} [AddCommMonoid M] [Fintype T] (m : ℕ)
    (F : (Fin (m + 1) → T) → M) :
    ∑ e, F e = ∑ a : T, ∑ e : Fin m → T, F (Fin.cons a e) := by
  rw [← (Fin.consEquiv fun _ => T).sum_comp, Fintype.sum_prod_type]
  rfl

theorem expProductSubOne_pow (s m : ℕ) :
    expProductSubOne s ^ m = ∑ e : Fin m → Fin (s + 1) × Fin (s + 1),
      if ∀ i, 0 < ((e i).1 : ℕ) + (e i).2 then
        (∏ i, ((((e i).1 : ℕ) ! : ℝ)⁻¹ * (((e i).2 : ℕ) ! : ℝ)⁻¹)) •
          word (dynkinWord (0 : Fin 2) 1 e)
      else 0 := by
  induction m with
  | zero => simp [dynkinWord, word_nil]
  | succ m ih =>
    rw [pow_succ', ih, expProductSubOne, Finset.sum_mul_sum, sum_fin_succ_pi]
    refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
    have hc : (∀ i : Fin (m + 1), 0 < (((Fin.cons a e : Fin (m + 1) → _) i).1 : ℕ) +
        ((Fin.cons a e : Fin (m + 1) → _) i).2) ↔
        0 < (a.1 : ℕ) + a.2 ∧ ∀ i, 0 < ((e i).1 : ℕ) + (e i).2 := by
      rw [Fin.forall_fin_succ]
      simp
    have hcoef : (∏ i : Fin (m + 1),
        (((((Fin.cons a e : Fin (m + 1) → _) i).1 : ℕ) ! : ℝ)⁻¹ *
          ((((Fin.cons a e : Fin (m + 1) → _) i).2 : ℕ) ! : ℝ)⁻¹)) =
        (((a.1 : ℕ) ! : ℝ)⁻¹ * ((a.2 : ℕ) ! : ℝ)⁻¹) *
          ∏ i, ((((e i).1 : ℕ) ! : ℝ)⁻¹ * (((e i).2 : ℕ) ! : ℝ)⁻¹) := by
      rw [Fin.prod_univ_succ]
      simp
    have hw : word (dynkinWord (0 : Fin 2) 1 (Fin.cons a e : Fin (m + 1) → _)) =
        (FreeAlgebra.ι ℝ 0 ^ (a.1 : ℕ) * FreeAlgebra.ι ℝ 1 ^ (a.2 : ℕ)) *
          word (dynkinWord (0 : Fin 2) 1 e) := by
      simp only [dynkinWord, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
        word_append, word_replicate]
    rw [hcoef, hw]
    by_cases ha : 0 < (a.1 : ℕ) + a.2
    · by_cases he : ∀ i, 0 < ((e i).1 : ℕ) + (e i).2
      · rw [ite_eq_left ha, ite_eq_left he, ite_eq_left (hc.2 ⟨ha, he⟩), smul_mul_smul]
      · rw [ite_eq_right he, mul_zero, ite_eq_right (fun h => he (hc.1 h).2)]
    · rw [ite_eq_right ha, zero_mul, ite_eq_right (fun h => ha (hc.1 h).1)]

theorem map_logExpProduct_eq_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (s : ℕ)
    (L : FreeAlgebra ℝ (Fin 2) →ₗ[ℝ] M) :
    L (logExpProduct s) = ∑ n ∈ range s, ((-1 : ℝ) ^ n / (n + 1)) •
      ∑ e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1),
        if ∀ i, 0 < ((e i).1 : ℕ) + (e i).2 then
          (∏ i, ((((e i).1 : ℕ) ! : ℝ)⁻¹ * (((e i).2 : ℕ) ! : ℝ)⁻¹)) •
            L (word (dynkinWord (0 : Fin 2) 1 e))
        else 0 := by
  simp only [logExpProduct, expProductSubOne_pow, map_sum, map_smul]
  refine sum_congr rfl fun n _ => congrArg _ (sum_congr rfl fun e _ => ?_)
  split_ifs
  · rw [map_smul]
  · exact map_zero L

theorem length_dynkinWord_pos {s n : ℕ} {e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1)}
    (he : ∀ i, 0 < ((e i).1 : ℕ) + (e i).2) :
    0 < (dynkinWord (0 : Fin 2) 1 e).length := by
  rw [length_dynkinWord]
  exact lt_of_lt_of_le (he 0) (Finset.single_le_sum
    (f := fun i => ((e i).1 : ℕ) + (e i).2) (fun i _ => Nat.zero_le _) (Finset.mem_univ 0))

theorem homogeneousComponent_zero_logExpProduct (s : ℕ) :
    homogeneousComponent 0 (logExpProduct s) = 0 := by
  rw [map_logExpProduct_eq_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Finset.sum_eq_zero fun e _ => ?_, smul_zero]
  split_ifs with he
  · rw [homogeneousComponent_word, ite_eq_right (length_dynkinWord_pos he).ne', smul_zero]
  · rfl

theorem homogeneousComponent_logExpProduct_eq {s k : ℕ} (hk : k ≤ s) :
    homogeneousComponent k (logExpProduct s) =
      (k : ℝ)⁻¹ • rightNormedBracketing (homogeneousComponent k (logExpProduct s)) := by
  rcases k with _ | k
  · rw [homogeneousComponent_zero_logExpProduct, map_zero, smul_zero]
  · rw [rightNormedBracketing_homogeneousComponent_logExpProduct hk, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

theorem rightNormedBracketing_homogeneousComponent_logExpProduct_eq_sum (s k : ℕ) :
    rightNormedBracketing (homogeneousComponent k (logExpProduct s)) =
      ∑ n ∈ range s, ((-1 : ℝ) ^ n / (n + 1)) •
        ∑ e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1),
          if ∀ i, 0 < ((e i).1 : ℕ) + (e i).2 then
            (∏ i, ((((e i).1 : ℕ) ! : ℝ)⁻¹ * (((e i).2 : ℕ) ! : ℝ)⁻¹)) •
              (if (dynkinWord (0 : Fin 2) 1 e).length = k then
                bracketWord (dynkinWord (0 : Fin 2) 1 e) else 0)
          else 0 := by
  have := map_logExpProduct_eq_sum s (rightNormedBracketing ∘ₗ homogeneousComponent k)
  simp only [LinearMap.comp_apply, homogeneousComponent_word, apply_ite rightNormedBracketing,
    map_zero, rightNormedBracketing_word] at this
  exact this

theorem bchProduct_eq_sum_homogeneousComponent (s : ℕ) :
    bchProduct s (FreeAlgebra.ι ℝ (0 : Fin 2)) (FreeAlgebra.ι ℝ 1) =
      ∑ k ∈ range (s + 1), homogeneousComponent k (logExpProduct s) := by
  rw [Finset.sum_congr rfl fun k hk =>
    homogeneousComponent_logExpProduct_eq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  simp only [rightNormedBracketing_homogeneousComponent_logExpProduct_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  unfold bchProduct
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hlen := length_dynkinWord (0 : Fin 2) 1 e
  have hword : rightNormedBracket (dynkinWord (FreeAlgebra.ι ℝ (0 : Fin 2))
      (FreeAlgebra.ι ℝ 1) e) = bracketWord (dynkinWord (0 : Fin 2) 1 e) := by
    rw [bracketWord, ← dynkinWord_map]
  rw [hword]
  by_cases he : ∀ i, 0 < ((e i).1 : ℕ) + (e i).2
  · simp only [ite_eq_left he, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq (range (s + 1)) (dynkinWord (0 : Fin 2) 1 e).length]
    by_cases hs : ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s
    · rw [ite_eq_left ⟨he, hs⟩, ite_eq_left (Finset.mem_range.2 (by omega)), smul_smul,
        smul_smul]
      congr 1
      rw [hlen]
      push_cast
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        Finset.prod_inv_distrib]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (by rw [Finset.mem_range]; omega)]
  · simp only [ite_eq_right he, smul_zero, Finset.sum_const_zero]
    rw [ite_eq_right (fun h => he h.1)]

theorem nilpotentExp_mul_nilpotentExp {A : Type*} [Ring A] [Algebra ℝ A] (s : ℕ) (a b : A)
    (h : ∀ w : List (Fin 2), w.length = s + 1 → (w.map ![a, b]).prod = 0) :
    nilpotentExp a * nilpotentExp b = nilpotentExp (bchProduct s a b) := by
  set ev : FreeAlgebra ℝ (Fin 2) →ₐ[ℝ] A := FreeAlgebra.lift ℝ ![a, b]
  have hev : ∀ w : List (Fin 2), ev (word w) = (w.map ![a, b]).prod := by
    intro w
    rw [map_word]
    congr 2
    funext i
    exact FreeAlgebra.lift_ι_apply _ _
  have hword : ∀ w : List (Fin 2), s + 1 ≤ w.length → ev (word w) = 0 := by
    intro w hw
    rw [hev, ← List.take_append_drop (s + 1) w, List.map_append, List.prod_append,
      h _ (by rw [List.length_take]; omega), zero_mul]
  have ha : a ^ (s + 1) = 0 := by
    have := h (List.replicate (s + 1) 0) (by simp)
    simpa [List.map_replicate] using this
  have hb : b ^ (s + 1) = 0 := by
    have := h (List.replicate (s + 1) 1) (by simp)
    simpa [List.map_replicate] using this
  have hE : ev (expProductSubOne s) ^ (s + 1) = 0 := by
    rw [← map_pow, expProductSubOne_pow, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with he
    · rw [map_smul, hword _ ?_, smul_zero]
      rw [length_dynkinWord]
      calc s + 1 = ∑ _i : Fin (s + 1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => he i
    · exact map_zero ev
  have hlog : ev (logExpProduct s) = nilpotentLog (ev (expProductSubOne s)) :=
    map_logExpProduct s ev hE
  have hone : ev (1 + expProductSubOne s) = nilpotentExp a * nilpotentExp b := by
    have := map_one_add_expProductSubOne s ev (by
      show ev (FreeAlgebra.ι ℝ 0) ^ (s + 1) = 0
      rw [FreeAlgebra.lift_ι_apply]; exact ha) (by
      show ev (FreeAlgebra.ι ℝ 1) ^ (s + 1) = 0
      rw [FreeAlgebra.lift_ι_apply]; exact hb)
    rwa [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at this
  have htrunc : ev (∑ k ∈ range (s + 1), homogeneousComponent k (logExpProduct s)) =
      ev (logExpProduct s) := by
    have := LinearMap.congr_fun (linearMap_ext_word
      (f := ev.toLinearMap ∘ₗ ∑ k ∈ range (s + 1), homogeneousComponent k)
      (g := ev.toLinearMap) fun w => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply,
          homogeneousComponent_word, AlgHom.toLinearMap_apply, map_sum]
        simp only [apply_ite ev, map_zero]
        rw [Finset.sum_ite_eq (range (s + 1)) w.length]
        split_ifs with hw
        · rfl
        · rw [hword w (by rw [Finset.mem_range] at hw; omega)]) (logExpProduct s)
    simpa [map_sum] using this
  have hbch : ev (bchProduct s (FreeAlgebra.ι ℝ (0 : Fin 2)) (FreeAlgebra.ι ℝ 1)) =
      bchProduct s a b := by
    rw [show ev (bchProduct s (FreeAlgebra.ι ℝ (0 : Fin 2)) (FreeAlgebra.ι ℝ 1)) =
        ev.toLinearMap (bchProduct s (FreeAlgebra.ι ℝ (0 : Fin 2)) (FreeAlgebra.ι ℝ 1)) from rfl,
      map_bchProduct ev.toLinearMap (fun u v => by
        simp [Ring.lie_def, map_sub, map_mul])]
    simp [ev, FreeAlgebra.lift_ι_apply]
  have hvn : IsNilpotent (ev (expProductSubOne s)) := ⟨s + 1, hE⟩
  rw [← hbch, bchProduct_eq_sum_homogeneousComponent, htrunc, hlog,
    nilpotentExp_nilpotentLog hvn, ← hone, map_add, map_one]

end B0206.Base
