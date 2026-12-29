module

public import B0186.Defect

public section

namespace B0186

open Statements

universe u

variable {S T : Type} {F : Type*} [Field F] {n m K L : ℕ}
  {R : Set (FreeGroup S)} {U : Set (FreeGroup T)}
  {a : FreeGroup T →* FreeGroup S} {b : FreeGroup S →* FreeGroup T}

theorem exact_subst (h : liftBounds R U a b K L) {B : T → UnitMat F m} (hB : exactOn U B) :
    exactOn R (substTuple b B) := by
  intro r hr
  rw [lift_subst]
  exact PresentedGroup.to_group_eq_one_of_mem_closure (f := B) hB _
    (h.2.2.2.2.2 r hr)

theorem small_subst (h : liftBounds R U a b K L) {A : S → UnitMat F n} {t δ : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hd : t ≤ δ) (hA : defectLt R A (t / K)) :
    defectLt U (substTuple a A) δ := by
  intro r hr
  unfold relRank
  rw [lift_subst]
  exact (defect_lt hn h.1 ht hA (h.2.2.1 r hr)).trans_le
    (mul_le_mul_of_nonneg_right hd (by positivity))

theorem return_lt (h : liftBounds R U a b K L) {A : S → UnitMat F n} {t : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hA : defectLt R A (t / K)) (s : S) :
    (((A s).val - (substTuple b (substTuple a A) s).val).rank : ℝ) < t * n := by
  have he := defect_lt hn h.1 ht hA (h.2.2.2.1 s)
  unfold relRank at he
  rw [map_mul, map_inv, FreeGroup.lift_apply_of, ← B0174.rank_mul_unit _ (A s),
    sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right] at he
  change (((A s).val - (FreeGroup.lift (substTuple a A) (b (FreeGroup.of s))).val).rank :
    ℝ) < t * n
  rw [lift_subst, B0174.rank_sub_comm]
  exact he

theorem loss_pos (flex : Bool) (hl : 0 < L) : 0 < loss flex L := by
  cases flex <;> simp [loss] <;> positivity

theorem transfer_bound (h : liftBounds R U a b K L) {A : S → UnitMat F n}
    (B : T → UnitMat F m) {t e : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hA : defectLt R A (t / K)) (flex : Bool) (hm : flex = true ∨ m = n)
    (hg : Nonempty T ∨ m = n) (he : 0 < e)
    (hB : ∀ i, (dist (substTuple a A i).val (B i).val : ℝ) < e * n) (s : S) :
    (dist (A s).val (substTuple b B s).val : ℝ) < (t + loss flex L * e) * n := by
  let C := substTuple a A
  obtain ⟨ρ, hρ, hd⟩ := integer_bound (show 0 < e * n by positivity)
  have hc (i : T) : dist (C i).val (B i).val ≤ ρ := hd _ (hB i)
  have gap : max n m - min n m ≤ ρ := by
    rcases hg with hi | rfl
    · let i := Classical.choice hi
      exact (B0174.card_sub_le_rank_pad_sub (le_max_left n m) (le_max_right n m)
        _ _ (C i).isUnit (B i).isUnit).trans (hc i)
    · simp
  obtain ⟨l, hl, hw⟩ := h.2.2.2.2.1 s
  have hw' := word_le C B ρ hc l
  rw [hw] at hw'
  have bound : (dist (substTuple b C s).val (substTuple b B s).val : ℝ) ≤
      loss flex L * ρ := by
    cases flex
    · have hmn : m = n := hm.resolve_left (by decide)
      have hg0 : max n m - min n m = 0 := by omega
      rw [hg0, add_zero] at hw'
      simp only [loss, Bool.false_eq_true, ite_false]
      exact_mod_cast hw'.trans (Nat.mul_le_mul_right ρ hl)
    · have e' := hw'.trans (Nat.add_le_add (Nat.mul_le_mul_right ρ hl) gap)
      rw [← Nat.succ_mul] at e'
      simp only [loss, ite_true]
      exact_mod_cast e'
  have tri := dist_triangle (A s).val (substTuple b C s).val (substTuple b B s).val
  have tri' := (Nat.cast_le (α := ℝ)).mpr tri
  rw [Nat.cast_add] at tri'
  rw [add_mul, mul_assoc (loss flex L)]
  exact tri'.trans_lt (add_lt_add (return_lt h hn ht hA s)
    (bound.trans_lt (mul_lt_mul_of_pos_left hρ (loss_pos flex h.2.1))))

theorem transfer_admissible (h : liftBounds R U a b K L) (flex : Bool) {ε δ : ℝ}
    (he : 0 < ε) (hd : 0 < δ)
    (hu : admissible F U flex (ε / (2 * loss flex L)) δ) :
    admissible F R flex ε (min (ε / 2) δ / K) := by
  intro n hn A hA
  have ht := lt_min (half_pos he) hd
  have hl := loss_pos flex h.2.1
  have hu' := small_subst h hn ht (min_le_right _ _) hA
  obtain ⟨m, B, hpos, hm, hb, hb', hg⟩ :
      ∃ (m : ℕ) (B : T → UnitMat F m), 0 < m ∧ (flex = true ∨ m = n) ∧ exactOn U B ∧
        (∀ i, (dist (substTuple a A i).val (B i).val : ℝ) < ε / (2 * loss flex L) * n) ∧
        (Nonempty T ∨ m = n) := by
    rcases isEmpty_or_nonempty T with hT | hT
    · refine ⟨n, fun _ => 1, hn, Or.inr rfl, ?_, isEmptyElim, Or.inr rfl⟩
      intro r _
      have e : FreeGroup.lift (fun _ : T => (1 : UnitMat F n)) = 1 :=
        FreeGroup.ext_hom _ _ isEmptyElim
      rw [e]
      rfl
    · obtain ⟨m, B, hp, hm, hb, hc⟩ := hu n hn _ hu'
      exact ⟨m, B, hp, hm, hb, hc, Or.inl hT⟩
  refine ⟨m, substTuple b B, hpos, hm, exact_subst h hb, fun s => ?_⟩
  refine (transfer_bound h B hn ht hA flex hm hg (by positivity) hb' s).trans_le ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show loss flex L * (ε / (2 * loss flex L)) = ε / 2 by field_simp]
  linarith [min_le_left (ε / 2) δ]

theorem transfer_far (h : liftBounds R U a b K L) {A : S → UnitMat F n} {δ c θ : ℝ}
    (hn : 0 < n) (hd : 0 < δ) (hc : 0 < c) (hp : 0 < θ) (ht : θ < 1)
    (hA : defectLt R A (min δ (θ * c) / K)) (hf : separated R A c) :
    defectLt U (substTuple a A) δ ∧
      ∀ flex : Bool, separatedAt U (substTuple a A) flex ((1 - θ) * c / loss flex L) := by
  have hm := lt_min hd (mul_pos hp hc)
  refine ⟨small_subst h hn hm (min_le_left _ _) hA, ?_⟩
  intro flex m B hsize hb
  by_contra! hclose
  have hT : Nonempty T := by
    by_contra h0
    have : IsEmpty T := not_nonempty_iff.mp h0
    have ex : exactOn U (substTuple a A) := by
      intro r _
      have e : FreeGroup.lift (substTuple a A) = 1 := FreeGroup.ext_hom _ _ isEmptyElim
      rw [e]
      rfl
    obtain ⟨s, hs⟩ := hf n _ (exact_subst h ex)
    rw [Statements.dist, B0174.Statements.padDist, max_self, B0174.pad_self,
      B0174.pad_self] at hs
    have hlt := return_lt h hn hm hA s
    have hle : min δ (θ * c) ≤ c :=
      (min_le_right _ _).trans (mul_le_of_le_one_left hc.le ht.le)
    exact (not_lt.mpr hs) (hlt.trans_le (mul_le_mul_of_nonneg_right hle (by positivity)))
  obtain ⟨s, hs⟩ := hf m _ (exact_subst h hb)
  have hl := loss_pos flex h.2.1
  have hlt := transfer_bound h B hn hm hA flex hsize (Or.inl hT)
    (show 0 < (1 - θ) * c / loss flex L by have := sub_pos.mpr ht; positivity) hclose s
  apply (not_lt.mpr hs)
  refine hlt.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_div_cancel₀ _ hl.ne']
  nlinarith [min_le_right δ (θ * c)]

end B0186
