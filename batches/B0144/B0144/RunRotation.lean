module

public import B0144.Statements.Main

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {V : Type*}

def runStart (π : Equiv.Perm V) (z : V → Bool) : ℕ → V → V
  | 0, v => v
  | n + 1, v => if z (π.symm v) then runStart π z n (π.symm v) else v

def runRotation [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V) : V :=
  if z v then π v else runStart π z (Fintype.card V) v

def selectiveShift (π : Equiv.Perm V) (z : V → Bool) (v : V) : V :=
  if z v then π v else v

open Classical in
noncomputable def runLength (π : Equiv.Perm V) (z : V → Bool) (v : V) : ℕ :=
  if h : ∃ m, z (π.symm^[m + 1] v) = false then Nat.find h else 0

theorem iterate_symm_apply (π : Equiv.Perm V) (t : ℕ) (v : V) :
    π (π.symm^[t + 1] v) = π.symm^[t] v := by
  rw [Function.iterate_succ_apply']
  simp

theorem sameCycle_iterate_symm (π : Equiv.Perm V) (t : ℕ) (v : V) :
    π.SameCycle v (π.symm^[t] v) := by
  refine ⟨-(t : ℤ), ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, ← Equiv.Perm.iterate_eq_pow]

theorem exists_runLength [Finite V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = false) : ∃ m, z (π.symm^[m + 1] v) = false := by
  refine ⟨orderOf π.symm - 1, ?_⟩
  have hpos : 0 < orderOf π.symm := orderOf_pos π.symm
  rw [Nat.sub_add_cancel hpos, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  simpa using hv

theorem runLength_stop [Finite V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = false) : z (π.symm^[runLength π z v + 1] v) = false := by
  have h := exists_runLength π z v hv
  classical
  unfold runLength
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem runLength_run [Finite V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = false) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ runLength π z v) :
    z (π.symm^[t] v) = true := by
  have h := exists_runLength π z v hv
  classical
  have hm : runLength π z v = Nat.find h := by unfold runLength; rw [dite_eq_left h]
  rw [hm] at ht
  have := Nat.find_min h (show t - 1 < Nat.find h by omega)
  rw [Nat.sub_add_cancel ht1] at this
  simpa using this

theorem runStart_eq (π : Equiv.Perm V) (z : V → Bool) (m : ℕ) :
    ∀ (u : V) (n : ℕ), m ≤ n → (∀ t, 1 ≤ t → t ≤ m → z (π.symm^[t] u) = true) →
      z (π.symm^[m + 1] u) = false → runStart π z n u = π.symm^[m] u := by
  induction m with
  | zero =>
    intro u n _ _ hstop
    cases n with
    | zero => rfl
    | succ n =>
      simp only [zero_add, Function.iterate_one] at hstop
      simp [runStart, hstop]
  | succ m ih =>
    intro u n hn hrun hstop
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h1 : z (π.symm u) = true := by simpa using hrun 1 le_rfl (by omega)
    simp only [runStart, h1, ↓reduceIte]
    rw [ih (π.symm u) n (by omega)]
    · rw [← Function.iterate_succ_apply]
    · intro t ht1 ht
      rw [← Function.iterate_succ_apply]
      exact hrun (t + 1) (by omega) (by omega)
    · rw [← Function.iterate_succ_apply]
      exact hstop

theorem iterate_symm_injective (π : Equiv.Perm V) (t : ℕ) : Function.Injective π.symm^[t] :=
  π.symm.injective.iterate t

theorem eq_iterate_of_iterate_eq (π : Equiv.Perm V) {v v' : V} {i j : ℕ} (hij : i ≤ j)
    (h : π.symm^[i] v = π.symm^[j] v') : v = π.symm^[j - i] v' := by
  apply iterate_symm_injective π i
  rw [h, ← Function.iterate_add_apply, Nat.add_sub_cancel' hij]

theorem runLength_succ_le_card [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = false) : runLength π z v + 1 ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin (runLength π z v + 1) => π.symm^[i.1] v) := by
    intro i j hij
    simp only at hij
    have hi := i.2
    have hj := j.2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · have e := eq_iterate_of_iterate_eq π hlt.le hij
      have := runLength_run π z v hv (t := j.1 - i.1) (by omega) (by omega)
      rw [← e, hv] at this
      exact Bool.noConfusion this
    · have e := eq_iterate_of_iterate_eq π hlt.le hij.symm
      have := runLength_run π z v hv (t := i.1 - j.1) (by omega) (by omega)
      rw [← e, hv] at this
      exact Bool.noConfusion this
  simpa using Fintype.card_le_of_injective _ hinj

theorem runRotation_of_true [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = true) : runRotation π z v = π v := by
  simp [runRotation, hv]

theorem runRotation_of_false [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V)
    (hv : z v = false) : runRotation π z v = π.symm^[runLength π z v] v := by
  simp only [runRotation, hv, Bool.false_eq_true, ite_false]
  exact runStart_eq π z _ v _ (by have := runLength_succ_le_card π z v hv; omega)
    (fun t ht1 ht => runLength_run π z v hv ht1 ht) (runLength_stop π z v hv)

theorem sameCycle_runRotation [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V) :
    π.SameCycle v (runRotation π z v) := by
  cases hv : z v
  · rw [runRotation_of_false π z v hv]
    exact sameCycle_iterate_symm π _ v
  · rw [runRotation_of_true π z v hv]
    exact Equiv.Perm.SameCycle.refl _ _ |>.apply_right

theorem sameCycle_selectiveShift (π : Equiv.Perm V) (z : V → Bool) (v : V) :
    π.SameCycle v (selectiveShift π z v) := by
  unfold selectiveShift
  split_ifs
  · exact Equiv.Perm.SameCycle.refl _ _ |>.apply_right
  · exact Equiv.Perm.SameCycle.refl _ _

theorem eq_of_runs [Fintype V] (π : Equiv.Perm V) (z : V → Bool) {v v' : V}
    (hv : z v = false) (hv' : z v' = false)
    (h : π.symm^[runLength π z v] v = π.symm^[runLength π z v'] v')
    (hle : runLength π z v ≤ runLength π z v') : v = v' := by
  have e := eq_iterate_of_iterate_eq π hle h
  rcases Nat.eq_zero_or_pos (runLength π z v' - runLength π z v) with h0 | h0
  · rw [h0] at e
    exact e
  · have := runLength_run π z v' hv' (t := runLength π z v' - runLength π z v) h0 (by omega)
    rw [← e, hv] at this
    exact Bool.noConfusion this

theorem runRotation_injective [Fintype V] (π : Equiv.Perm V) (z : V → Bool) :
    Function.Injective (runRotation π z) := by
  intro v v' h
  cases hv : z v <;> cases hv' : z v'
  · rw [runRotation_of_false π z v hv, runRotation_of_false π z v' hv'] at h
    rcases le_total (runLength π z v) (runLength π z v') with hle | hle
    · exact eq_of_runs π z hv hv' h hle
    · exact (eq_of_runs π z hv' hv h.symm hle).symm
  · rw [runRotation_of_false π z v hv, runRotation_of_true π z v' hv'] at h
    have e : v' = π.symm^[runLength π z v + 1] v := by
      rw [Function.iterate_succ_apply', h]
      simp
    have := runLength_stop π z v hv
    rw [← e, hv'] at this
    exact Bool.noConfusion this
  · rw [runRotation_of_true π z v hv, runRotation_of_false π z v' hv'] at h
    have e : v = π.symm^[runLength π z v' + 1] v' := by
      rw [Function.iterate_succ_apply', ← h]
      simp
    have := runLength_stop π z v' hv'
    rw [← e, hv] at this
    exact Bool.noConfusion this
  · rw [runRotation_of_true π z v hv, runRotation_of_true π z v' hv'] at h
    exact π.injective h

noncomputable def runRotationPerm [Fintype V] (π : Equiv.Perm V) (z : V → Bool) :
    Equiv.Perm V :=
  Equiv.ofBijective (runRotation π z) (Finite.injective_iff_bijective.mp
    (runRotation_injective π z))

theorem runRotationPerm_apply [Fintype V] (π : Equiv.Perm V) (z : V → Bool) (v : V) :
    runRotationPerm π z v = runRotation π z v := rfl

theorem selectiveShift_add (π : Equiv.Perm V) (z : V → Bool) (h : V → ℝ) (v : V) :
    h (selectiveShift π z v) + h (selectiveShift π (fun x => !z x) v) = h v + h (π v) := by
  unfold selectiveShift
  cases hz : z v <;> simp [hz, add_comm]

theorem abs_sub_iterate_le (π : Equiv.Perm V) (F : V → ℝ) (v : V) (m : ℕ) :
    |F v - F (π.symm^[m] v)| ≤
      ∑ t ∈ range m, |F (π (π.symm^[t + 1] v)) - F (π.symm^[t + 1] v)| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, iterate_symm_apply]
    calc |F v - F (π.symm^[m + 1] v)|
        ≤ |F v - F (π.symm^[m] v)| + |F (π.symm^[m] v) - F (π.symm^[m + 1] v)| :=
          abs_sub_le _ _ _
      _ ≤ _ := add_le_add_left ih _

theorem weight_iterate (π : Equiv.Perm V) (a : V → V → ℝ) (ha : ∀ u v', a (π u) v' = a u v')
    (t : ℕ) (v v' : V) : a (π.symm^[t] v) v' = a v v' := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    have := ha (π.symm v) v'
    simpa using this.symm

def rowVariation [Fintype V] (π : Equiv.Perm V) (f a : V → V → ℝ) (u : V) : ℝ :=
  ∑ v', a u v' * |f (π u) v' - f u v'|

theorem rowVariation_nonneg [Fintype V] (π : Equiv.Perm V) (f a : V → V → ℝ)
    (ha0 : ∀ u v', 0 ≤ a u v') (u : V) : 0 ≤ rowVariation π f a u :=
  sum_nonneg fun _ _ => mul_nonneg (ha0 _ _) (abs_nonneg _)

theorem jump_le_of_label [Fintype V] (π : Equiv.Perm V) (y : V → Bool)
    (f a : V → V → ℝ) (ha0 : ∀ u v', 0 ≤ a u v') (ha : ∀ u v', a (π u) v' = a u v') (v : V) :
    ∑ v', a v v' * |f (selectiveShift π y v) v' - f (runRotation π y v) v'| ≤
      if y v = true then 0 else
        ∑ t ∈ range (runLength π y v), rowVariation π f a (π.symm^[t + 1] v) := by
  cases hv : y v
  · simp only [Bool.false_eq_true, ite_false]
    rw [runRotation_of_false π y v hv]
    simp only [selectiveShift, hv, Bool.false_eq_true, ite_false, rowVariation]
    rw [sum_comm]
    refine sum_le_sum fun v' _ => ?_
    calc a v v' * |f v v' - f (π.symm^[runLength π y v] v) v'|
        ≤ a v v' * ∑ t ∈ range (runLength π y v),
            |f (π (π.symm^[t + 1] v)) v' - f (π.symm^[t + 1] v) v'| :=
          mul_le_mul_of_nonneg_left (abs_sub_iterate_le π (fun x => f x v') v _) (ha0 _ _)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [weight_iterate π a ha]
  · simp [selectiveShift, runRotation_of_true π y v hv, hv]

theorem runs_injOn [Fintype V] (π : Equiv.Perm V) (y : V → Bool) :
    Set.InjOn (fun x : (_ : V) × ℕ => π.symm^[x.2 + 1] x.1)
      ↑((univ.filter (fun v => y v = false)).sigma (fun v => range (runLength π y v))) := by
  rintro ⟨v, t⟩ hx ⟨v', t'⟩ hx' hxx
  simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hx hx'
  simp only at hxx
  rcases le_total (t + 1) (t' + 1) with hle | hle
  · have ee := eq_iterate_of_iterate_eq π hle hxx
    rcases Nat.eq_zero_or_pos (t' + 1 - (t + 1)) with h0 | h0
    · rw [h0] at ee
      simp only [Function.iterate_zero, id_eq] at ee
      subst ee
      have : t = t' := by omega
      subst this
      rfl
    · have := runLength_run π y v' hx'.1 (t := t' + 1 - (t + 1)) h0 (by omega)
      rw [← ee, hx.1] at this
      exact Bool.noConfusion this
  · have ee := eq_iterate_of_iterate_eq π hle hxx.symm
    rcases Nat.eq_zero_or_pos (t + 1 - (t' + 1)) with h0 | h0
    · rw [h0] at ee
      simp only [Function.iterate_zero, id_eq] at ee
      subst ee
      have : t = t' := by omega
      subst this
      rfl
    · have := runLength_run π y v hx.1 (t := t + 1 - (t' + 1)) h0 (by omega)
      rw [← ee, hx'.1] at this
      exact Bool.noConfusion this

theorem sum_jump_le_of_label [Fintype V] (π : Equiv.Perm V) (y : V → Bool)
    (f a : V → V → ℝ) (ha0 : ∀ u v', 0 ≤ a u v') (ha : ∀ u v', a (π u) v' = a u v') :
    ∑ v, ∑ v', a v v' * |f (selectiveShift π y v) v' - f (runRotation π y v) v'| ≤
      ∑ u ∈ univ.filter (fun u => y u = true), rowVariation π f a u := by
  classical
  calc _ ≤ ∑ v, (if y v = true then 0 else
          ∑ t ∈ range (runLength π y v), rowVariation π f a (π.symm^[t + 1] v)) :=
        sum_le_sum fun v _ => jump_le_of_label π y f a ha0 ha v
    _ = ∑ v ∈ univ.filter (fun v => y v = false),
          ∑ t ∈ range (runLength π y v), rowVariation π f a (π.symm^[t + 1] v) := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        cases hy : y v <;> simp
    _ = ∑ x ∈ (univ.filter (fun v => y v = false)).sigma (fun v => range (runLength π y v)),
          rowVariation π f a (π.symm^[x.2 + 1] x.1) := by rw [sum_sigma]
    _ = ∑ u ∈ ((univ.filter (fun v => y v = false)).sigma
          (fun v => range (runLength π y v))).image (fun x => π.symm^[x.2 + 1] x.1),
          rowVariation π f a u := by
        rw [sum_image (runs_injOn π y)]
    _ ≤ ∑ u ∈ univ.filter (fun u => y u = true), rowVariation π f a u := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => rowVariation_nonneg π f a ha0 u
        intro u hu
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hx
        simp only [mem_filter, mem_univ, true_and]
        exact runLength_run π y x.1 hx.1 (by omega) (by omega)

theorem sum_jump_le [Fintype V] (π : Equiv.Perm V) (z : V → Bool)
    (f a : V → V → ℝ) (ha0 : ∀ u v', 0 ≤ a u v') (ha : ∀ u v', a (π u) v' = a u v') :
    ∑ v, ∑ v', a v v' * |f (selectiveShift π z v) v' - f (runRotation π z v) v'| +
      ∑ v, ∑ v', a v v' * |f (selectiveShift π (fun x => !z x) v) v' -
        f (runRotation π (fun x => !z x) v) v'| ≤
      ∑ u, rowVariation π f a u := by
  classical
  calc _ ≤ ∑ u ∈ univ.filter (fun u => z u = true), rowVariation π f a u +
        ∑ u ∈ univ.filter (fun u => (!z u) = true), rowVariation π f a u :=
        add_le_add (sum_jump_le_of_label π z f a ha0 ha)
          (sum_jump_le_of_label π (fun x => !z x) f a ha0 ha)
    _ = _ := by
        have : univ.filter (fun u => (!z u) = true) = univ.filter (fun u => ¬ (z u = true)) := by
          ext u; cases hz : z u <;> simp
        rw [this, sum_filter_add_sum_filter_not]

theorem runRotation_semiconj {U : Type*} [Fintype U] [Fintype V] (π : Equiv.Perm V)
    (π' : Equiv.Perm U) (e : U → V) (he : Function.Injective e) (hπ : ∀ u, π (e u) = e (π' u))
    (z : V → Bool) (u : U) : runRotation π z (e u) = e (runRotation π' (z ∘ e) u) := by
  have hsymm : ∀ u, π.symm (e u) = e (π'.symm u) := by
    intro u
    rw [Equiv.symm_apply_eq, hπ]
    simp
  have hit : ∀ t u, π.symm^[t] (e u) = e (π'.symm^[t] u) := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih => intro u; simp only [Function.iterate_succ_apply, hsymm, ih]
  cases hu : z (e u)
  · have hu' : (z ∘ e) u = false := hu
    rw [runRotation_of_false π' (z ∘ e) u hu']
    simp only [runRotation, hu, Bool.false_eq_true, ite_false]
    rw [runStart_eq π z (runLength π' (z ∘ e) u) (e u) _
      (by have := runLength_succ_le_card π' (z ∘ e) u hu'
          have := Fintype.card_le_of_injective e he; omega)
      (fun t ht1 ht => by rw [hit]; exact runLength_run π' (z ∘ e) u hu' ht1 ht)
      (by rw [hit]; exact runLength_stop π' (z ∘ e) u hu'), hit]
  · have hu' : (z ∘ e) u = true := hu
    rw [runRotation_of_true π z _ hu, runRotation_of_true π' _ u hu', hπ]

end B0144
