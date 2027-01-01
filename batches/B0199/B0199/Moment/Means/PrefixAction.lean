module

public import B0199.Moment.Means.RowCharacter
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open Finset

variable {G V : Type} [Group G] [AddCommGroup V] {p : ℕ}

def boolAct (act : G → V → V) {t : ℕ} (η : Fin t → G → ZMod p) (g : G)
    (f : Finset (Fin t) → V) : Finset (Fin t) → V :=
  fun J => ∑ I ∈ J.powerset, (∏ i ∈ I, η i g).val • act g (f (J \ I))

theorem nsmul_mod_of_torsion (hp : ∀ v : V, p • v = 0) (n : ℕ) (v : V) : (n % p) • v = n • v := by
  conv_rhs => rw [← Nat.mod_add_div n p, add_nsmul, mul_nsmul', hp, add_zero]

theorem val_mul_nsmul [NeZero p] (hp : ∀ v : V, p • v = 0) (a b : ZMod p) (v : V) :
    (a * b).val • v = a.val • b.val • v := by
  rw [ZMod.val_mul, nsmul_mod_of_torsion hp, ← mul_nsmul', mul_comm]

theorem val_add_nsmul' [NeZero p] (hp : ∀ v : V, p • v = 0) (a b : ZMod p) (v : V) :
    (a + b).val • v = a.val • v + b.val • v := by
  rw [ZMod.val_add, nsmul_mod_of_torsion hp, add_nsmul]

theorem val_sum_nsmul [NeZero p] (hp : ∀ v : V, p • v = 0) {α : Type} (s : Finset α)
    (a : α → ZMod p) (v : V) : (∑ x ∈ s, a x).val • v = ∑ x ∈ s, (a x).val • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, val_add_nsmul' hp, ih]

theorem act_nsmul {act : G → V → V} (hact : IsDistribAction act) (g : G) (n : ℕ) (v : V) :
    act g (n • v) = n • act g v := by
  induction n with
  | zero => simp [act_zero hact]
  | succ n ih => rw [succ_nsmul, hact.2.2, ih, succ_nsmul]

theorem act_sum {act : G → V → V} (hact : IsDistribAction act) (g : G) {α : Type}
    (s : Finset α) (v : α → V) : act g (∑ x ∈ s, v x) = ∑ x ∈ s, act g (v x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero hact]
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, hact.2.2, ih]

theorem nsmul_finset_sum {α : Type} (n : ℕ) (s : Finset α) (v : α → V) :
    n • ∑ x ∈ s, v x = ∑ x ∈ s, n • v x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, nsmul_add, ih]

theorem boolAct_mul [NeZero p] {act : G → V → V} (hact : IsDistribAction act)
    (hp : ∀ v : V, p • v = 0) {t : ℕ} {η : Fin t → G → ZMod p}
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (g h : G) (f : Finset (Fin t) → V) :
    boolAct act η (g * h) f = boolAct act η g (boolAct act η h f) := by
  classical
  funext J
  simp only [boolAct]
  have hL : ∀ K ∈ J.powerset, (∏ i ∈ K, η i (g * h)).val • act (g * h) (f (J \ K)) =
      ∑ I ∈ K.powerset, ((∏ i ∈ I, η i g) * ∏ i ∈ K \ I, η i h).val •
        act (g * h) (f (J \ K)) := by
    intro K _
    simp only [hη]
    rw [prod_add, val_sum_nsmul hp]
  have hR : ∀ I ∈ J.powerset, (∏ i ∈ I, η i g).val • act g
      (∑ M ∈ (J \ I).powerset, (∏ i ∈ M, η i h).val • act h (f ((J \ I) \ M))) =
      ∑ M ∈ (J \ I).powerset, ((∏ i ∈ I, η i g) * ∏ i ∈ M, η i h).val •
        act (g * h) (f (J \ (I ∪ M))) := by
    intro I _
    rw [act_sum hact, nsmul_finset_sum]
    refine sum_congr rfl fun M _ => ?_
    have e : (J \ I) \ M = J \ (I ∪ M) := by
      ext x
      simp [and_assoc, not_or]
    rw [act_nsmul hact, hact.2.1, val_mul_nsmul hp, e]
  rw [sum_congr rfl hL, sum_congr rfl hR]
  rw [sum_comm' (t' := J.powerset) (s' := fun I => J.powerset.filter (I ⊆ ·))]
  · refine sum_congr rfl fun I hI => ?_
    refine sum_nbij' (fun K => K \ I) (fun M => I ∪ M) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [mem_filter, mem_powerset] at hK
      show K \ I ∈ (J \ I).powerset
      rw [mem_powerset]
      exact sdiff_subset_sdiff hK.1 (Subset.refl _)
    · intro M hM
      rw [mem_powerset] at hM hI
      show I ∪ M ∈ J.powerset.filter (I ⊆ ·)
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset hI (hM.trans sdiff_subset), subset_union_left⟩
    · intro K hK
      rw [mem_filter] at hK
      show I ∪ K \ I = K
      exact union_sdiff_of_subset hK.2
    · intro M hM
      rw [mem_powerset] at hM
      show (I ∪ M) \ I = M
      exact union_sdiff_cancel_left (disjoint_of_subset_right hM disjoint_sdiff)
    · intro K hK
      rw [mem_filter] at hK
      show _ = ((∏ i ∈ I, η i g) * ∏ i ∈ K \ I, η i h).val •
        act (g * h) (f (J \ (I ∪ K \ I)))
      rw [union_sdiff_of_subset hK.2]
  · intro K I
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h1, h2⟩

theorem boolAct_one [Fact (1 < p)] {act : G → V → V} (hact : IsDistribAction act) {t : ℕ}
    {η : Fin t → G → ZMod p} (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (f : Finset (Fin t) → V) : boolAct act η 1 f = f := by
  classical
  funext J
  have h1 : ∀ i, η i 1 = 0 := fun i => by
    have h := hη i 1 1
    rw [one_mul] at h
    exact left_eq_add.1 h
  simp only [boolAct]
  rw [sum_eq_single (∅ : Finset (Fin t))]
  · simp [hact.1, ZMod.val_one]
  · intro I _ hI
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hI
    rw [prod_eq_zero hi (h1 i), ZMod.val_zero, zero_nsmul]
  · intro h
    exact absurd (empty_mem_powerset J) h

theorem boolAct_add {act : G → V → V} (hact : IsDistribAction act) {t : ℕ}
    (η : Fin t → G → ZMod p) (g : G) (f f' : Finset (Fin t) → V) :
    boolAct act η g (f + f') = boolAct act η g f + boolAct act η g f' := by
  funext J
  simp only [boolAct, Pi.add_apply, hact.2.2, nsmul_add, sum_add_distrib]

theorem isDistribAction_boolAct [Fact (1 < p)] {act : G → V → V} (hact : IsDistribAction act)
    (hp : ∀ v : V, p • v = 0) {t : ℕ} {η : Fin t → G → ZMod p}
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) : IsDistribAction (boolAct act η) := by
  have : NeZero p := ⟨by have := (Fact.out : 1 < p); omega⟩
  exact ⟨boolAct_one hact hη, fun g h f => boolAct_mul hact hp hη g h f,
    fun g f f' => boolAct_add hact η g f f'⟩

end B0199.Moment.Means
