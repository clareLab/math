module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0151

variable {G : Type*} [Group G]

def conjugate (x g : G) : G := g⁻¹ * x * g

theorem conjugate_mul (x g h : G) : conjugate x (g * h) = conjugate (conjugate x g) h := by
  simp only [conjugate, mul_inv_rev, mul_assoc]

theorem conjugate_one (x : G) : conjugate x 1 = x := by
  simp [conjugate]

theorem one_conjugate (g : G) : conjugate 1 g = 1 := by
  simp [conjugate]

theorem conjugate_mul_left (x y g : G) :
    conjugate (x * y) g = conjugate x g * conjugate y g := by
  simp only [conjugate, mul_assoc, mul_inv_cancel_left]

theorem conjugate_inv (x g : G) : conjugate x⁻¹ g = (conjugate x g)⁻¹ := by
  simp only [conjugate, mul_inv_rev, inv_inv, mul_assoc]

theorem conjugate_conjugate_inv (x g : G) : conjugate (conjugate x g) g⁻¹ = x := by
  simp [conjugate, mul_assoc]

theorem conjugate_inv_conjugate (x g : G) : conjugate (conjugate x g⁻¹) g = x := by
  simp [conjugate, mul_assoc]

theorem conjugate_eq_self {x g : G} (h : Commute x g) : conjugate x g = x := by
  rw [conjugate, mul_assoc, h.eq, ← mul_assoc, inv_mul_cancel, one_mul]

theorem conjugate_comm {x g h : G} (hgh : Commute g h) :
    conjugate (conjugate x g) h = conjugate (conjugate x h) g := by
  rw [← conjugate_mul, hgh.eq, conjugate_mul]

theorem commute_conjugate {x y : G} (h : Commute x y) (g : G) :
    Commute (conjugate x g) (conjugate y g) := by
  show conjugate x g * conjugate y g = conjugate y g * conjugate x g
  rw [← conjugate_mul_left, h.eq, conjugate_mul_left]

theorem commute_conjugate_iff {x y g : G} :
    Commute (conjugate x g) (conjugate y g) ↔ Commute x y := by
  refine ⟨fun h => ?_, fun h => commute_conjugate h g⟩
  have := commute_conjugate h g⁻¹
  rwa [conjugate_conjugate_inv, conjugate_conjugate_inv] at this

theorem commute_of_mem_closure {s : Set G} (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y) {x y : G}
    (hx : x ∈ Subgroup.closure s) (hy : y ∈ Subgroup.closure s) : Commute x y := by
  induction hx using Subgroup.closure_induction with
  | mem x hx' =>
    induction hy using Subgroup.closure_induction with
    | mem y hy' => exact hs x hx' y hy'
    | one => exact Commute.one_right x
    | mul y z _ _ h1 h2 => exact h1.mul_right h2
    | inv y _ h => exact h.inv_right
  | one => exact Commute.one_left y
  | mul x z _ _ h1 h2 => exact h1.mul_left h2
  | inv x _ h => exact h.inv_left

theorem conjugate_mem_closure {s : Set G} {g : G}
    (hs : ∀ u ∈ s, conjugate u g ∈ Subgroup.closure s) {u : G} (hu : u ∈ Subgroup.closure s) :
    conjugate u g ∈ Subgroup.closure s := by
  induction hu using Subgroup.closure_induction with
  | mem u hu' => exact hs u hu'
  | one => rw [one_conjugate]; exact one_mem _
  | mul u v _ _ h1 h2 => rw [conjugate_mul_left]; exact mul_mem h1 h2
  | inv u _ h => rw [conjugate_inv]; exact inv_mem h

def zpowProd {K : ℕ} (a : Fin K → G) (v : Fin K → ℤ) : G :=
  ((List.finRange K).map fun n => a n ^ v n).prod

section Products

variable {K : ℕ} {a : Fin K → G}

theorem list_prod_map_zpow_add (ha : ∀ i j, Commute (a i) (a j)) (v w : Fin K → ℤ)
    (l : List (Fin K)) :
    (l.map fun n => a n ^ (v n + w n)).prod =
      (l.map fun n => a n ^ v n).prod * (l.map fun n => a n ^ w n).prod := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, zpow_add]
    have hc : Commute (a n ^ w n) (l.map fun n => a n ^ v n).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hy
        exact (ha n m).zpow_zpow _ _
    exact hc.mul_mul_mul_comm _ _

theorem list_prod_map_zpow_update_zero (m : Fin K) (k : ℤ) (l : List (Fin K))
    (hl : l.Nodup) :
    (l.map fun n => a n ^ Function.update (0 : Fin K → ℤ) m k n).prod =
      if m ∈ l then a m ^ k else 1 := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases hnm : n = m
    · subst hnm
      simp [hl.1]
    · have hmn : m ≠ n := fun h => hnm h.symm
      simp [Function.update_of_ne hnm, hmn]

theorem zpowProd_add (ha : ∀ i j, Commute (a i) (a j)) (v w : Fin K → ℤ) :
    zpowProd a (v + w) = zpowProd a v * zpowProd a w :=
  list_prod_map_zpow_add ha v w _

theorem zpowProd_zero : zpowProd a 0 = 1 := by
  simp [zpowProd]

theorem zpowProd_update_zero (m : Fin K) (k : ℤ) :
    zpowProd a (Function.update (0 : Fin K → ℤ) m k) = a m ^ k := by
  rw [zpowProd, list_prod_map_zpow_update_zero m k _ (List.nodup_finRange K)]
  simp

theorem zpowProd_add_update (ha : ∀ i j, Commute (a i) (a j)) (v : Fin K → ℤ) (m : Fin K)
    (k : ℤ) : zpowProd a (v + Function.update (0 : Fin K → ℤ) m k) = zpowProd a v * a m ^ k := by
  rw [zpowProd_add ha, zpowProd_update_zero]

theorem zpowProd_update (ha : ∀ i j, Commute (a i) (a j)) (v : Fin K → ℤ) (m : Fin K)
    (k : ℤ) :
    zpowProd a (Function.update v m k) = zpowProd a (Function.update v m 0) * a m ^ k := by
  rw [← zpowProd_add_update ha]
  congr 1
  funext n
  by_cases hnm : n = m
  · subst hnm
    simp
  · simp [Function.update_of_ne hnm]

theorem zpowProd_neg (ha : ∀ i j, Commute (a i) (a j)) (v : Fin K → ℤ) :
    zpowProd a (-v) = (zpowProd a v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← zpowProd_add ha, neg_add_cancel, zpowProd_zero]

theorem commute_zpowProd {g : G} (h : ∀ n, Commute (a n) g) (v : Fin K → ℤ) :
    Commute (zpowProd a v) g :=
  Commute.list_prod_left _ _ fun y hy => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hy
    exact (h n).zpow_left _

end Products

section Relation

variable {X : Set G}

theorem commute_conjugate_inv_of {g : G} (h : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x g) y) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x g⁻¹) y := by
  intro x hx y hy
  have := commute_conjugate (h y hy x hx) g⁻¹
  rw [conjugate_conjugate_inv] at this
  exact this.symm

theorem commute_conjugate_mul_of_relation {a b g : G} (hga : Commute g a) (hgb : Commute g b)
    (hrel : ∀ x ∈ X, conjugate x b = conjugate x a * x⁻¹)
    (h0 : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x g) y)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a⁻¹)) y) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a)) y := by
  intro x hx y hy
  have hBD := h0 x hx y hy
  have hBC : Commute (conjugate x g) (conjugate y a) := by
    have := commute_conjugate (h1 x hx y hy) a
    rwa [← conjugate_mul, inv_mul_cancel_right] at this
  have hAC : Commute (conjugate x (g * a)) (conjugate y a) := by
    have := commute_conjugate hBD a
    rwa [← conjugate_mul] at this
  have hkey : Commute (conjugate x (g * a) * (conjugate x g)⁻¹) (conjugate y a * y⁻¹) := by
    have := commute_conjugate hBD b
    rwa [← conjugate_mul, hgb.eq, conjugate_mul, hrel x hx, conjugate_mul_left, conjugate_inv,
      ← conjugate_mul, ← hga.eq, hrel y hy] at this
  have hBW : Commute (conjugate x g) (conjugate y a * y⁻¹) := hBC.mul_right hBD.inv_right
  have hAW : Commute (conjugate x (g * a)) (conjugate y a * y⁻¹) := by
    have := hkey.mul_left hBW
    rwa [inv_mul_cancel_right] at this
  have hAD : Commute (conjugate x (g * a)) y⁻¹ := by
    have := hAC.inv_right.mul_right hAW
    rwa [inv_mul_cancel_left] at this
  simpa using hAD.inv_right

theorem commute_conjugate_mul_inv_of_relation {a b g : G} (hga : Commute g a)
    (hgb : Commute g b) (hrel : ∀ x ∈ X, conjugate x b = conjugate x a * x⁻¹)
    (h0 : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x g) y)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a)) y) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a⁻¹)) y := by
  have h1' : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g⁻¹ * a⁻¹)) y := by
    have := commute_conjugate_inv_of h1
    rwa [mul_inv_rev, ← hga.inv_inv.eq] at this
  have h2 := commute_conjugate_mul_of_relation hga.inv_left hgb.inv_left hrel
    (commute_conjugate_inv_of h0) h1'
  have := commute_conjugate_inv_of h2
  rwa [mul_inv_rev, inv_inv, ← hga.inv_right.eq] at this

theorem commute_conjugate_mul_zpow_of_relation {a b g : G} (hab : Commute a b)
    (hga : Commute g a) (hgb : Commute g b) (hrel : ∀ x ∈ X, conjugate x b = conjugate x a * x⁻¹)
    (h0 : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (0 : ℤ))) y)
    (hp : ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (1 : ℤ))) y) (k : ℤ) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ k)) y := by
  have hc : ∀ j : ℤ, Commute (g * a ^ j) a ∧ Commute (g * a ^ j) b := fun j =>
    ⟨hga.mul_left ((Commute.refl a).zpow_left j), hgb.mul_left (hab.zpow_left j)⟩
  have hup : ∀ j : ℤ, (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (j - 1))) y) →
      (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ j)) y) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (j + 1))) y := by
    intro j h1 h2
    have e1 : g * a ^ (j - 1) = g * a ^ j * a⁻¹ := by rw [mul_assoc, ← zpow_sub_one]
    have e2 : g * a ^ (j + 1) = g * a ^ j * a := by rw [mul_assoc, ← zpow_add_one]
    rw [e1] at h1
    rw [e2]
    exact commute_conjugate_mul_of_relation (hc j).1 (hc j).2 hrel h2 h1
  have hdown : ∀ j : ℤ, (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ j)) y) →
      (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (j + 1))) y) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (j - 1))) y := by
    intro j h1 h2
    have e1 : g * a ^ (j - 1) = g * a ^ j * a⁻¹ := by rw [mul_assoc, ← zpow_sub_one]
    have e2 : g * a ^ (j + 1) = g * a ^ j * a := by rw [mul_assoc, ← zpow_add_one]
    rw [e2] at h2
    rw [e1]
    exact commute_conjugate_mul_inv_of_relation (hc j).1 (hc j).2 hrel h1 h2
  have hnat : ∀ n : ℕ, (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (n : ℤ))) y) ∧
      (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ ((n : ℤ) + 1))) y) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using hp⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := hup ((n : ℤ) + 1) (by simpa using ih.1) ih.2
      exact_mod_cast this
  have hneg : ∀ n : ℕ, (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (-(n : ℤ)))) y) ∧
      (∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (g * a ^ (-(n : ℤ) + 1))) y) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using hp⟩
    | succ n ih =>
      have := hdown (-(n : ℤ)) ih.1 ih.2
      refine ⟨by rwa [show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega] at this, ?_⟩
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega]
      exact ih.1
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact (hnat n).1
  · exact (hneg n).1

theorem commute_conjugate_zpowProd_of_relation {K : ℕ} {a b : Fin K → G}
    (haa : ∀ i j, Commute (a i) (a j)) (hab : ∀ i j, Commute (a i) (b j))
    (hrel : ∀ x ∈ X, ∀ n, conjugate x (b n) = conjugate x (a n) * x⁻¹)
    (hbox : ∀ ε : Fin K → ℤ, (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (zpowProd a ε)) y) (v : Fin K → ℤ) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (zpowProd a v)) y := by
  have key : ∀ s : Finset (Fin K), ∀ v : Fin K → ℤ, (∀ n ∉ s, 0 ≤ v n ∧ v n ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (zpowProd a v)) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun v hv => hbox v fun n => hv n (by simp)
    | insert m s _ ih =>
      intro v hv
      have hj : ∀ j : ℤ, 0 ≤ j ∧ j ≤ 1 → ∀ x ∈ X, ∀ y ∈ X,
          Commute (conjugate x (zpowProd a (Function.update v m 0) * a m ^ j)) y := by
        intro j hj
        rw [← zpowProd_update haa]
        refine ih _ fun n hn => ?_
        by_cases hnm : n = m
        · subst hnm
          simpa using hj
        · rw [Function.update_of_ne hnm]
          exact hv n (by simp [hnm, hn])
      have hg : ∀ i, Commute (a i) (zpowProd a (Function.update v m 0)) := fun i =>
        (commute_zpowProd (fun n => haa n i) _).symm
      have hgb : Commute (zpowProd a (Function.update v m 0)) (b m) :=
        commute_zpowProd (fun n => hab n m) _
      have := commute_conjugate_mul_zpow_of_relation (hab m m) (hg m).symm hgb
        (fun x hx => hrel x hx m) (hj 0 (by norm_num))
        (hj 1 (by norm_num)) (v m)
      rwa [← zpowProd_update haa, Function.update_eq_self] at this
  exact key Finset.univ v fun n hn => absurd (Finset.mem_univ n) hn

theorem exists_zpowProd_of_mem_closure {K : ℕ} {a b : Fin K → G}
    (haa : ∀ i j, Commute (a i) (a j)) (hab : ∀ i j, Commute (a i) (b j))
    (hbb : ∀ i j, Commute (b i) (b j)) {g : G}
    (hg : g ∈ Subgroup.closure (Set.range a ∪ Set.range b)) :
    ∃ v w : Fin K → ℤ, g = zpowProd a v * zpowProd b w := by
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, 0, by rw [zpowProd_zero, zpowProd_zero, mul_one]⟩
  | mul_right x _ y hy ih =>
    obtain ⟨v, w, rfl⟩ := ih
    rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨v + Function.update (0 : Fin K → ℤ) n 1, w, ?_⟩
      rw [zpowProd_add_update haa, zpow_one, mul_assoc, mul_assoc,
        (commute_zpowProd (fun m => (hab n m).symm) w).eq]
    · refine ⟨v, w + Function.update (0 : Fin K → ℤ) n 1, ?_⟩
      rw [zpowProd_add_update hbb, zpow_one, mul_assoc]
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨v, w, rfl⟩ := ih
    rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨v + Function.update (0 : Fin K → ℤ) n (-1), w, ?_⟩
      rw [zpowProd_add_update haa, zpow_neg_one, mul_assoc, mul_assoc,
        (commute_zpowProd (fun m => (hab n m).symm.inv_right) w).eq]
    · refine ⟨v, w + Function.update (0 : Fin K → ℤ) n (-1), ?_⟩
      rw [zpowProd_add_update hbb, zpow_neg_one, mul_assoc]

theorem commute_conjugate_of_mem_closure {K : ℕ} {a b : Fin K → G}
    (haa : ∀ i j, Commute (a i) (a j)) (hab : ∀ i j, Commute (a i) (b j))
    (hbb : ∀ i j, Commute (b i) (b j))
    (hrel : ∀ x ∈ X, ∀ n, conjugate x (b n) = conjugate x (a n) * x⁻¹)
    (hbox : ∀ ε : Fin K → ℤ, (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (conjugate x (zpowProd a ε)) y)
    {x y g h : G} (hx : x ∈ X) (hy : y ∈ X)
    (hg : g ∈ Subgroup.closure (Set.range a ∪ Set.range b))
    (hh : h ∈ Subgroup.closure (Set.range a ∪ Set.range b)) :
    Commute (conjugate x g) (conjugate y h) := by
  have hP := commute_conjugate_zpowProd_of_relation haa hab hrel hbox
  let s : Set G := {u | ∃ z ∈ X, ∃ v, u = conjugate z (zpowProd a v)}
  have hs : ∀ u ∈ s, ∀ u' ∈ s, Commute u u' := by
    rintro _ ⟨z, hz, v, rfl⟩ _ ⟨z', hz', v', rfl⟩
    rw [← commute_conjugate_iff (g := (zpowProd a v')⁻¹), conjugate_conjugate_inv,
      ← conjugate_mul, ← zpowProd_neg haa, ← zpowProd_add haa]
    exact hP (v + -v') z hz z' hz'
  have hb : ∀ n, ∀ u ∈ Subgroup.closure s, conjugate u (b n) ∈ Subgroup.closure s := by
    intro n u hu
    refine conjugate_mem_closure (fun u hu => ?_) hu
    obtain ⟨z, hz, v, rfl⟩ := hu
    rw [conjugate_comm (commute_zpowProd (fun m => hab m n) v), hrel z hz n,
      conjugate_mul_left, conjugate_inv, ← conjugate_mul,
      ← (commute_zpowProd (fun m => haa m n) v).eq, ← zpow_one (a n),
      ← zpowProd_add_update haa]
    exact mul_mem (Subgroup.subset_closure ⟨z, hz, _, rfl⟩)
      (inv_mem (Subgroup.subset_closure ⟨z, hz, v, rfl⟩))
  have hbl : ∀ (w : Fin K → ℤ), (∀ n, 0 ≤ w n) → ∀ l : List (Fin K), ∀ u ∈ Subgroup.closure s,
      conjugate u ((l.map fun n => b n ^ w n).prod) ∈ Subgroup.closure s := by
    intro w hw l
    induction l with
    | nil => intro u hu; simpa [conjugate_one] using hu
    | cons n l ih =>
      intro u hu
      rw [List.map_cons, List.prod_cons, conjugate_mul]
      refine ih _ ?_
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hw n)
      rw [hk, zpow_natCast]
      clear hk
      induction k with
      | zero => simpa [conjugate_one] using hu
      | succ k ihk => rw [pow_succ, conjugate_mul]; exact hb n _ ihk
  obtain ⟨v, w, rfl⟩ := exists_zpowProd_of_mem_closure haa hab hbb hg
  obtain ⟨v', w', rfl⟩ := exists_zpowProd_of_mem_closure haa hab hbb hh
  let c : Fin K → ℤ := fun n => |w n| + |w' n|
  have hmem : ∀ z ∈ X, ∀ v w : Fin K → ℤ, (∀ n, 0 ≤ w n + c n) →
      conjugate (conjugate z (zpowProd a v * zpowProd b w)) (zpowProd b c) ∈
        Subgroup.closure s := by
    intro z hz v w hw
    rw [← conjugate_mul, mul_assoc, ← zpowProd_add hbb, conjugate_mul]
    exact hbl _ hw _ _ (Subgroup.subset_closure ⟨z, hz, v, rfl⟩)
  rw [← commute_conjugate_iff (g := zpowProd b c)]
  refine commute_of_mem_closure hs (hmem x hx v w fun n => ?_) (hmem y hy v' w' fun n => ?_)
  · have := neg_abs_le (w n)
    have := abs_nonneg (w' n)
    show 0 ≤ w n + (|w n| + |w' n|)
    linarith
  · have := neg_abs_le (w' n)
    have := abs_nonneg (w n)
    show 0 ≤ w' n + (|w n| + |w' n|)
    linarith

end Relation

end B0151
