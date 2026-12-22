module

public import B0010.Graph.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0010

open Finset

theorem sum_choose_mul_pow_le (N d : ℕ) (h : d ≤ N) :
    (∑ j ∈ range (d + 1), N.choose j) * 64 ^ N ≤ 64 ^ d * 65 ^ N := by
  have h65 : (65 : ℕ) ^ N = ∑ m ∈ range (N + 1), 64 ^ (N - m) * N.choose m := by
    rw [show (65 : ℕ) = 1 + 64 by norm_num, add_pow]
    simp only [one_pow, one_mul, Nat.cast_id]
  rw [h65, Finset.mul_sum, Finset.sum_mul]
  calc ∑ j ∈ range (d + 1), N.choose j * 64 ^ N
      ≤ ∑ j ∈ range (d + 1), 64 ^ d * (64 ^ (N - j) * N.choose j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : 64 ^ N ≤ 64 ^ d * 64 ^ (N - j) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        calc N.choose j * 64 ^ N ≤ N.choose j * (64 ^ d * 64 ^ (N - j)) :=
              Nat.mul_le_mul_left _ hp
          _ = 64 ^ d * (64 ^ (N - j) * N.choose j) := by ring
    _ ≤ ∑ m ∈ range (N + 1), 64 ^ d * (64 ^ (N - m) * N.choose m) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega

theorem pow_sixtyfive_le (N : ℕ) : 65 ^ N ≤ 2 ^ (N / 32 + 1) * 64 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 32
    · have hb : 65 ^ N * 64 ^ (32 - N) ≤ 2 * 64 ^ N * 64 ^ (32 - N) := by
        calc 65 ^ N * 64 ^ (32 - N) ≤ 65 ^ N * 65 ^ (32 - N) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
          _ = 65 ^ 32 := by
              rw [← pow_add]
              congr 1
              omega
          _ ≤ 2 * 64 ^ 32 := by norm_num
          _ = 2 * 64 ^ N * 64 ^ (32 - N) := by
              rw [mul_assoc, ← pow_add]
              congr 2
              omega
      have hc := Nat.le_of_mul_le_mul_right hb (by positivity)
      rw [Nat.div_eq_of_lt h]
      simpa using hc
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 32 := ⟨N - 32, by omega⟩
      have hM := ih M (by omega)
      calc 65 ^ (M + 32) = 65 ^ M * 65 ^ 32 := pow_add _ _ _
        _ ≤ (2 ^ (M / 32 + 1) * 64 ^ M) * (2 * 64 ^ 32) := Nat.mul_le_mul hM (by norm_num)
        _ = 2 ^ ((M + 32) / 32 + 1) * 64 ^ (M + 32) := by
          rw [show (M + 32) / 32 + 1 = (M / 32 + 1) + 1 by omega, pow_succ, pow_add]
          ring

theorem sum_choose_le (N d : ℕ) (h : d ≤ N) :
    ∑ j ∈ range (d + 1), N.choose j ≤ 2 ^ (6 * d + N / 32 + 1) := by
  have h3 : (∑ j ∈ range (d + 1), N.choose j) * 64 ^ N ≤
      2 ^ (6 * d + N / 32 + 1) * 64 ^ N := by
    calc (∑ j ∈ range (d + 1), N.choose j) * 64 ^ N ≤ 64 ^ d * 65 ^ N :=
          sum_choose_mul_pow_le N d h
      _ ≤ 64 ^ d * (2 ^ (N / 32 + 1) * 64 ^ N) :=
          Nat.mul_le_mul_left _ (pow_sixtyfive_le N)
      _ = 2 ^ (6 * d + N / 32 + 1) * 64 ^ N := by
          rw [show (64 : ℕ) ^ d = 2 ^ (6 * d) by rw [pow_mul]; norm_num]
          rw [pow_add, pow_add]
          ring
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ n.centralBinom := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hm : (n + 1) * 2 ^ (n + 1) ≤ (n + 1) * (n + 1).centralBinom := by
      rw [h]
      calc (n + 1) * 2 ^ (n + 1) = 2 * (n + 1) * 2 ^ n := by ring
        _ ≤ 2 * (2 * n + 1) * n.centralBinom :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) ih
    exact Nat.le_of_mul_le_mul_left hm (by omega)

theorem two_pow_le_choose_of_le_half {N r : ℕ} (h : 2 * r ≤ N) : 2 ^ r ≤ N.choose r :=
  calc 2 ^ r ≤ r.centralBinom := two_pow_le_centralBinom r
    _ = (2 * r).choose r := Nat.centralBinom_eq_two_mul_choose r
    _ ≤ N.choose r := Nat.choose_le_choose r h

theorem two_pow_le_choose {N r a : ℕ} (hr : r ≤ N) (ha : a ≤ r) (ha' : a ≤ N - r) :
    2 ^ a ≤ N.choose r := by
  by_cases h : 2 * r ≤ N
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) ha) (two_pow_le_choose_of_le_half h)
  · rw [← Nat.choose_symm hr]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) ha')
      (two_pow_le_choose_of_le_half (by omega))

variable {N : ℕ}

theorem finRotate_mk {i : ℕ} (h : i + 1 < N) :
    finRotate N ⟨i, by omega⟩ = ⟨i + 1, h⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact finRotate_of_lt (by omega)

def cycleBoundary (Y : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun u => ¬ (u ∈ Y ↔ finRotate N u ∈ Y)

theorem eq_of_boundary_eq {Y Y' : Finset (Fin N)} (hN : 0 < N)
    (hb : cycleBoundary Y = cycleBoundary Y')
    (h0 : (⟨0, hN⟩ : Fin N) ∈ Y ↔ (⟨0, hN⟩ : Fin N) ∈ Y') : Y = Y' := by
  have key : ∀ i (h : i < N), ((⟨i, h⟩ : Fin N) ∈ Y ↔ (⟨i, h⟩ : Fin N) ∈ Y') := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro h
      have hi : i < N := by omega
      have hr := finRotate_mk (N := N) (i := i) h
      have hm : (⟨i, hi⟩ : Fin N) ∈ cycleBoundary Y ↔ (⟨i, hi⟩ : Fin N) ∈ cycleBoundary Y' := by
        rw [hb]
      simp only [cycleBoundary, Finset.mem_filter, Finset.mem_univ, true_and, hr] at hm
      have hi' := ih hi
      tauto
  ext u
  exact key u.val u.isLt

def EdgeClosed (G : CycleUnion N) (D : Finset (Fin (2 * N))) (X : Finset (Fin N)) : Prop :=
  ∀ u v, Adjacent G D u v → u ∈ X → v ∈ X

theorem edgeSrc_low (v : Fin N) :
    edgeSrc (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * N)) = v := by
  unfold edgeSrc
  split
  next => rfl
  next h => exact absurd v.isLt h

theorem edgeDst_low (G : CycleUnion N) (v : Fin N) :
    edgeDst G ⟨v.val, by have := v.isLt; omega⟩ = finRotate N v := by
  unfold edgeDst
  split
  next => rw [edgeSrc_low]
  next h => exact absurd v.isLt h

theorem edgeSrc_high (w : Fin N) :
    edgeSrc (⟨N + w.val, by have := w.isLt; omega⟩ : Fin (2 * N)) = w := by
  unfold edgeSrc
  split
  next h => exact absurd h (by simp)
  next =>
    ext
    simp

theorem edgeDst_high (G : CycleUnion N) (w : Fin N) :
    edgeDst G ⟨N + w.val, by have := w.isLt; omega⟩ = G.next₂ w := by
  unfold edgeDst
  split
  next h => exact absurd h (by simp)
  next => rw [edgeSrc_high]

theorem boundary_card_le {G : CycleUnion N} {D : Finset (Fin (2 * N))} {X : Finset (Fin N)}
    (hX : EdgeClosed G D X) : (cycleBoundary X).card ≤ D.card := by
  apply Finset.card_le_card_of_injOn
    (fun v : Fin N => (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * N)))
  · intro v hv
    simp only [cycleBoundary, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
    simp only [Finset.mem_coe]
    by_contra hD
    apply hv
    constructor
    · exact hX v (finRotate N v)
        ⟨_, hD, Or.inl ⟨edgeSrc_low v, edgeDst_low G v⟩⟩
    · exact hX (finRotate N v) v
        ⟨_, hD, Or.inr ⟨edgeSrc_low v, edgeDst_low G v⟩⟩
  · intro v _ w _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext h

def permPreimage (σ : Equiv.Perm (Fin N)) (X : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun u => σ u ∈ X

theorem boundary_preimage_card_le {G : CycleUnion N} {D : Finset (Fin (2 * N))}
    {X : Finset (Fin N)} (σ : Equiv.Perm (Fin N))
    (hG : ∀ u, G.next₂ (σ u) = σ (finRotate N u)) (hX : EdgeClosed G D X) :
    (cycleBoundary (permPreimage σ X)).card ≤ D.card := by
  apply Finset.card_le_card_of_injOn
    (fun u : Fin N => (⟨N + (σ u).val, by have := (σ u).isLt; omega⟩ : Fin (2 * N)))
  · intro u hu
    simp only [cycleBoundary, permPreimage, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.mem_coe]
    by_contra hD
    apply hu
    have h1 := edgeSrc_high (N := N) (σ u)
    have h2 := edgeDst_high G (σ u)
    rw [hG] at h2
    constructor
    · exact hX (σ u) (σ (finRotate N u)) ⟨_, hD, Or.inl ⟨h1, h2⟩⟩
    · exact hX (σ (finRotate N u)) (σ u) ⟨_, hD, Or.inr ⟨h1, h2⟩⟩
  · intro u _ w _ h
    simp only [Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact σ.injective (Fin.ext h)

theorem joined_trans {G : CycleUnion N} {D : Finset (Fin (2 * N))} {u v w : Fin N}
    (h : Joined G D u v) (h' : Joined G D v w) : Joined G D u w :=
  Relation.ReflTransGen.trans h h'

noncomputable def componentOf (G : CycleUnion N) (D : Finset (Fin (2 * N))) (v : Fin N) :
    Finset (Fin N) := by
  classical
  exact univ.filter (Joined G D v)

theorem mem_comp {G : CycleUnion N} {D : Finset (Fin (2 * N))} {v u : Fin N} :
    u ∈ componentOf G D v ↔ Joined G D v u := by
  classical
  simp [componentOf]

theorem mem_giantAfter {G : CycleUnion N} {D : Finset (Fin (2 * N))} {v : Fin N} :
    v ∈ giantAfter G D ↔ N < 2 * (componentOf G D v).card := by
  classical
  simp only [giantAfter, componentOf, Finset.mem_filter, Finset.mem_univ, true_and]

theorem comp_subset {G : CycleUnion N} {D : Finset (Fin (2 * N))} {X : Finset (Fin N)}
    (hX : EdgeClosed G D X) {v : Fin N} (hv : v ∈ X) : componentOf G D v ⊆ X := by
  intro u hu
  rw [mem_comp] at hu
  induction hu with
  | refl => exact hv
  | tail _ hbc ih => exact hX _ _ hbc ih

theorem closed_sdiff {G : CycleUnion N} {D : Finset (Fin (2 * N))} {X : Finset (Fin N)}
    (hX : EdgeClosed G D X) (v : Fin N) : EdgeClosed G D (X \ componentOf G D v) := by
  intro a b hab ha
  rw [Finset.mem_sdiff] at ha ⊢
  refine ⟨hX a b hab ha.1, fun hb => ha.2 ?_⟩
  rw [mem_comp] at hb ⊢
  exact Relation.ReflTransGen.tail hb (adjacent_symm hab)

theorem exists_balanced_closed {G : CycleUnion N} {D : Finset (Fin (2 * N))} (hN : 0 < N)
    (hsmall : ∀ v, 2 * (componentOf G D v).card ≤ N) :
    ∃ X, EdgeClosed G D X ∧ N ≤ 4 * X.card ∧ 4 * X.card < 3 * N := by
  classical
  let F := (univ : Finset (Finset (Fin N))).filter fun X => EdgeClosed G D X ∧ N ≤ 4 * X.card
  have huniv : (univ : Finset (Fin N)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ,
      Fintype.card_fin]
    exact ⟨fun _ _ _ _ => Finset.mem_univ _, by omega⟩
  obtain ⟨X, hXF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨_, huniv⟩
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hXF
  obtain ⟨hXc, hX4⟩ := hXF
  have hne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hX4
    omega
  obtain ⟨v, hv⟩ := hne
  have hsub := comp_subset hXc hv
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  have hvc : v ∈ componentOf G D v := mem_comp.mpr Relation.ReflTransGen.refl
  have hpos : 0 < (componentOf G D v).card := Finset.card_pos.mpr ⟨v, hvc⟩
  have hlt : 4 * (X \ componentOf G D v).card < N := by
    by_contra hc
    have hmem : X \ componentOf G D v ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨closed_sdiff hXc v, by omega⟩
    have := hmin _ hmem
    omega
  have := hsmall v
  exact ⟨X, hXc, hX4, by omega⟩

theorem robust_of_large (G : CycleUnion N) (B : ℕ)
    (h : ∀ D : Finset (Fin (2 * N)), D.card ≤ B → ∃ v, N < 2 * (componentOf G D v).card) :
    Robust G B := by
  intro D hD
  obtain ⟨v, hv⟩ := h D hD
  have hcard : (componentOf G D v).card ≤ N := by
    calc (componentOf G D v).card ≤ (univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  have heq : giantAfter G D = componentOf G D v := by
    ext u
    rw [mem_giantAfter, mem_comp]
    constructor
    · intro hu
      by_contra hvu
      have hdisj : Disjoint (componentOf G D u) (componentOf G D v) := by
        rw [Finset.disjoint_left]
        intro w hwu hwv
        rw [mem_comp] at hwu hwv
        exact hvu (joined_trans hwv (joined_symm hwu))
      have hu' := Finset.card_union_of_disjoint hdisj
      have hle : (componentOf G D u ∪ componentOf G D v).card ≤ N := by
        calc (componentOf G D u ∪ componentOf G D v).card ≤ (univ : Finset (Fin N)).card :=
              Finset.card_le_univ _
          _ = N := by simp
      omega
    · intro hvu
      have hc : componentOf G D u = componentOf G D v := by
        ext w
        rw [mem_comp, mem_comp]
        exact ⟨fun h => joined_trans hvu h, fun h => joined_trans (joined_symm hvu) h⟩
      rw [hc]
      exact hv
  refine ⟨?_, ?_⟩
  · rw [heq]
    omega
  · rw [heq]
    refine ⟨⟨v, mem_comp.mpr Relation.ReflTransGen.refl⟩, ?_⟩
    intro u hu w
    rw [mem_comp] at hu
    rw [mem_comp]
    exact ⟨fun h => joined_trans (joined_symm hu) h, fun h => joined_trans hu h⟩

theorem card_perm_maps_le (X Y : Finset (Fin N)) :
    (univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u, u ∈ Y ↔ σ u ∈ X).card ≤
      X.card.factorial * (N - X.card).factorial := by
  classical
  rcases (univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u, u ∈ Y ↔ σ u ∈ X).eq_empty_or_nonempty
    with h | ⟨σ₀, hσ₀⟩
  · rw [h]
    simp
  have h0 : ∀ u, u ∈ Y ↔ σ₀ u ∈ X := (Finset.mem_filter.mp hσ₀).2
  let e₁ : {u // u ∈ Y} ≃ {x // x ∈ X} := σ₀.subtypeEquiv h0
  let e₂ : {u // u ∉ Y} ≃ {x // x ∉ X} := σ₀.subtypeEquiv fun u => not_congr (h0 u)
  let f : {σ : Equiv.Perm (Fin N) // ∀ u, u ∈ Y ↔ σ u ∈ X} →
      ({u // u ∈ Y} ≃ {x // x ∈ X}) × ({u // u ∉ Y} ≃ {x // x ∉ X}) :=
    fun σ => (σ.1.subtypeEquiv σ.2, σ.1.subtypeEquiv fun u => not_congr (σ.2 u))
  have hf : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro u
    by_cases hu : u ∈ Y
    · have := congrArg (fun p => (p.1 ⟨u, hu⟩ : Fin N)) h
      simpa [f] using this
    · have := congrArg (fun p => (p.2 ⟨u, hu⟩ : Fin N)) h
      simpa [f] using this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_equiv e₁, Fintype.card_equiv e₂] at hc
  have hY : Fintype.card {u // u ∈ Y} = X.card := by
    rw [Fintype.card_congr e₁]
    exact Fintype.card_coe X
  have hY' : Fintype.card {u // u ∉ Y} = N - X.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hY]
  rw [hY, hY'] at hc
  rw [← Fintype.card_subtype]
  exact hc

theorem exists_good_perm (hN : 64 ≤ N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ X : Finset (Fin N),
      (cycleBoundary X).card ≤ N / 100 → (cycleBoundary (permPreimage σ X)).card ≤ N / 100 →
        N ≤ 4 * X.card → 4 * X.card < 3 * N → False := by
  classical
  set d := N / 100 with hd
  let Small := (univ : Finset (Finset (Fin N))).filter fun Y => (cycleBoundary Y).card ≤ d
  let Bal := Small.filter fun X => N ≤ 4 * X.card ∧ 4 * X.card < 3 * N
  let Bad := Bal.biUnion fun X => Small.biUnion fun Y =>
    univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u, u ∈ Y ↔ σ u ∈ X
  let Bnd := (univ : Finset (Finset (Fin N))).filter fun B => B.card ≤ d
  have hBnd : Bnd.card ≤ ∑ j ∈ range (d + 1), N.choose j := by
    calc Bnd.card ≤ ((range (d + 1)).biUnion fun j => powersetCard j univ).card := by
          apply Finset.card_le_card
          intro B hB
          simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          exact ⟨B.card, by omega, Finset.subset_univ _, rfl⟩
      _ ≤ ∑ j ∈ range (d + 1), (powersetCard j (univ : Finset (Fin N))).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ range (d + 1), N.choose j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hSmall : Small.card ≤ 2 * Bnd.card := by
    have hN0 : 0 < N := by omega
    calc Small.card ≤ ((univ : Finset Bool) ×ˢ Bnd).card := by
          apply Finset.card_le_card_of_injOn
            (fun Y => (decide ((⟨0, hN0⟩ : Fin N) ∈ Y), cycleBoundary Y))
          · intro Y hY
            simp only [Small, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_ofPred_eq] at hY
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Bnd,
              Finset.mem_filter]
            exact hY
          · intro Y _ Y' _ h
            simp only [Prod.mk.injEq, decide_eq_decide] at h
            exact eq_of_boundary_eq hN0 h.2 h.1
      _ = 2 * Bnd.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hS := sum_choose_le N d (by omega)
  have hsq : Small.card * Small.card < 2 ^ ((N + 3) / 4) := by
    have hs : Small.card ≤ 2 ^ (6 * d + N / 32 + 2) := by
      calc Small.card ≤ 2 * 2 ^ (6 * d + N / 32 + 1) := by omega
        _ = 2 ^ (6 * d + N / 32 + 2) := by ring
    calc Small.card * Small.card ≤ 2 ^ (6 * d + N / 32 + 2) * 2 ^ (6 * d + N / 32 + 2) :=
          Nat.mul_le_mul hs hs
      _ = 2 ^ (2 * (6 * d + N / 32 + 2)) := by ring
      _ < 2 ^ ((N + 3) / 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hterm : ∀ X ∈ Bal, X.card.factorial * (N - X.card).factorial * 2 ^ ((N + 3) / 4) ≤
      N.factorial := by
    intro X hX
    simp only [Bal, Finset.mem_filter] at hX
    have hXN : X.card ≤ N := by
      calc X.card ≤ (univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := by simp
    have hK : 2 ^ ((N + 3) / 4) ≤ N.choose X.card :=
      two_pow_le_choose hXN (by omega) (by omega)
    calc X.card.factorial * (N - X.card).factorial * 2 ^ ((N + 3) / 4)
        ≤ X.card.factorial * (N - X.card).factorial * N.choose X.card :=
          Nat.mul_le_mul_left _ hK
      _ = N.choose X.card * X.card.factorial * (N - X.card).factorial := by ring
      _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hXN
  have hBad : Bad.card < N.factorial := by
    have h1 : Bad.card ≤ ∑ X ∈ Bal, ∑ _Y ∈ Small,
        X.card.factorial * (N - X.card).factorial := by
      calc Bad.card ≤ ∑ X ∈ Bal, (Small.biUnion fun Y =>
            univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u, u ∈ Y ↔ σ u ∈ X).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ X ∈ Bal, ∑ Y ∈ Small,
            (univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u, u ∈ Y ↔ σ u ∈ X).card := by
            apply Finset.sum_le_sum
            intro X _
            exact Finset.card_biUnion_le
        _ ≤ ∑ X ∈ Bal, ∑ _Y ∈ Small, X.card.factorial * (N - X.card).factorial := by
            apply Finset.sum_le_sum
            intro X _
            apply Finset.sum_le_sum
            intro Y _
            exact card_perm_maps_le X Y
    have h2 : (∑ X ∈ Bal, ∑ _Y ∈ Small, X.card.factorial * (N - X.card).factorial) *
        2 ^ ((N + 3) / 4) ≤ Bal.card * Small.card * N.factorial := by
      rw [Finset.sum_mul]
      calc ∑ X ∈ Bal, (∑ _Y ∈ Small, X.card.factorial * (N - X.card).factorial) *
            2 ^ ((N + 3) / 4)
          ≤ ∑ _X ∈ Bal, Small.card * N.factorial := by
            apply Finset.sum_le_sum
            intro X hX
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
            exact Nat.mul_le_mul_left _ (hterm X hX)
        _ = Bal.card * Small.card * N.factorial := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hBal : Bal.card ≤ Small.card := Finset.card_filter_le _ _
    have h3 : Bal.card * Small.card * N.factorial < 2 ^ ((N + 3) / 4) * N.factorial := by
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.factorial_pos N)
      calc Bal.card * Small.card ≤ Small.card * Small.card := Nat.mul_le_mul_right _ hBal
        _ < 2 ^ ((N + 3) / 4) := hsq
    have h4 : (∑ X ∈ Bal, ∑ _Y ∈ Small, X.card.factorial * (N - X.card).factorial) *
        2 ^ ((N + 3) / 4) < N.factorial * 2 ^ ((N + 3) / 4) := by
      rw [mul_comm N.factorial]
      exact lt_of_le_of_lt h2 h3
    exact lt_of_le_of_lt h1 (Nat.lt_of_mul_lt_mul_right h4)
  have hex : ∃ σ : Equiv.Perm (Fin N), σ ∉ Bad := by
    by_contra hc
    push Not at hc
    have hle : (univ : Finset (Equiv.Perm (Fin N))).card ≤ Bad.card :=
      Finset.card_le_card fun σ _ => hc σ
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hle
    omega
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨σ, fun X hX hY h1 h2 => hσ ?_⟩
  have hXB : X ∈ Bal := by
    simp only [Bal, Small, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hX, h1, h2⟩
  have hYS : permPreimage σ X ∈ Small := by
    simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hY
  have hmap : ∀ u, u ∈ permPreimage σ X ↔ σ u ∈ X := by
    intro u
    simp [permPreimage]
  exact Finset.mem_biUnion.mpr ⟨X, hXB, Finset.mem_biUnion.mpr
    ⟨_, hYS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap⟩⟩⟩

theorem exists_robust (hN : 64 ≤ N) : ∃ G : CycleUnion N, Robust G (N / 100) := by
  obtain ⟨σ, hσ⟩ := exists_good_perm hN
  let G : CycleUnion N :=
    { next₂ := σ * finRotate N * σ⁻¹
      cyc₂ := by
        refine ⟨(isCycle_finRotate_of_le (by omega)).conj, ?_⟩
        rw [Equiv.Perm.support_conj, support_finRotate_of_le (by omega)]
        exact Finset.map_univ_equiv σ }
  have hG : ∀ u, G.next₂ (σ u) = σ (finRotate N u) := by
    intro u
    simp [G, Equiv.Perm.mul_apply]
  refine ⟨G, robust_of_large G _ fun D hD => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨X, hXc, h1, h2⟩ := exists_balanced_closed (G := G) (D := D) (by omega) hc
  exact hσ X (le_trans (boundary_card_le hXc) hD)
    (le_trans (boundary_preimage_card_le σ hG hXc) hD) h1 h2

end B0010
