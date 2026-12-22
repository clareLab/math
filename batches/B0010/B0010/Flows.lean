module

public import B0010.FlowVars.Defs
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace B0010.Flows

open B0010

variable {N : ℕ}

theorem divergence_add {R : Type*} [AddCommGroup R] (G : CycleUnion N)
    (x y : Fin (2 * N) → R) (v : Fin N) :
    divergence G (x + y) v = divergence G x v + divergence G y v := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> abel

theorem divergence_zero {R : Type*} [AddCommGroup R] (G : CycleUnion N) (v : Fin N) :
    divergence G (0 : Fin (2 * N) → R) v = 0 := by
  unfold divergence
  simp

theorem divergence_neg {R : Type*} [AddCommGroup R] (G : CycleUnion N)
    (x : Fin (2 * N) → R) (v : Fin N) :
    divergence G (-x) v = -divergence G x v := by
  have h := divergence_add G x (-x) v
  rw [add_neg_cancel, divergence_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem divergence_sub {R : Type*} [AddCommGroup R] (G : CycleUnion N)
    (x y : Fin (2 * N) → R) (v : Fin N) :
    divergence G (x - y) v = divergence G x v - divergence G y v := by
  rw [sub_eq_add_neg, divergence_add, divergence_neg, ← sub_eq_add_neg]

theorem divergence_smul {S R : Type*} [Ring S] [AddCommGroup R] [Module S R]
    (G : CycleUnion N) (c : S) (x : Fin (2 * N) → R) (v : Fin N) :
    divergence G (c • x) v = c • divergence G x v := by
  unfold divergence
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply]
  split_ifs <;> simp

theorem divergence_single {R : Type*} [Ring R] (G : CycleUnion N) (e : Fin (2 * N)) (v : Fin N) :
    divergence G (Pi.single e (1 : R)) v =
      (if v = edgeSrc e then 1 else 0) - (if v = edgeDst G e then 1 else 0) := by
  unfold divergence
  rw [Finset.sum_sub_distrib, Finset.sum_eq_single e, Finset.sum_eq_single e]
  · simp only [Pi.single_eq_same]
    congr 1 <;> exact if_congr eq_comm rfl rfl
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem joined_mono {G : CycleUnion N} {E E' : Finset (Fin (2 * N))} (hE : E ⊆ E')
    {u w : Fin N} (h : Joined G E' u w) : Joined G E u w := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, he, hab⟩ := hadj
    exact ih.tail ⟨e, fun h => he (hE h), hab⟩

theorem exists_pathFlow {R : Type*} [Ring R] {G : CycleUnion N} {E : Finset (Fin (2 * N))}
    {u w : Fin N} (h : Joined G E u w) :
    ∃ f : Fin (2 * N) → R, (∀ e ∈ E, f e = 0) ∧
      ∀ v, divergence G f v = (if v = u then 1 else 0) - (if v = w then 1 else 0) := by
  induction h with
  | refl =>
    refine ⟨0, fun _ _ => rfl, fun v => ?_⟩
    rw [divergence_zero, sub_self]
  | @tail b c _ hadj ih =>
    obtain ⟨f, hf0, hfd⟩ := ih
    obtain ⟨e, he, hd | hd⟩ := hadj
    · refine ⟨f + Pi.single e 1, ?_, ?_⟩
      · intro e' he'
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp [hf0 e' he', hne]
      · intro v
        rw [divergence_add, hfd, divergence_single, hd.1, hd.2]
        abel
    · refine ⟨f - Pi.single e 1, ?_, ?_⟩
      · intro e' he'
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp [hf0 e' he', hne]
      · intro v
        rw [divergence_sub, hfd, divergence_single, hd.1, hd.2]
        abel

theorem giantAfter_anti {G : CycleUnion N} {E E' : Finset (Fin (2 * N))} (hE : E ⊆ E') :
    giantAfter G E' ⊆ giantAfter G E := by
  intro v hv
  simp only [giantAfter, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine lt_of_lt_of_le hv (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact joined_mono hE hw

theorem joined_of_mem {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {E : Finset (Fin (2 * N))}
    (hE : E.card ≤ B) {u w : Fin N} (hu : u ∈ giantAfter G E) (hw : w ∈ giantAfter G E) :
    Joined G E u w :=
  ((hG E hE).2.2 u hu w).1 hw

theorem giant_nonempty {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {E : Finset (Fin (2 * N))}
    (hE : E.card ≤ B) : (giantAfter G E).Nonempty := by
  have h := (hG E hE).1
  exact Finset.card_pos.mp (by omega)

theorem joined_empty_zero (G : CycleUnion N) (m : ℕ) (hm : m < N) :
    Joined G ∅ ⟨0, G.pos⟩ ⟨m, hm⟩ := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    refine .tail (ih (by omega)) ⟨⟨m, by omega⟩, Finset.notMem_empty _, Or.inl ⟨?_, ?_⟩⟩
    · simp [edgeSrc, show m < N by omega]
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := G.pos; omega⟩
      have hs : edgeSrc (⟨m, by omega⟩ : Fin (2 * (n + 1))) = ⟨m, by omega⟩ := by
        simp [edgeSrc, show m < n + 1 by omega]
      simp only [edgeDst, show m < n + 1 by omega, ite_true, hs]
      apply Fin.ext
      rw [coe_finRotate_of_ne_last]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega

theorem joined_empty (G : CycleUnion N) (u w : Fin N) : Joined G ∅ u w :=
  (joined_symm (joined_empty_zero G u.val u.isLt)).trans (joined_empty_zero G w.val w.isLt)

theorem mem_giantAfter_empty (G : CycleUnion N) (v : Fin N) : v ∈ giantAfter G ∅ := by
  simp only [giantAfter, Finset.mem_filter, Finset.mem_univ, true_and]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 (Finset.card_le_card (s := Finset.univ) ?_))
  · rw [Finset.card_univ, Fintype.card_fin]
    have := G.pos
    omega
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact joined_empty G v w

variable {t : ℕ}

theorem card_readEdges_le (D : Finset (FlowVar t N)) (i : Fin t) (j : Fin N) :
    (readEdges D i j).card ≤ D.card := by
  have hinj : Function.Injective (FlowVar.edge (t := t) i j) :=
    fun a b h => (FlowVar.edge.inj h).2.2
  rw [← Finset.card_image_of_injective _ hinj]
  refine Finset.card_le_card ?_
  intro x hx
  simp only [readEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact he

theorem readEdges_mono {D D' : Finset (FlowVar t N)} (h : D ⊆ D') (i : Fin t) (j : Fin N) :
    readEdges D i j ⊆ readEdges D' i j := by
  intro e he
  simp only [readEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact h he

theorem readEdges_empty (i : Fin t) (j : Fin N) :
    readEdges (∅ : Finset (FlowVar t N)) i j = ∅ := by
  simp [readEdges]

def circulations (G : CycleUnion N) (p : ℕ) (E : Finset (Fin (2 * N))) :
    Submodule (ZMod p) (Fin (2 * N) → ZMod p) where
  carrier := {f | (∀ v, divergence G f v = 0) ∧ ∀ e ∈ E, f e = 0}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun v => ?_, fun e he => ?_⟩
    · rw [divergence_add, hf, hg, add_zero]
    · simp [hf' e he, hg' e he]
  zero_mem' := ⟨fun v => divergence_zero G v, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun v => ?_, fun e he => ?_⟩
    · rw [divergence_smul, hf, smul_zero]
    · simp [hf' e he]

theorem mem_circulations {G : CycleUnion N} {p : ℕ} {E : Finset (Fin (2 * N))}
    {f : Fin (2 * N) → ZMod p} :
    f ∈ circulations G p E ↔ (∀ v, divergence G f v = 0) ∧ ∀ e ∈ E, f e = 0 :=
  Iff.rfl

theorem card_circulations (G : CycleUnion N) (p : ℕ) [NeZero p] [Fact p.Prime]
    (E : Finset (Fin (2 * N))) [Fintype (circulations G p E)] :
    ∃ m : ℕ, Fintype.card (circulations G p E) = p ^ m :=
  ⟨_, by rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]⟩

end B0010.Flows
