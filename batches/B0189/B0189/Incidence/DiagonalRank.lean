module

public import B0189.Incidence.Image

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] {W D Y : C} {ι : Type} (l : Length C)

theorem diagonal_le (s : Finset ι) (T : W ⟶ W) (f : ι → (W ⟶ D)) (g : ι → (D ⟶ W))
    (h : ∀ i ∈ s, f i ≫ g i = T) (hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≫ g j = 0) :
    (s.card : ℝ) * l.val (image T) ≤ l.val D := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty => simpa using l.nonneg D
  | @insert i s hi ih =>
    let p := factorThruImage (g i)
    have hm : l.val (image T) ≤ l.val (image (g i)) := by
      rw [← h i (Finset.mem_insert_self _ _)]
      have := mono_of_mono_fac (image.preComp_ι (f i) (g i))
      exact l.le_of_mono (image.preComp (f i) (g i))
    have hh : ∀ j ∈ s, f j ≫ p = 0 := by
      intro j hj
      apply (cancel_mono (image.ι (g i))).mp
      rw [Category.assoc, zero_comp, image.fac]
      exact hz j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        (fun e => hi (e ▸ hj))
    let a : ι → (W ⟶ kernel p) :=
      fun j => if hj : j ∈ s then kernel.lift p (f j) (hh j hj) else 0
    let b : ι → (kernel p ⟶ W) := fun j => kernel.ι p ≫ g j
    have he : ∀ j ∈ s, ∀ k, a j ≫ b k = f j ≫ g k := by
      intro j hj k
      simp only [a, dite_eq_left hj, b, ← Category.assoc, kernel.lift_ι]
    have ha := ih a b
      (fun j hj => (he j hj j).trans (h j (Finset.mem_insert_of_mem hj)))
      (fun j hj k hk hjk => (he j hj k).trans
        (hz j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk))
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (add_le_add ha hm).trans_eq (l.val_kernel p).symm

variable {T : W ⟶ W} {f : ι → (W ⟶ D)} {g : ι → (D ⟶ W)}

structure IsDiagonal (T : W ⟶ W) (f : ι → (W ⟶ D)) (g : ι → (D ⟶ W)) : Prop where
  diag : ∀ i, f i ≫ g i = T
  off : ∀ i j, i ≠ j → f i ≫ g j = 0

variable [Fintype ι]

theorem IsDiagonal.bound (h : IsDiagonal T f g) (l : Length C) :
    (Fintype.card ι : ℝ) * l.val (image T) ≤ l.val D :=
  l.diagonal_le Finset.univ T f g (fun i _ => h.diag i) (fun i _ j _ => h.off i j)

theorem IsDiagonal.joint_mono (h : IsDiagonal T f g) (l : Length C)
    (hd : l.val D ≤ (Fintype.card ι : ℝ) * l.val (image T))
    (u : Y ⟶ D) (hu : ∀ i, u ≫ g i = 0) : u = 0 := by
  let a := fun i => f i ≫ cokernel.π u
  let b := fun i => cokernel.desc u (g i) (hu i)
  have he (i j) : a i ≫ b j = f i ≫ g j := by
    rw [show a i = _ from rfl, Category.assoc, cokernel.π_desc]
  have hk : IsDiagonal T a b :=
    ⟨fun i => (he i i).trans (h.diag i), fun i j hij => (he i j).trans (h.off i j hij)⟩
  have := l.iso_of_epi (cokernel.π u) (hd.trans (hk.bound l))
  apply (cancel_mono (cokernel.π u)).mp
  rw [cokernel.condition, zero_comp]

theorem IsDiagonal.joint_epi (h : IsDiagonal T f g) (l : Length C)
    (hd : l.val D ≤ (Fintype.card ι : ℝ) * l.val (image T))
    (u : D ⟶ Y) (hu : ∀ i, f i ≫ u = 0) : u = 0 := by
  let a := fun i => kernel.lift u (f i) (hu i)
  let b := fun i => kernel.ι u ≫ g i
  have he (i j) : a i ≫ b j = f i ≫ g j := by
    rw [show b j = _ from rfl, ← Category.assoc, kernel.lift_ι]
  have hk : IsDiagonal T a b :=
    ⟨fun i => (he i i).trans (h.diag i), fun i j hij => (he i j).trans (h.off i j hij)⟩
  have := l.iso_of_mono (kernel.ι u) (hd.trans (hk.bound l))
  apply (cancel_epi (kernel.ι u)).mp
  rw [kernel.condition, comp_zero]

end B0189.Length
