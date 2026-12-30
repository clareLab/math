module

public import B0192.Propositions
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace B0192.PermutationEquations

universe u

variable {A B X : Type u} [Group A] [Group B]

abbrev Edges (A : Type u) := Finset (ℕ × A × ℕ)

def Inside (V : Finset ℕ) (E : Edges A) : Prop :=
  ∀ e ∈ E, e.1 ∈ V ∧ e.2.2 ∈ V

def Solution (E : Edges A) (σ : A →* Equiv.Perm X) (x : ℕ → X) : Prop :=
  ∀ e ∈ E, σ e.2.1 (x e.1) = x e.2.2

def Rigid (V : Finset ℕ) (E : Edges A) (F : Edges B) : Prop :=
  ∀ (X : Type u) (σ : A →* Equiv.Perm X) (τ : B →* Equiv.Perm X) (x : ℕ → X),
    Solution E σ x → Solution F τ x → ∀ i ∈ V,
      (∀ j ∈ V, x i = x j) ∧ (∀ a, σ a (x i) = x i) ∧ ∀ b, τ b (x i) = x i

theorem Rigid.symm {V : Finset ℕ} {E : Edges A} {F : Edges B} (h : Rigid V E F) :
    Rigid V F E := by
  intro X τ σ x hf he i hi
  obtain ⟨hc, ha, hb⟩ := h X σ τ x he hf i hi
  exact ⟨hc, hb, ha⟩

def translation (A : Type u) [Group A] (Y : Type u) : A →* Equiv.Perm (A → Y) where
  toFun a :=
    { toFun := fun f g => f (g * a)
      invFun := fun f g => f (g * a⁻¹)
      left_inv := by intro f; funext g; simp
      right_inv := by intro f; funext g; simp }
  map_one' := by
    apply Equiv.ext
    intro f
    funext g
    change f (g * 1) = f g
    rw [mul_one]
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro f
    funext g
    change f (g * (a * b)) = f (g * a * b)
    rw [mul_assoc]

theorem Rigid.generates {V : Finset ℕ} {E : Edges A} {F : Edges B} (h : Rigid V E F)
    (hv : V.Nonempty) :
    ∃ s : Finset A, Subgroup.closure (s : Set A) = ⊤ ∧ s.card ≤ E.card := by
  classical
  let s := E.image fun e => e.2.1
  let H := Subgroup.closure (s : Set A)
  let p : A → ULift.{u} Prop := fun a => ⟨a ∈ H⟩
  let σ := translation A (ULift.{u} Prop)
  have he : Solution E σ (fun _ => p) := by
    intro e he
    have hm : e.2.1 ∈ H := Subgroup.subset_closure (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    funext g
    change ULift.up (g * e.2.1 ∈ H) = ULift.up (g ∈ H)
    have hh : g * e.2.1 ∈ H ↔ g ∈ H := by
      refine ⟨fun h' => ?_, fun h' => H.mul_mem h' hm⟩
      simpa only [mul_inv_cancel_right] using H.mul_mem h' (H.inv_mem hm)
    exact congrArg ULift.up (propext hh)
  obtain ⟨i, hi⟩ := hv
  refine ⟨s, top_unique ?_, Finset.card_image_le⟩
  intro a _
  have ha := (h _ σ 1 (fun _ => p) he (fun _ _ => rfl) i hi).2.1 a
  have hh : (1 * a ∈ H) = (1 ∈ H) := congrArg ULift.down (congrFun ha 1)
  rw [one_mul] at hh
  exact Eq.mpr hh H.one_mem

def Identified (E : Edges A) (i j : ℕ) : Prop :=
  ∀ (X : Type u) (σ : A →* Equiv.Perm X) (x : ℕ → X), Solution E σ x → x i = x j

theorem exists_separating_solution (V : Finset ℕ) (E : Edges A)
    (h : ∀ i ∈ V, ∀ j ∈ V, Identified E i j → i = j) :
    ∃ (X : Type u) (σ : A →* Equiv.Perm X) (x : ℕ → X), Solution E σ x ∧
      Set.InjOn x (V : Set ℕ) := by
  classical
  let R (i : ℕ) (g : A) (j : ℕ) := j ∈ V ∧
    ∀ (X : Type u) (σ : A →* Equiv.Perm X) (x : ℕ → X), Solution E σ x → σ g (x i) = x j
  let c (s : Set ℕ) := if hs : s.Nonempty then hs.choose else 0
  let f (i : ℕ) (g : A) := c {j | R i g j}
  let x (i : ℕ) (g : A) : ULift.{u} ℕ := ⟨f i g⟩
  have he : Solution E (translation A (ULift.{u} ℕ)) x := by
    intro e he
    funext g
    change ULift.up (f e.1 (g * e.2.1)) = ULift.up (f e.2.2 g)
    apply congrArg ULift.up
    change c {j | R e.1 (g * e.2.1) j} = c {j | R e.2.2 g j}
    apply congrArg c
    ext j
    simp only [Set.mem_ofPred_eq, R]
    refine and_congr_right fun _ => ⟨fun hp X σ y hy => ?_, fun hp X σ y hy => ?_⟩
    · simpa only [map_mul, Equiv.Perm.mul_apply, hy e he] using hp X σ y hy
    rw [map_mul, Equiv.Perm.mul_apply, hy e he]
    exact hp X σ y hy
  have hf (i : ℕ) (hi : i ∈ V) : f i 1 = i := by
    have hs : {j | R i 1 j}.Nonempty :=
      ⟨i, hi, fun _ _ _ _ => by simp⟩
    change c {j | R i 1 j} = i
    unfold c
    rw [dite_eq_left hs]
    have hr : R i 1 hs.choose := hs.choose_spec
    exact (h i hi _ hr.1 fun X σ y hy => by simpa using hr.2 X σ y hy).symm
  refine ⟨_, _, x, he, fun i hi j hj hij => ?_⟩
  have hh : f i 1 = f j 1 := congrArg ULift.down (congrFun hij 1)
  exact (hf i hi).symm.trans (hh.trans (hf j hj))

theorem exists_permutation (V : Finset ℕ) (f g : ℕ → X)
    (hf : Set.InjOn f (V : Set ℕ)) (hg : Set.InjOn g (V : Set ℕ)) :
    ∃ p : Equiv.Perm X, ∀ i ∈ V, p (f i) = g i := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a V ha ih =>
    have hv : (V : Set ℕ) ⊆ (↑(insert a V : Finset ℕ) : Set ℕ) :=
      fun _ hi => Finset.mem_insert_of_mem hi
    obtain ⟨p, hp⟩ := ih (hf.mono hv) (hg.mono hv)
    refine ⟨Equiv.swap (p (f a)) (g a) * p, fun i hi => ?_⟩
    rw [Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Equiv.swap_apply_left _ _
    have hn : i ≠ a := fun e => ha (e ▸ hi)
    have h₁ : p (f i) ≠ p (f a) := fun e =>
      hn (hf (hv hi) (Finset.mem_insert_self _ _) (p.injective e))
    have h₂ : p (f i) ≠ g a := fun e =>
      hn (hg (hv hi) (Finset.mem_insert_self _ _) ((hp i hi).symm.trans e))
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hp i hi]

def productAction (σ : A →* Equiv.Perm X) (Y : Type u) : A →* Equiv.Perm (X × Y) where
  toFun a := Equiv.prodCongr (σ a) (Equiv.refl Y)
  map_one' := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    change (σ 1 x, y) = (x, y)
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    rintro ⟨x, y⟩
    change (σ (a * b) x, y) = (σ a (σ b x), y)
    rw [map_mul, Equiv.Perm.mul_apply]

theorem subsingleton_of_separation {V : Finset ℕ} {E : Edges A} {F : Edges B}
    (hf : Inside V F) (hr : Rigid V E F)
    (ha : ∀ i ∈ V, ∀ j ∈ V, Identified E i j → i = j)
    (hb : ∀ i ∈ V, ∀ j ∈ V, Identified F i j → i = j) :
    (V : Set ℕ).Subsingleton := by
  obtain ⟨X, σ, x, hx, hi⟩ := exists_separating_solution V E ha
  obtain ⟨Y, τ, y, hy, hj⟩ := exists_separating_solution V F hb
  let f (i) := (x i, y 0)
  let g (i) := (y i, x 0)
  let d := Equiv.prodComm X Y
  obtain ⟨p, hp⟩ := exists_permutation V (fun i => d (f i)) g
    (fun _ h _ h' e => hi h h' (congrArg Prod.fst (d.injective e)))
    (fun _ h _ h' e => hj h h' (congrArg Prod.fst e))
  let q := d.trans p
  let β := productAction τ X
  let γ : B →* Equiv.Perm (X × Y) :=
    { toFun := fun b => (q.trans (β b)).trans q.symm
      map_one' := by
        apply Equiv.ext
        intro z
        change q.symm (β 1 (q z)) = z
        simp
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro z
        change q.symm (β (a * b) (q z)) = q.symm (β a (q (q.symm (β b (q z)))))
        rw [map_mul, Equiv.Perm.mul_apply, q.apply_symm_apply] }
  have h₁ : Solution E (productAction σ Y) f :=
    fun e h => Prod.ext (hx e h) rfl
  have h₂ : Solution F γ f := by
    intro e h
    change q.symm (β e.2.1 (q (f e.1))) = f e.2.2
    have hq (i) (hi : i ∈ V) : q (f i) = g i := hp i hi
    rw [Equiv.symm_apply_eq, hq _ (hf e h).1, hq _ (hf e h).2]
    exact Prod.ext (hy e h) rfl
  intro i h j h'
  exact hi h h' (congrArg Prod.fst ((hr _ _ _ f h₁ h₂ i h).1 j h'))

end B0192.PermutationEquations
