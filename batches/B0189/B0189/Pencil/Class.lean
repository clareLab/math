module

public import B0189.Pencil.Monoid
public import B0189.Pencil.Functional
public import B0189.Pencil.Toeplitz
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

section Restriction

variable {s : ℕ} {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

omit [Fintype m'] [Fintype n'] in
theorem degenerates_of_submatrix {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix m' n' ℂ}
    (f : m' → m) (g : n' → n) (h : ∀ a, Q a = (P a).submatrix f g) : Degenerates P Q := by
  have e : Q = fun a => (P a).submatrix f g := funext h
  rw [e]
  exact degenerates_submatrix P f g

omit [Fintype m] [Fintype n] in
theorem degenerates_of_submatrix_equiv {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix m' n' ℂ}
    (e : m' ≃ m) (e' : n' ≃ n) (h : ∀ a, Q a = (P a).submatrix e e') : Degenerates Q P :=
  degenerates_of_submatrix e.symm e'.symm fun a => by
    rw [h a, Matrix.submatrix_submatrix]
    ext i j
    simp

omit [Fintype m] [Fintype n] in
theorem blockDiagonal_succ_submatrix (L : ℕ) (A : Matrix m n ℂ) :
    (Matrix.blockDiagonal fun _ : Fin (L + 1) => A).submatrix (splitLast m L) (splitLast n L) =
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin L => A) 0 0 A := by
  ext (⟨i, r⟩ | i) (⟨j, r'⟩ | j)
  · simp [splitLast, Matrix.blockDiagonal_apply]
  · simp [splitLast, Matrix.blockDiagonal_apply, (Fin.castSucc_lt_last r).ne]
  · simp [splitLast, Matrix.blockDiagonal_apply, (Fin.castSucc_lt_last r').ne']
  · simp [splitLast, Matrix.blockDiagonal_apply]

omit [Fintype m'] [Fintype n'] in
theorem blockDiagonal_mul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix m n ℂ)
    (L : ι → Matrix m' m ℂ) (R : ι → Matrix n n' ℂ) :
    Matrix.of (fun (i : m') (x : m × ι) => L x.2 i x.1) * (Matrix.blockDiagonal fun _ : ι => A) *
      Matrix.of (fun (x : n × ι) (j : n') => R x.2 x.1 j) = ∑ κ, L κ * A * R κ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply]
  exact Finset.sum_comm

omit [Fintype m'] [Fintype n'] in
theorem degenerates_blockDiagonal_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin s → Matrix m n ℂ) (L : ι → Matrix m' m ℂ) (R : ι → Matrix n n' ℂ) :
    Degenerates (fun a => Matrix.blockDiagonal fun _ : ι => P a)
      (fun a => ∑ κ, L κ * P a * R κ) :=
  degenerates_of_eq _ _ fun a => (blockDiagonal_mul_eq_sum (P a) L R).symm

omit [Fintype n'] in
theorem exists_eq_sum_of_spans [DecidableEq m'] {P : Fin s → Matrix m n ℂ}
    (hP : SpansLinearForms P) (Q : Fin s → Matrix m' n' ℂ) :
    ∃ (L : m × m' → Matrix m' m ℂ) (R : m × m' → Matrix n n' ℂ),
      Q = fun a => ∑ κ, L κ * P a * R κ := by
  classical
  have hc : ∀ ij : m' × n', ∃ c : m × n → ℂ, ∀ a, ∑ x, c x * P a x.1 x.2 = Q a ij.1 ij.2 := by
    intro ij
    have hmem : (fun a => Q a ij.1 ij.2) ∈
        Submodule.span ℂ (Set.range fun ij : m × n => fun a => P a ij.1 ij.2) := by
      rw [hP]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    refine ⟨c, fun a => ?_⟩
    have := congrFun hc a
    simpa [Finset.sum_apply] using this
  choose c hc using hc
  refine ⟨fun κ => Matrix.of fun i' u' => if i' = κ.2 ∧ u' = κ.1 then 1 else 0,
    fun κ => Matrix.of fun v j' => c (κ.2, j') (κ.1, v), ?_⟩
  funext a
  ext i' j'
  rw [← hc (i', j') a]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, ite_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end Restriction

structure PencilData (s : ℕ) where
  rows : Type
  cols : Type
  [fintypeRows : Fintype rows]
  [fintypeCols : Fintype cols]
  coeff : Fin s → Matrix rows cols ℂ

attribute [instance] PencilData.fintypeRows PencilData.fintypeCols

namespace PencilData

variable {s : ℕ}

def add (x y : PencilData s) : PencilData s where
  rows := x.rows ⊕ y.rows
  cols := x.cols ⊕ y.cols
  coeff a := Matrix.fromBlocks (x.coeff a) 0 0 (y.coeff a)

def zero (s : ℕ) : PencilData s where
  rows := Fin 0
  cols := Fin 0
  coeff := emptyPencil s

instance (s : ℕ) : IsEmpty (zero s).rows := inferInstanceAs (IsEmpty (Fin 0))

instance (s : ℕ) : IsEmpty (zero s).cols := inferInstanceAs (IsEmpty (Fin 0))

def copiesOf (k : ℕ) (x : PencilData s) : PencilData s where
  rows := x.rows × Fin k
  cols := x.cols × Fin k
  coeff := copies k x.coeff

def Equivalent (x y : PencilData s) : Prop :=
  Degenerates x.coeff y.coeff ∧ Degenerates y.coeff x.coeff

instance setoid (s : ℕ) : Setoid (PencilData s) where
  r := Equivalent
  iseqv := ⟨fun _ => ⟨degenerates_refl _, degenerates_refl _⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨degenerates_trans h.1 h'.1, degenerates_trans h'.2 h.2⟩⟩

theorem add_comm_degenerates (x y : PencilData s) :
    Degenerates (add x y).coeff (add y x).coeff :=
  degenerates_of_submatrix Sum.swap Sum.swap fun a => by
    ext (i | i) (j | j) <;> rfl

theorem add_assoc_degenerates (x y z : PencilData s) :
    Degenerates (add (add x y) z).coeff (add x (add y z)).coeff :=
  degenerates_of_submatrix (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm fun a => by
    ext (i | i | i) (j | j | j) <;> rfl

theorem add_assoc_degenerates' (x y z : PencilData s) :
    Degenerates (add x (add y z)).coeff (add (add x y) z).coeff :=
  degenerates_of_submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) fun a => by
    ext ((i | i) | i) ((j | j) | j) <;> rfl

theorem zero_add_degenerates (x : PencilData s) : Degenerates (add (zero s) x).coeff x.coeff :=
  degenerates_of_submatrix Sum.inr Sum.inr fun _ => rfl

theorem zero_add_degenerates' (x : PencilData s) : Degenerates x.coeff (add (zero s) x).coeff :=
  degenerates_of_submatrix (Sum.elim Fin.elim0 id) (Sum.elim Fin.elim0 id) fun a => by
    ext (i | i) (j | j)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · rfl

theorem copiesOf_succ (k : ℕ) (x : PencilData s) :
    Equivalent (copiesOf (k + 1) x) (add (copiesOf k x) x) := by
  have h : ∀ a, (add (copiesOf k x) x).coeff a =
      ((copiesOf (k + 1) x).coeff a).submatrix (splitLast x.rows k) (splitLast x.cols k) :=
    fun a => (blockDiagonal_succ_submatrix k (x.coeff a)).symm
  exact ⟨degenerates_of_submatrix _ _ h, degenerates_of_submatrix_equiv _ _ h⟩

theorem copiesOf_zero (x : PencilData s) : Equivalent (copiesOf 0 x) (zero s) :=
  ⟨degenerates_of_eq 0 0 fun _ => matrix_eq_of_isEmpty _ _,
    degenerates_of_eq 0 0 fun _ => Matrix.ext fun i _ => (i.2).elim0⟩

end PencilData

def PencilClass (s : ℕ) : Type 1 := Quotient (PencilData.setoid s)

namespace PencilClass

variable {s : ℕ}

abbrev mk (x : PencilData s) : PencilClass s := Quotient.mk _ x

instance : Add (PencilClass s) where
  add := Quotient.map₂ PencilData.add fun _ _ h _ _ h' =>
    ⟨degenerates_fromBlocks h.1 h'.1, degenerates_fromBlocks h.2 h'.2⟩

instance : Zero (PencilClass s) where
  zero := mk (PencilData.zero s)

theorem mk_add (x y : PencilData s) : mk x + mk y = mk (x.add y) := rfl

theorem mk_eq_mk {x y : PencilData s} (h : PencilData.Equivalent x y) : mk x = mk y :=
  Quotient.sound h

theorem ind {p : PencilClass s → Prop} (h : ∀ x, p (mk x)) (a : PencilClass s) : p a :=
  Quotient.ind h a

instance : AddCommMonoid (PencilClass s) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    show mk _ + mk _ + mk _ = mk _ + (mk _ + mk _)
    rw [mk_add, mk_add, mk_add, mk_add]
    exact mk_eq_mk ⟨PencilData.add_assoc_degenerates _ _ _,
      PencilData.add_assoc_degenerates' _ _ _⟩
  zero_add a := by
    induction a using Quotient.ind
    show mk (PencilData.zero s) + mk _ = mk _
    rw [mk_add]
    exact mk_eq_mk ⟨PencilData.zero_add_degenerates _, PencilData.zero_add_degenerates' _⟩
  add_zero a := by
    induction a using Quotient.ind
    show mk _ + mk (PencilData.zero s) = mk _
    rw [mk_add]
    exact mk_eq_mk ⟨degenerates_trans (PencilData.add_comm_degenerates _ _)
        (PencilData.zero_add_degenerates _),
      degenerates_trans (PencilData.zero_add_degenerates' _)
        (PencilData.add_comm_degenerates _ _)⟩
  add_comm a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    show mk _ + mk _ = mk _ + mk _
    rw [mk_add, mk_add]
    exact mk_eq_mk ⟨PencilData.add_comm_degenerates _ _, PencilData.add_comm_degenerates _ _⟩
  nsmul := nsmulRec

theorem nsmul_mk (k : ℕ) (x : PencilData s) : k • mk x = mk (x.copiesOf k) := by
  induction k with
  | zero => exact (zero_nsmul _).trans (mk_eq_mk (PencilData.copiesOf_zero x)).symm
  | succ k ih =>
    rw [succ_nsmul, ih, mk_add]
    exact (mk_eq_mk (PencilData.copiesOf_succ k x)).symm

def DegeneratesTo : PencilClass s → PencilClass s → Prop :=
  Quotient.lift₂ (fun x y => Degenerates x.coeff y.coeff) fun _ _ _ _ h h' =>
    propext ⟨fun d => degenerates_trans h.2 (degenerates_trans d h'.1),
      fun d => degenerates_trans h.1 (degenerates_trans d h'.2)⟩

theorem degeneratesTo_mk (x y : PencilData s) :
    DegeneratesTo (mk x) (mk y) ↔ Degenerates x.coeff y.coeff := Iff.rfl

theorem degeneratesTo_refl (a : PencilClass s) : DegeneratesTo a a := by
  induction a using Quotient.ind
  rw [degeneratesTo_mk]
  exact degenerates_refl _

theorem DegeneratesTo.trans {a b c : PencilClass s} (h : DegeneratesTo a b)
    (h' : DegeneratesTo b c) : DegeneratesTo a c := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  rw [degeneratesTo_mk] at h h' ⊢
  exact degenerates_trans h h'

theorem DegeneratesTo.add {a b c d : PencilClass s} (h : DegeneratesTo a b)
    (h' : DegeneratesTo c d) : DegeneratesTo (a + c) (b + d) := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  induction d using Quotient.ind
  rw [degeneratesTo_mk] at h h'
  rw [mk_add, mk_add, degeneratesTo_mk]
  exact degenerates_fromBlocks h h'

theorem degeneratesTo_zero (a : PencilClass s) : DegeneratesTo a 0 := by
  induction a using Quotient.ind
  show DegeneratesTo (mk _) (mk (PencilData.zero s))
  rw [degeneratesTo_mk]
  exact degenerates_of_eq 0 0 fun _ => matrix_eq_of_isEmpty _ _

theorem degeneratesTo_add_right (a b : PencilClass s) : DegeneratesTo (a + b) a := by
  have h := (degeneratesTo_refl a).add (degeneratesTo_zero b)
  rwa [add_zero] at h

def CatalyticLE (a b : PencilClass s) : Prop := ∃ z, DegeneratesTo (b + z) (a + z)

theorem catalyticLE_preorder : MonoidPreorder (CatalyticLE (s := s)) where
  refl a := ⟨0, degeneratesTo_refl _⟩
  trans := by
    rintro a b c ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    have h₁ := hw.add (degeneratesTo_refl z)
    have h₂ := hz.add (degeneratesTo_refl w)
    have e₁ : c + w + z = c + (z + w) := by abel
    have e₂ : b + w + z = b + z + w := by abel
    have e₃ : a + z + w = a + (z + w) := by abel
    rw [e₁, e₂] at h₁
    rw [e₃] at h₂
    exact h₁.trans h₂
  add_right := by
    rintro a b c ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := hz.add (degeneratesTo_refl c)
    have e₁ : b + z + c = b + c + z := by abel
    have e₂ : a + z + c = a + c + z := by abel
    rwa [e₁, e₂] at h
  cancel := by
    rintro a b c ⟨z, hz⟩
    refine ⟨c + z, ?_⟩
    rwa [← add_assoc, ← add_assoc]
  zero_le a := ⟨0, by
    simp only [add_zero]
    exact degeneratesTo_zero a⟩

theorem catalyticLE_of_degeneratesTo {a b : PencilClass s} (h : DegeneratesTo b a) :
    CatalyticLE a b :=
  ⟨0, by simpa only [add_zero] using h⟩

end PencilClass

end B0189.Pencil
