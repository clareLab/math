module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace B0080

noncomputable section

open MonoidAlgebra

section Augmentation

variable (k : Type*) [CommRing k] (Q : Type*) [Group Q]

def augmentation : MonoidAlgebra k Q →+* k :=
  (MonoidAlgebra.lift k k Q 1).toRingHom

variable {k Q}

theorem augmentation_single (q : Q) (r : k) : augmentation k Q (single q r) = r := by
  simp [augmentation, MonoidAlgebra.lift_single]

theorem charP_monoidAlgebra (p : ℕ) [CharP k p] : CharP (MonoidAlgebra k Q) p :=
  charP_of_injective_ringHom (f := MonoidAlgebra.singleOneRingHom) (fun a b h => by
    have h1 := congrArg (augmentation k Q) h
    simpa [MonoidAlgebra.singleOneRingHom, augmentation_single] using h1) p

instance finite_monoidAlgebra [Finite k] [Finite Q] : Finite (MonoidAlgebra k Q) := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite k
  exact Finite.of_equiv _ MonoidAlgebra.coeffEquiv.symm

end Augmentation

instance (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

section Socle

variable (Q : Type*) [Group Q] (k : Type*) [Field k]

def socleSeries : ℕ → Submodule k (MonoidAlgebra k Q)
  | 0 => ⊥
  | i + 1 =>
    { carrier := {v | ∀ q : Q, single q (1 : k) * v - v ∈ socleSeries i}
      add_mem' := by
        intro v w hv hw q
        have h : single q (1 : k) * (v + w) - (v + w) =
            (single q 1 * v - v) + (single q 1 * w - w) := by
          rw [mul_add]
          abel
        rw [h]
        exact add_mem (hv q) (hw q)
      zero_mem' := by
        intro q
        simp
      smul_mem' := by
        intro c v hv q
        have h : single q (1 : k) * (c • v) - c • v = c • (single q 1 * v - v) := by
          rw [mul_smul_comm, smul_sub]
        rw [h]
        exact Submodule.smul_mem _ c (hv q) }

variable {Q k}

theorem socleSeries_zero : socleSeries Q k 0 = ⊥ :=
  rfl

theorem mem_socleSeries_succ (i : ℕ) (v : MonoidAlgebra k Q) :
    v ∈ socleSeries Q k (i + 1) ↔ ∀ q : Q, single q (1 : k) * v - v ∈ socleSeries Q k i :=
  Iff.rfl

theorem single_mul_mem_socleSeries (i : ℕ) (q : Q) {v : MonoidAlgebra k Q}
    (hv : v ∈ socleSeries Q k i) : single q (1 : k) * v ∈ socleSeries Q k i := by
  induction i generalizing v with
  | zero =>
    rw [socleSeries_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, mul_zero]
  | succ i ih =>
    rw [mem_socleSeries_succ] at hv ⊢
    intro q'
    have h : single q' (1 : k) * (single q 1 * v) - single q 1 * v =
        single q 1 * (single (q⁻¹ * q' * q) 1 * v - v) := by
      simp only [mul_sub, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      rw [show q * q⁻¹ * q' * q = q' * q by group]
    rw [h]
    exact ih (hv _)

theorem socleSeries_le_succ (i : ℕ) : socleSeries Q k i ≤ socleSeries Q k (i + 1) := by
  induction i with
  | zero =>
    rw [socleSeries_zero]
    exact bot_le
  | succ i ih =>
    intro v hv
    rw [mem_socleSeries_succ] at hv ⊢
    exact fun q => ih (hv q)

theorem mul_sub_augmentation_smul_mem (i : ℕ) {v : MonoidAlgebra k Q}
    (hv : v ∈ socleSeries Q k (i + 1)) (x : MonoidAlgebra k Q) :
    x * v - augmentation k Q x • v ∈ socleSeries Q k i := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have h : (x + y) * v - augmentation k Q (x + y) • v =
        (x * v - augmentation k Q x • v) + (y * v - augmentation k Q y • v) := by
      rw [add_mul, map_add, add_smul]
      abel
    rw [h]
    exact add_mem hx hy
  | single q r =>
    have h : single q r * v - augmentation k Q (single q r) • v =
        r • (single q 1 * v - v) := by
      rw [augmentation_single, smul_sub, ← smul_mul_assoc, MonoidAlgebra.smul_single', mul_one]
    rw [h]
    exact Submodule.smul_mem _ r (hv q)

theorem mul_mem_socleSeries (i : ℕ) {v : MonoidAlgebra k Q} (hv : v ∈ socleSeries Q k (i + 1))
    {x : MonoidAlgebra k Q} (hx : augmentation k Q x = 0) : x * v ∈ socleSeries Q k i := by
  have h := mul_sub_augmentation_smul_mem i hv x
  rwa [hx, zero_smul, sub_zero] at h

end Socle

section PGroup

variable (p : ℕ) [Fact p.Prime] (Q : Type*) [Group Q]

def quotientRepresentation (i : ℕ) :
    Q →* Module.End (ZMod p) (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) where
  toFun q := (socleSeries Q (ZMod p) i).mapQ (socleSeries Q (ZMod p) i)
    (LinearMap.mulLeft (ZMod p) (single q (1 : ZMod p)))
    (fun _ hv => single_mul_mem_socleSeries i q hv)
  map_one' := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    simp [← MonoidAlgebra.one_def]
  map_mul' q q' := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun v => ?_
    show Submodule.Quotient.mk (single (q * q') (1 : ZMod p) * v) =
      (Submodule.Quotient.mk (single q (1 : ZMod p) * (single q' 1 * v)) :
        MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]

variable {p Q}

theorem exists_mem_socleSeries_succ_notMem [Finite Q] (hQ : IsPGroup p Q) (i : ℕ)
    (hi : socleSeries Q (ZMod p) i ≠ ⊤) :
    ∃ v ∈ socleSeries Q (ZMod p) (i + 1), v ∉ socleSeries Q (ZMod p) i := by
  classical
  let : MulAction Q (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) :=
    MulAction.compHom _ (quotientRepresentation p Q i)
  have : Finite (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hsmul : ∀ (q : Q) (v : MonoidAlgebra (ZMod p) Q),
      q • (Submodule.Quotient.mk v : MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) =
        Submodule.Quotient.mk (single q (1 : ZMod p) * v) := fun q v => rfl
  have : Fintype (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) := Fintype.ofFinite _
  have : Fintype (MonoidAlgebra (ZMod p) Q) := Fintype.ofFinite _
  obtain ⟨w, -, hw⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hi)
  have hnt : Nontrivial (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) :=
    nontrivial_of_ne (Submodule.Quotient.mk w) 0
      (fun h => hw ((Submodule.Quotient.mk_eq_zero _).mp h))
  have hc : Nat.card (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) =
      p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
  have hm : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) ≠ 0 := by
    intro h0
    have h1 := Finite.one_lt_card_iff_nontrivial.mpr hnt
    rw [hc, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  have ha : Nat.card (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) % p = 0 := by
    rw [hc]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p hm)
  have hcard := hQ.card_modEq_card_fixedPoints (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)
  have hb : Nat.card (MulAction.fixedPoints Q
      (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)) % p = 0 := by
    have h1 := hcard.symm
    unfold Nat.ModEq at h1
    omega
  have h0 : (0 : MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) ∈
      MulAction.fixedPoints Q (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i) := by
    rw [MulAction.mem_fixedPoints]
    intro q
    show quotientRepresentation p Q i q 0 = 0
    exact map_zero _
  have hpos : 0 < Nat.card (MulAction.fixedPoints Q
      (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)) := by
    have : Nonempty (MulAction.fixedPoints Q
        (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)) := ⟨⟨0, h0⟩⟩
    exact Nat.card_pos
  have h2 : 1 < Nat.card (MulAction.fixedPoints Q
      (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i)) :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hb))
  have := Finite.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (⟨0, h0⟩ : MulAction.fixedPoints Q
    (MonoidAlgebra (ZMod p) Q ⧸ socleSeries Q (ZMod p) i))
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨v, ?_, ?_⟩
  · rw [mem_socleSeries_succ]
    intro q
    have h3 := (MulAction.mem_fixedPoints.mp hx) q
    rw [hsmul] at h3
    exact (Submodule.Quotient.eq _).mp h3
  · intro hv
    apply hx0
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv

theorem socleSeries_finrank_eq_top [Finite Q] (hQ : IsPGroup p Q) :
    socleSeries Q (ZMod p) (Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q)) = ⊤ := by
  have key : ∀ i, socleSeries Q (ZMod p) i = ⊤ ∨
      i ≤ Module.finrank (ZMod p) (socleSeries Q (ZMod p) i) := by
    intro i
    induction i with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ i ih =>
      by_cases htop : socleSeries Q (ZMod p) (i + 1) = ⊤
      · exact Or.inl htop
      · have hi : socleSeries Q (ZMod p) i ≠ ⊤ := fun h =>
          htop (top_unique (by rw [← h]; exact socleSeries_le_succ i))
        obtain ⟨v, hv, hv'⟩ := exists_mem_socleSeries_succ_notMem hQ i hi
        have hlt : socleSeries Q (ZMod p) i < socleSeries Q (ZMod p) (i + 1) :=
          lt_of_le_of_ne (socleSeries_le_succ i) (fun h => hv' (by rw [h]; exact hv))
        have hfin := Submodule.finrank_lt_finrank_of_lt hlt
        rcases ih with h | h
        · exact absurd h hi
        · exact Or.inr (by omega)
  rcases key (Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q)) with h | h
  · exact h
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)

theorem matrix_pow_eq_zero [Finite Q] (hQ : IsPGroup p Q) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (N : Matrix ι ι (MonoidAlgebra (ZMod p) Q))
    (hN : ∀ a b, augmentation (ZMod p) Q (N a b) = 0) :
    N ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) = 0 := by
  have key : ∀ (j i : ℕ) (X : Matrix ι ι (MonoidAlgebra (ZMod p) Q)),
      (∀ a b, X a b ∈ socleSeries Q (ZMod p) (i + j)) →
        ∀ a b, (N ^ j * X) a b ∈ socleSeries Q (ZMod p) i := by
    intro j
    induction j with
    | zero =>
      intro i X hX a b
      simpa using hX a b
    | succ j ih =>
      intro i X hX a b
      rw [pow_succ, mul_assoc]
      refine ih i (N * X) (fun a' b' => ?_) a b
      rw [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun c _ => mul_mem_socleSeries (i + j) (hX c b') (hN a' c)
  refine Matrix.ext fun a b => ?_
  have h := key (Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q)) 0 1
    (fun a b => by
      rw [zero_add, socleSeries_finrank_eq_top hQ]
      exact Submodule.mem_top) a b
  rw [mul_one, socleSeries_zero, Submodule.mem_bot] at h
  simpa using h

theorem exists_pow_eq_one_of_augmentation [Finite Q] (hQ : IsPGroup p Q) {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι (MonoidAlgebra (ZMod p) Q))
    (hM : ∀ a b, augmentation (ZMod p) Q (M a b) = if a = b then 1 else 0) :
    ∃ e : ℕ, M ^ p ^ e = 1 := by
  have := charP_monoidAlgebra (k := ZMod p) (Q := Q) p
  refine ⟨Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q), ?_⟩
  have hN : ∀ a b, augmentation (ZMod p) Q ((M - 1) a b) = 0 := by
    intro a b
    rw [Matrix.sub_apply, map_sub, hM, Matrix.one_apply]
    split_ifs <;> simp
  have h0 := matrix_pow_eq_zero hQ (M - 1) hN
  have hle : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) ≤
      p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) :=
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  calc M ^ p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q)
      = (1 + (M - 1)) ^ p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) := by simp
    _ = 1 ^ p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) +
          (M - 1) ^ p ^ Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q) :=
        add_pow_char_pow_of_commute p _ (Commute.one_left _)
    _ = 1 := by rw [one_pow, pow_eq_zero_of_le hle h0, add_zero]

end PGroup

end

end B0080
