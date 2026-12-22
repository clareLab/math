module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0021

open Finset

abbrev Graph := Fin 6 → ℕ

def profile (i : Fin 6) (g : Graph) : Fin 3 → ℕ :=
  ![![g 1 + g 3, g 2 + g 4, g 5], ![g 0 + g 3, g 4, g 2 + g 5],
    ![g 0 + g 4, g 3, g 1 + g 5], ![g 0 + g 1, g 2, g 4 + g 5],
    ![g 0 + g 2, g 1, g 3 + g 5], ![g 0, g 1 + g 2, g 3 + g 4]] i

def MergeEquivalent (p q : Multiset Graph) : Prop := ∀ i, p.map (profile i) = q.map (profile i)

def degrees (g : Graph) : Fin 4 → ℕ :=
  ![g 0 + g 1 + g 2, g 0 + g 3 + g 4, g 1 + g 3 + g 5, g 2 + g 4 + g 5]

def degSumExcept (c : Fin 4) (g : Graph) : ℕ := ∑ v, if v = c then 0 else degrees g v

def combine (p q : Multiset Graph) : Multiset Graph := (p ×ˢ q).map fun z => z.1 + z.2

def triangle (n : ℕ) : Fin 4 → Graph :=
  ![![0, 0, 0, n, n, n], ![0, n, n, 0, 0, n], ![n, 0, n, 0, n, 0], ![n, n, 0, n, 0, 0]]

def cherry (n : ℕ) : Graph := ![2 * n, n, 0, 0, 0, 0]

def ends : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def edgeOf (a b : Fin 4) : Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] a b

def touches (e : Fin 6) (v : Fin 4) : Bool := decide ((ends e).1 = v) || decide ((ends e).2 = v)

def edgeMap (π : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 := edgeOf (π (ends e).1) (π (ends e).2)

def mapGraph (π : Equiv.Perm (Fin 4)) (g : Graph) : Graph := fun e => g (edgeMap π.symm e)

section Polynomial

variable {R : Type*} [CommRing R]

private def geom (a : R) : ℕ → R
  | 0 => 0
  | n + 1 => 1 + a * geom a n

private def slopeSum (a f : R) : ℕ → R
  | 0 => 0
  | n + 1 => geom f n + a * slopeSum a f n

private def wsum (a : R) : ℕ → R
  | 0 => 0
  | n + 1 => wsum a n + (n + 1 : ℕ) * a ^ n

private theorem geom_one (n : ℕ) : geom (1 : R) n = n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, ih, Nat.cast_succ]
    ring

private theorem geom_mul (a : R) (n : ℕ) : (a - 1) * geom a n = a ^ n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ]
    linear_combination a * ih

private theorem slopeSum_mul (a f : R) (n : ℕ) :
    (f - a) * slopeSum a f n = geom f n - geom a n := by
  induction n with
  | zero => simp [slopeSum, geom]
  | succ n ih =>
    simp only [slopeSum, geom]
    linear_combination a * ih

private theorem wsum_mul (a : R) (n : ℕ) : (a - 1) * wsum a n = n * a ^ n - geom a n := by
  induction n with
  | zero => simp [wsum, geom]
  | succ n ih =>
    rw [wsum, geom, pow_succ, Nat.cast_succ]
    linear_combination ih + geom_mul a n

private def altSum (b c d e : R) : R := b + c - d - e

private def pairTerm (a b c d e : R) : R := a * altSum b c d e - (b * c - d * e)

private def crossTerm (a b c d e : R) (n : ℕ) : R :=
  (a - d) * c ^ n * geom e n + (a - e) * b ^ n * geom d n +
  (b - a) * e ^ n * geom c n + (c - a) * d ^ n * geom b n

private def midTerm (a b c d e f : R) (n : ℕ) : R :=
  crossTerm a b c d e n - geom a n * altSum b c d e -
    (wsum a n - slopeSum a f n) * pairTerm a b c d e

private def restTerm (a b c d e f : R) (n : ℕ) : R :=
  (b * c) ^ n - (d * e) ^ n + (f ^ n - 1) * altSum (b ^ n) (c ^ n) (d ^ n) (e ^ n) +
    (f - 1) * geom a n * midTerm a b c d e f n

private def gapTerm (a b c d e f : R) (n : ℕ) : R :=
  (d * e * f) ^ n - (b * c * f) ^ n + restTerm a b c d e f n

private theorem gapTerm_eq (a b c d e f : R) (n : ℕ) :
    gapTerm a b c d e f n = (f - 1) *
      (geom f n * (d ^ n * e ^ n - b ^ n * c ^ n + altSum (b ^ n) (c ^ n) (d ^ n) (e ^ n)) +
        geom a n * midTerm a b c d e f n) := by
  unfold gapTerm restTerm
  simp only [mul_pow]
  linear_combination
    -(d ^ n * e ^ n - b ^ n * c ^ n + altSum (b ^ n) (c ^ n) (d ^ n) (e ^ n)) * geom_mul f n

private theorem gapTerm_left (a b c d e f : R) (n : ℕ) :
    gapTerm a d e b c f n = -gapTerm a b c d e f n := by
  unfold gapTerm restTerm midTerm crossTerm pairTerm altSum
  ring

private theorem gapTerm_right (a b c d e f : R) (n : ℕ) :
    gapTerm a c b e d f n = gapTerm a b c d e f n := by
  unfold gapTerm restTerm midTerm crossTerm pairTerm altSum
  ring

private theorem gapTerm_middle (a e f : R) (n : ℕ) : gapTerm a 1 f a e f n = 0 := by
  rw [gapTerm_eq]
  apply mul_eq_zero_of_right
  unfold midTerm crossTerm pairTerm altSum
  rw [geom_one, one_pow]
  linear_combination
    (1 - e ^ n) * geom f n * geom_mul a n -
    geom a n * (f - a) * wsum_mul a n +
    geom a n * (a - 1) * slopeSum_mul a f n

private theorem gapTerm_six (x y z : R) (n : ℕ) :
    gapTerm 1 x y x y z n = 0 ∧
    gapTerm x 1 z x y z n = 0 ∧
    gapTerm x z 1 y x z n = 0 ∧
    gapTerm x x y 1 z z n = 0 ∧
    gapTerm x y x z 1 z n = 0 ∧
    gapTerm x y y z z 1 n = 0 := by
  refine ⟨?_, gapTerm_middle _ _ _ _, ?_, ?_, ?_, ?_⟩
  · unfold gapTerm restTerm midTerm crossTerm pairTerm altSum
    ring
  · rw [gapTerm_right x 1 z x y z, gapTerm_middle]
  · rw [gapTerm_left x 1 z x y z, gapTerm_middle, neg_zero]
  · rw [gapTerm_right x x y 1 z z, gapTerm_left x 1 z x y z, gapTerm_middle, neg_zero]
  · rw [gapTerm_eq, sub_self, zero_mul]

private structure Vars (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

private inductive Cert (w : Vars R) : R → ℕ → ℕ → (Fin 4 → ℕ) → Prop where
  | one : Cert w 1 0 0 0
  | zero : Cert w 0 0 0 0
  | a : Cert w w.a 1 1 ![1, 1, 0, 0]
  | b : Cert w w.b 1 2 ![1, 0, 1, 0]
  | c : Cert w w.c 1 2 ![1, 0, 0, 1]
  | d : Cert w w.d 2 1 ![0, 1, 1, 0]
  | e : Cert w w.e 2 1 ![0, 1, 0, 1]
  | f : Cert w w.f 2 2 ![0, 0, 1, 1]
  | add {x y i j k l r z} : Cert w x i j r → Cert w y k l z →
      Cert w (x + y) (max i k) (max j l) (r ⊔ z)
  | sub {x y i j k l r z} : Cert w x i j r → Cert w y k l z →
      Cert w (x - y) (max i k) (max j l) (r ⊔ z)
  | mul {x y i j k l r z} : Cert w x i j r → Cert w y k l z →
      Cert w (x * y) (i + k) (j + l) (r + z)
  | weaken {x i j k l r z} : Cert w x i j r → i ≤ k → j ≤ l → r ≤ z → Cert w x k l z

namespace Cert

section Basic

private theorem pow {w : Vars R} {x : R} {i j : ℕ} {r : Fin 4 → ℕ} (h : Cert w x i j r)
    (n : ℕ) : Cert w (x ^ n) (i * n) (j * n) (n • r) := by
  induction n with
  | zero => simpa using (one (w := w))
  | succ n ih =>
    rw [pow_succ, Nat.mul_add_one, Nat.mul_add_one, succ_nsmul]
    exact ih.mul h

private theorem natCast_mul {w : Vars R} {x : R} {i j : ℕ} {r : Fin 4 → ℕ} (h : Cert w x i j r)
    (n : ℕ) : Cert w ((n : R) * x) i j r := by
  induction n with
  | zero =>
    simpa using
      (zero (w := w)).weaken (Nat.zero_le i) (Nat.zero_le j) (fun _ => Nat.zero_le _)
  | succ n ih => simpa [add_mul] using ih.add h

private theorem of_geom {w : Vars R} {x : R} {i j : ℕ} {r : Fin 4 → ℕ} (h : Cert w x i j r)
    (n : ℕ) :
    Cert w (geom x n) (i * (n - 1)) (j * (n - 1)) ((n - 1) • r) := by
  induction n with
  | zero => simpa [geom] using (zero (w := w))
  | succ n ih =>
    cases n with
    | zero => simpa [geom] using (one (w := w))
    | succ n =>
      rw [geom]
      apply (one.add (h.mul ih)).weaken
      · simp [Nat.mul_succ]
        omega
      · simp [Nat.mul_succ]
        omega
      intro k
      simp [Pi.sup_apply, add_mul, add_comm]

end Basic

private theorem of_wsum (w : Vars R) (n : ℕ) :
    Cert w (wsum w.a n) (n - 1) (n - 1) ![n - 1, n - 1, 0, 0] := by
  induction n with
  | zero =>
    rw [wsum]
    apply zero.weaken <;> decide
  | succ n ih =>
    rw [wsum]
    apply (ih.add ((a.pow n).natCast_mul (n + 1))).weaken
    · omega
    · omega
    intro k
    fin_cases k <;> simp [Pi.sup_apply]

private theorem of_slopeSum (w : Vars R) (n : ℕ) :
    Cert w (slopeSum w.a w.f n) (2 * (n - 1)) (2 * (n - 1)) (fun _ => n - 1) := by
  induction n with
  | zero =>
    rw [slopeSum]
    apply zero.weaken <;> decide
  | succ n ih =>
    rw [slopeSum]
    cases n with
    | zero =>
      simp only [slopeSum, geom, mul_zero, add_zero]
      apply zero.weaken <;> decide
    | succ n =>
      apply ((f.of_geom _).add (a.mul ih)).weaken
      · omega
      · omega
      intro k
      fin_cases k <;> simp [Pi.sup_apply] <;> omega

section Terms

private theorem cross (w : Vars R) (n : ℕ) (hn : 2 ≤ n) :
    Cert w (crossTerm w.a w.b w.c w.d w.e n) (3 * n) (3 * n)
      ![n + 1, n + 1, 2 * n - 1, 2 * n - 1] := by
  apply ((((a.sub d).mul (c.pow n) |>.mul (e.of_geom n)).add
    (((a.sub e).mul (b.pow n)).mul (d.of_geom n))).add
      (((b.sub a).mul (e.pow n)).mul (c.of_geom n)) |>.add
      (((c.sub a).mul (d.pow n)).mul (b.of_geom n))).weaken <;>
    first | omega | (intro k; fin_cases k <;> simp [Pi.sup_apply] <;> omega)

private theorem mid (w : Vars R) (n : ℕ) (hn : 2 ≤ n) :
    Cert w (midTerm w.a w.b w.c w.d w.e w.f n) (3 * n) (3 * n)
      ![n + 1, n + 1, 2 * n - 1, 2 * n - 1] := by
  have x : Cert w (altSum w.b w.c w.d w.e) 2 2 ![1, 1, 1, 1] := by
    apply (((b.add c).sub d).sub e).weaken <;> decide
  have y : Cert w (pairTerm w.a w.b w.c w.d w.e) 4 4 ![2, 2, 1, 1] := by
    apply ((a.mul x).sub ((b.mul c).sub (d.mul e))).weaken <;> decide
  have p := cross w n hn
  have q := (a.of_geom n).mul x
  have r := ((of_wsum w n).sub (of_slopeSum w n)).mul y
  apply ((p.sub q).sub r).weaken <;>
    first | omega | (intro k; fin_cases k <;> simp [Pi.sup_apply] <;> omega)

private theorem rest (w : Vars R) (n : ℕ) (hn : 2 ≤ n) :
    Cert w (restTerm w.a w.b w.c w.d w.e w.f n) (4 * n + 1) (4 * n + 1) (fun _ => 2 * n) := by
  have x : Cert w (altSum (w.b ^ n) (w.c ^ n) (w.d ^ n) (w.e ^ n)) (2 * n) (2 * n)
      ![n, n, n, n] := by
    apply ((((b.pow n).add (c.pow n)).sub (d.pow n)).sub (e.pow n)).weaken <;>
      first | omega | (intro k; fin_cases k <;> simp [Pi.sup_apply])
  have p := ((b.mul c).pow n).sub ((d.mul e).pow n) (w := w)
  have q := ((f.pow n).sub one).mul x
  have r := ((f.sub one).mul (a.of_geom n)).mul (mid w n hn)
  apply ((p.add q).add r).weaken
  · omega
  · omega
  intro k
  fin_cases k <;> simp [Pi.sup_apply] <;> omega

end Terms

end Cert

end Polynomial

private theorem degrees_add (g h : Graph) : degrees (g + h) = degrees g + degrees h := by
  funext v
  fin_cases v <;> simp [degrees] <;> omega

private theorem degrees_zero : degrees 0 = 0 := by
  funext v
  fin_cases v <;> rfl

private theorem degSumExcept_add (c : Fin 4) (g h : Graph) :
    degSumExcept c (g + h) = degSumExcept c g + degSumExcept c h := by
  simp only [degSumExcept, degrees_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = c <;> simp [hv]

private theorem degSumExcept_zero_graph (c : Fin 4) : degSumExcept c 0 = 0 := by
  simp [degSumExcept, degrees_zero]

theorem degSumExcept_zero_eq (g : Graph) :
    degSumExcept 0 g = g 0 + g 1 + g 2 + 2 * g 3 + 2 * g 4 + 2 * g 5 := by
  simp [degSumExcept, degrees, Fin.sum_univ_four]
  omega

theorem degSumExcept_one_eq (g : Graph) :
    degSumExcept 1 g = g 0 + 2 * g 1 + 2 * g 2 + g 3 + g 4 + 2 * g 5 := by
  simp [degSumExcept, degrees, Fin.sum_univ_four]
  omega

private abbrev ProfileRing := Fin 6 → AddMonoidAlgebra ℤ (Fin 3 → ℕ)

private noncomputable def basisTerm (g : Graph) : ProfileRing :=
  fun i => AddMonoidAlgebra.single (profile i g) 1

private noncomputable def genFun (p : Multiset Graph) : ProfileRing := (p.map basisTerm).sum

private theorem basisTerm_zero : basisTerm 0 = 1 := by
  funext i
  have eq : profile i 0 = 0 := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp [basisTerm, eq, AddMonoidAlgebra.one_def]

private theorem basisTerm_add (g h : Graph) :
    basisTerm (g + h) = basisTerm g * basisTerm h := by
  funext i
  have eq : profile i (g + h) = profile i g + profile i h := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [profile] <;> omega
  simp [basisTerm, eq, AddMonoidAlgebra.single_mul_single]

private theorem basisTerm_nsmul (g : Graph) (n : ℕ) : basisTerm (n • g) = basisTerm g ^ n := by
  induction n with
  | zero => simp [basisTerm_zero]
  | succ n ih => rw [succ_nsmul, basisTerm_add, ih, pow_succ]

private theorem genFun_cons (g : Graph) (p : Multiset Graph) :
    genFun (g ::ₘ p) = basisTerm g + genFun p := by
  simp [genFun]

private theorem genFun_add (p q : Multiset Graph) :
    genFun (p + q) = genFun p + genFun q := by
  simp [genFun]

private theorem coeff_genFun (p : Multiset Graph) (i : Fin 6) (x : Fin 3 → ℕ) :
    (genFun p i).coeff x = ((p.map (profile i)).count x : ℤ) := by
  classical
  induction p using Multiset.induction_on with
  | empty => simp [genFun]
  | cons g p ih =>
    rw [genFun_cons, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Multiset.map_cons, Multiset.count_cons]
    simp [basisTerm, Finsupp.single_apply, eq_comm, add_comm]

private theorem mergeEquivalent_of_genFun {p q : Multiset Graph}
    (h : genFun p = genFun q) : MergeEquivalent p q := by
  classical
  intro i
  apply Multiset.ext.mpr
  intro x
  have eq := coeff_genFun p i x
  rw [h, coeff_genFun] at eq
  exact_mod_cast eq.symm

private theorem genFun_combine (p q : Multiset Graph) :
    genFun (combine p q) = genFun p * genFun q := by
  induction p using Multiset.induction_on with
  | empty => simp [combine, genFun]
  | cons g p ih =>
    have step : combine (g ::ₘ p) q = q.map (g + ·) + combine p q := by
      simp [combine]
    rw [step, genFun_add, ih, genFun_cons, add_mul]
    congr 1
    simp [genFun, basisTerm_add, Multiset.sum_map_mul_left]

private def Bounded (p : Multiset Graph) (i j : ℕ) (r : Fin 4 → ℕ) : Prop :=
  ∀ g ∈ p, degSumExcept 0 g ≤ i ∧ degSumExcept 1 g ≤ j ∧ degrees g ≤ r

private def Realizes (v : ProfileRing) (i j : ℕ) (r : Fin 4 → ℕ) : Prop :=
  ∃ p q, genFun p - genFun q = v ∧ Bounded p i j r ∧ Bounded q i j r

section Calculus

variable {i j k l : ℕ} {u v : Fin 6 → AddMonoidAlgebra ℤ (Fin 3 → ℕ)} {p q : Multiset Graph}
  {r z : Fin 4 → ℕ}

private theorem Bounded.add (a : Bounded p i j r) (b : Bounded q k l z) :
    Bounded (p + q) (max i k) (max j l) (r ⊔ z) := by
  intro g hg
  rcases Multiset.mem_add.mp hg with m | m
  · obtain ⟨x, y, t⟩ := a g m
    exact ⟨le_max_of_le_left x, le_max_of_le_left y, t.trans le_sup_left⟩
  · obtain ⟨x, y, t⟩ := b g m
    exact ⟨le_max_of_le_right x, le_max_of_le_right y, t.trans le_sup_right⟩

private theorem Bounded.prod (a : Bounded p i j r) (b : Bounded q k l z) :
    Bounded (combine p q) (i + k) (j + l) (r + z) := by
  intro g hg
  obtain ⟨⟨x, y⟩, m, rfl⟩ := Multiset.mem_map.mp hg
  obtain ⟨hx, hy⟩ := Multiset.mem_product.mp m
  obtain ⟨x0, x1, xr⟩ := a x hx
  obtain ⟨y0, y1, yr⟩ := b y hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [degSumExcept_add]
    omega
  · simp only [degSumExcept_add]
    omega
  · simp only [degrees_add]
    exact fun v => Nat.add_le_add (xr v) (yr v)

private theorem Bounded.weaken (a : Bounded p i j r) (hi : i ≤ k) (hj : j ≤ l) (hr : r ≤ z) :
    Bounded p k l z := fun g hg =>
  ⟨(a g hg).1.trans hi, (a g hg).2.1.trans hj, (a g hg).2.2.trans hr⟩

private theorem Realizes.single (g : Graph) (hi : degSumExcept 0 g ≤ i) (hj : degSumExcept 1 g ≤ j)
    (hr : degrees g ≤ r) : Realizes (basisTerm g) i j r := by
  refine ⟨{g}, 0, by simp [genFun], ?_, by simp [Bounded]⟩
  intro x hx
  rw [Multiset.mem_singleton.mp hx]
  exact ⟨hi, hj, hr⟩

private theorem Realizes.neg (a : Realizes u i j r) : Realizes (-u) i j r := by
  obtain ⟨p, q, hpq, hp, hq⟩ := a
  exact ⟨q, p, by rw [← hpq, neg_sub], hq, hp⟩

private theorem Realizes.add (a : Realizes u i j r) (b : Realizes v k l z) :
    Realizes (u + v) (max i k) (max j l) (r ⊔ z) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := a
  obtain ⟨p', q', hpq', hp', hq'⟩ := b
  refine ⟨p + p', q + q', ?_, hp.add hp', hq.add hq'⟩
  rw [genFun_add, genFun_add, ← hpq, ← hpq']
  ring

private theorem Realizes.mul (a : Realizes u i j r) (b : Realizes v k l z) :
    Realizes (u * v) (i + k) (j + l) (r + z) := by
  obtain ⟨p, q, hpq, hp, hq⟩ := a
  obtain ⟨p', q', hpq', hp', hq'⟩ := b
  refine ⟨combine p p' + combine q q', combine p q' + combine q p', ?_, ?_, ?_⟩
  · simp only [genFun_add, genFun_combine, ← hpq, ← hpq']
    ring
  · simpa only [max_self, sup_idem] using (hp.prod hp').add (hq.prod hq')
  · simpa only [max_self, sup_idem] using (hp.prod hq').add (hq.prod hp')

private theorem Realizes.weaken (a : Realizes u i j r) (hi : i ≤ k) (hj : j ≤ l) (hr : r ≤ z) :
    Realizes u k l z := by
  obtain ⟨p, q, hpq, hp, hq⟩ := a
  exact ⟨p, q, hpq, hp.weaken hi hj hr, hq.weaken hi hj hr⟩

end Calculus

private noncomputable def edgeVars : Vars ProfileRing :=
  ⟨basisTerm ![1, 0, 0, 0, 0, 0], basisTerm ![0, 1, 0, 0, 0, 0], basisTerm ![0, 0, 1, 0, 0, 0],
   basisTerm ![0, 0, 0, 1, 0, 0], basisTerm ![0, 0, 0, 0, 1, 0], basisTerm ![0, 0, 0, 0, 0, 1]⟩

private theorem Cert.realizes {u : ProfileRing} {i j : ℕ} {r : Fin 4 → ℕ}
    (h : Cert edgeVars u i j r) : Realizes u i j r := by
  induction h with
  | one =>
    rw [← basisTerm_zero]
    exact Realizes.single 0 (by simp [degSumExcept_zero_graph]) (by simp [degSumExcept_zero_graph])
      (by simp [degrees_zero])
  | zero =>
    have hz : Bounded 0 0 0 0 := by simp [Bounded]
    exact ⟨0, 0, sub_self _, hz, hz⟩
  | a =>
    exact Realizes.single ![1, 0, 0, 0, 0, 0] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | b =>
    exact Realizes.single ![0, 1, 0, 0, 0, 0] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | c =>
    exact Realizes.single ![0, 0, 1, 0, 0, 0] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | d =>
    exact Realizes.single ![0, 0, 0, 1, 0, 0] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | e =>
    exact Realizes.single ![0, 0, 0, 0, 1, 0] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | f =>
    exact Realizes.single ![0, 0, 0, 0, 0, 1] (by simp [degSumExcept_zero_eq])
      (by simp [degSumExcept_one_eq]) (by decide)
  | add _ _ p q => exact p.add q
  | sub _ _ p q =>
    rw [sub_eq_add_neg]
    exact p.add q.neg
  | mul _ _ p q => exact p.mul q
  | weaken _ x y e p => exact p.weaken x y e

section Push

variable {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)

private theorem map_geom (a : R) (n : ℕ) : h (geom a n) = geom (h a) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp only [geom, map_add, map_one, map_mul, ih]

private theorem map_wsum (a : R) (n : ℕ) : h (wsum a n) = wsum (h a) n := by
  induction n with
  | zero => simp [wsum]
  | succ n ih => simp only [wsum, map_add, map_mul, ih, map_pow, map_natCast]

private theorem map_slopeSum (a f : R) (n : ℕ) :
    h (slopeSum a f n) = slopeSum (h a) (h f) n := by
  induction n with
  | zero => simp [slopeSum]
  | succ n ih => simp only [slopeSum, map_add, map_mul, map_geom, ih]

private theorem map_gapTerm (a b c d e f : R) (n : ℕ) :
    h (gapTerm a b c d e f n) = gapTerm (h a) (h b) (h c) (h d) (h e) (h f) n := by
  simp only [gapTerm, restTerm, midTerm, crossTerm, pairTerm, altSum, map_add, map_sub,
    map_one, map_mul, map_pow, map_geom, map_wsum, map_slopeSum]

end Push

private theorem gapTerm_edgeVars (n : ℕ) :
    gapTerm edgeVars.a edgeVars.b edgeVars.c edgeVars.d edgeVars.e edgeVars.f n = 0 := by
  funext i
  let h := Pi.evalRingHom (fun _ : Fin 6 => AddMonoidAlgebra ℤ (Fin 3 → ℕ)) i
  change h (gapTerm _ _ _ _ _ _ _) = 0
  rw [map_gapTerm]
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := gapTerm_six
    (AddMonoidAlgebra.single ![1, 0, 0] 1 : AddMonoidAlgebra ℤ (Fin 3 → ℕ))
    (AddMonoidAlgebra.single ![0, 1, 0] 1)
    (AddMonoidAlgebra.single ![0, 0, 1] 1) n
  dsimp only [h, Pi.evalRingHom_apply, edgeVars]
  have z0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by
    funext j
    fin_cases j <;> rfl
  have z : (AddMonoidAlgebra.single ![0, 0, 0] 1 : AddMonoidAlgebra ℤ (Fin 3 → ℕ)) = 1 := by
    rw [z0, AddMonoidAlgebra.one_def]
  fin_cases i <;> simp [basisTerm, profile] <;> rw [z]
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

private theorem basisTerm_triangle (n : ℕ) :
    basisTerm (triangle n 0) = (edgeVars.d * edgeVars.e * edgeVars.f) ^ n ∧
    basisTerm (triangle n 1) = (edgeVars.b * edgeVars.c * edgeVars.f) ^ n := by
  have h0 : triangle n 0 = n • (![0, 0, 0, 1, 1, 1] : Graph) := by
    funext j
    fin_cases j <;> simp [triangle]
  have h1 : triangle n 1 = n • (![0, 1, 1, 0, 0, 1] : Graph) := by
    funext j
    fin_cases j <;> simp [triangle]
  rw [h0, h1, basisTerm_nsmul, basisTerm_nsmul]
  unfold edgeVars
  simp only [← basisTerm_add]
  constructor <;> congr 2 <;> funext j <;> fin_cases j <;> rfl

theorem exists_balanced_multisets (n : ℕ) (hn : 2 ≤ n) : ∃ p q : Multiset Graph,
    MergeEquivalent (triangle n 0 ::ₘ p) (triangle n 1 ::ₘ q) ∧
    (∀ g ∈ p + q, degSumExcept 0 g ≤ 4 * n + 1 ∧ degSumExcept 1 g ≤ 4 * n + 1 ∧
      ∀ v : Fin 4, degrees g v ≤ 2 * n) := by
  obtain ⟨p, q, hd, hp, hq⟩ := (Cert.rest edgeVars n hn).realizes
  refine ⟨p, q, mergeEquivalent_of_genFun ?_, ?_⟩
  · have z := gapTerm_edgeVars n
    unfold gapTerm at z
    rw [← hd, ← (basisTerm_triangle n).1, ← (basisTerm_triangle n).2] at z
    rw [genFun_cons, genFun_cons]
    exact sub_eq_zero.mp (by linear_combination z)
  · intro g hg
    obtain ⟨a, b, c⟩ := (Multiset.mem_add.mp hg).elim (hp g) (hq g)
    exact ⟨a, b, fun v => c v⟩

theorem ends_edgeOf : ∀ a b : Fin 4, a ≠ b →
    ends (edgeOf a b) = (a, b) ∨ ends (edgeOf a b) = (b, a) := by
  decide

private theorem edgeOf_comm : ∀ a b : Fin 4, edgeOf a b = edgeOf b a := by
  decide

private theorem edgeOf_ends : ∀ e : Fin 6, edgeOf (ends e).1 (ends e).2 = e := by
  decide

theorem ends_ne : ∀ e : Fin 6, (ends e).1 ≠ (ends e).2 := by
  decide

theorem touches_edgeOf : ∀ a b : Fin 4, a ≠ b →
    ∀ v, touches (edgeOf a b) v = (decide (a = v) || decide (b = v)) := by
  decide

theorem edgeMap_symm_edgeMap (π : Equiv.Perm (Fin 4)) (e : Fin 6) :
    edgeMap π.symm (edgeMap π e) = e := by
  have hne : π (ends e).1 ≠ π (ends e).2 := π.injective.ne (ends_ne e)
  unfold edgeMap
  rcases ends_edgeOf _ _ hne with h | h
  · simp only [h, Equiv.symm_apply_apply, edgeOf_ends]
  · simp only [h, Equiv.symm_apply_apply]
    rw [edgeOf_comm, edgeOf_ends]

theorem touches_edgeMap (π : Equiv.Perm (Fin 4)) (e : Fin 6) (v : Fin 4) :
    touches (edgeMap π e) (π v) = touches e v := by
  have hne : π (ends e).1 ≠ π (ends e).2 := π.injective.ne (ends_ne e)
  rw [edgeMap, touches_edgeOf _ _ hne, touches]
  simp only [Equiv.apply_eq_iff_eq]

private theorem triangle_apply (n : ℕ) (v : Fin 4) (e : Fin 6) :
    triangle n v e = if touches e v then 0 else n := by
  fin_cases v <;> fin_cases e <;> rfl

theorem mapGraph_triangle (n : ℕ) (π : Equiv.Perm (Fin 4)) (v : Fin 4) :
    mapGraph π (triangle n v) = triangle n (π v) := by
  funext e
  have h := touches_edgeMap π.symm e (π v)
  rw [Equiv.symm_apply_apply] at h
  simp only [mapGraph, triangle_apply, h]

theorem le_degSumExcept (c : Fin 4) (g : Graph) (e : Fin 6) : g e ≤ degSumExcept c g := by
  fin_cases c <;> fin_cases e <;> simp [degSumExcept, degrees, Fin.sum_univ_four] <;> omega

end B0021
