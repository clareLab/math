module

public import B0057.PrimeMultiple

@[expose] public section

namespace B0057

open Finset Function Statements

def HasPadicDegree (p s : ℕ) {V : Type*} [AddCommGroup V] (R : V → ℤ) : Prop :=
  ∀ (j t : ℕ) (h : Fin t → V) (x : V), s + j * (p - 1) < t → (p : ℤ) ^ (j + 1) ∣ cubeDiff R h x

variable {p s : ℕ} {V V' : Type*} [AddCommGroup V] [AddCommGroup V']

namespace HasPadicDegree

theorem const_mul {R : V → ℤ} (hR : HasPadicDegree p s R) (c : ℤ) :
    HasPadicDegree p s (fun x => c * R x) := fun j t h x ht => by
  have : (fun x => c * R x) = fun x => c • R x := rfl
  rw [this, cubeDiff_eq_mixedDiff, mixedDiff_zsmul, ← cubeDiff_eq_mixedDiff, smul_eq_mul]
  exact Dvd.dvd.mul_left (hR j t h x ht) c

theorem add {R R' : V → ℤ} (hR : HasPadicDegree p s R) (hR' : HasPadicDegree p s R') :
    HasPadicDegree p s (fun x => R x + R' x) := fun j t h x ht => by
  rw [cubeDiff_add_fun]
  exact dvd_add (hR j t h x ht) (hR' j t h x ht)

theorem comp_add {R : V → ℤ} (hR : HasPadicDegree p s R) (L : V' →+ V) (c : V) :
    HasPadicDegree p s (fun x => R (L x + c)) := fun j t h x ht => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_add, ← cubeDiff_eq_mixedDiff]
  exact hR j t _ _ ht

theorem isNonclassicalPoly {R : V → ℤ} (hR : HasPadicDegree p s R) (hp : 0 < p) (j : ℕ) :
    IsNonclassicalPoly (s + j * (p - 1)) (fun x => circleDiv p (j + 1) (R x)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_hom, ← cubeDiff_eq_mixedDiff,
    circleDiv_eq_zero_iff hp]
  exact hR j _ h x (by omega)

end HasPadicDegree

theorem hasPadicDegree_const (c : ℤ) : HasPadicDegree p s (fun _ : V => c) := fun j t h x ht => by
  have : cubeDiff (fun _ : V => c) h x = 0 := by
    rw [cubeDiff_eq_mixedDiff]
    exact mixedDiff_const c h ⟨⟨0, by omega⟩, mem_univ _⟩ x
  rw [this]
  exact dvd_zero _

theorem cubeDiff_intCast (n : ℕ) {k : ℕ} (R : V → ℤ) (h : Fin k → V) (x : V) :
    ((cubeDiff R h x : ℤ) : ZMod n) = cubeDiff (fun y => ((R y : ℤ) : ZMod n)) h x := by
  rw [cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff]
  exact (mixedDiff_comp_hom (Int.castAddHom (ZMod n)) _ h univ x).symm

variable [hp : Fact p.Prime]

theorem fwdDiff_eq_sum_range {G : Type} [AddCommGroup G] (f : ZMod p → G) (c y : ZMod p) :
    fwdDiff c f y = ∑ i ∈ range c.val, fwdDiff 1 f (y + i) := by
  have : ∀ i : ℕ, fwdDiff 1 f (y + i) = f (y + ((i + 1 : ℕ) : ZMod p)) - f (y + (i : ℕ)) := by
    intro i
    simp [fwdDiff, add_assoc]
  rw [sum_congr rfl fun i _ => this i, sum_range_sub (fun i => f (y + (i : ZMod p))),
    ZMod.natCast_zmod_val, Nat.cast_zero, add_zero]
  rfl

theorem cubeDiff_eq_zero_of_iterate {G : Type} [AddCommGroup G] (n : ℕ) :
    ∀ (f : ZMod p → G), (∀ y, (fwdDiff 1)^[n] f y = 0) →
      ∀ (t : ℕ) (h : Fin t → ZMod p) (x : ZMod p), n ≤ t → cubeDiff f h x = 0 := by
  induction n with
  | zero =>
    intro f hf t h x _
    have hf' : ∀ y, f y = 0 := hf
    simp [cubeDiff, hf']
  | succ n ih =>
    intro f hf t h x ht
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hsum : fwdDiff (h 0) f = fun y => ∑ i ∈ range (h 0).val, fwdDiff 1 f (y + i) :=
      funext (fwdDiff_eq_sum_range f (h 0))
    rw [← Fin.cons_self_tail h, cubeDiff_cons, hsum, cubeDiff_eq_mixedDiff,
      mixedDiff_sum]
    refine sum_eq_zero fun i _ => ?_
    show mixedDiff (fun y => fwdDiff 1 f (y + (i : ZMod p))) _ _ _ = 0
    rw [mixedDiff_translate (fwdDiff 1 f) (i : ZMod p), ← cubeDiff_eq_mixedDiff]
    refine ih (fwdDiff 1 f) (fun y => ?_) t _ _ (by omega)
    have := hf y
    rwa [iterate_succ_apply] at this

theorem hasPadicDegree_val : HasPadicDegree p 1 (fun a : ZMod p => (a.val : ℤ)) := by
  intro j t h x ht
  have hp2 := hp.out.two_le
  set N := p ^ (j + 1) with hN
  have hNz : NeZero N := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let g : ZMod p → ZMod N := fun a => ((a.val : ℤ) : ZMod N)
  have he : ∀ a, p ^ j • (fwdDiff 1 g a - 1) = 0 := by
    intro a
    have hd : (p : ℤ) ∣ ((a + 1).val : ℤ) - (a.val + 1) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := hd
    have : fwdDiff 1 g a - 1 = ((((a + 1).val : ℤ) - (a.val + 1) : ℤ) : ZMod N) := by
      simp only [fwdDiff, g]
      push_cast
      ring
    rw [this, hm, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← pow_succ, show ((p : ZMod N) ^ (j + 1)) = ((N : ℕ) : ZMod N) by
      rw [hN]; push_cast; rfl, ZMod.natCast_self, zero_mul]
  have hit := fwdDiff_iter_eq_zero_of_pow_nsmul (p := p) (1 : ZMod p) j
    (fun a => fwdDiff 1 g a - 1) he
  have hall : ∀ y, (fwdDiff 1)^[j * (p - 1) + 1 + 1] g y = 0 := by
    intro y
    rw [iterate_succ_apply]
    have hsplit : fwdDiff 1 g = (fun a => fwdDiff 1 g a - 1) + fun _ => 1 := by
      funext a
      simp
    rw [hsplit, fwdDiff_iter_add, Pi.add_apply, hit, zero_add, iterate_succ_apply]
    have h0 : fwdDiff (1 : ZMod p) (fun _ : ZMod p => (1 : ZMod N)) = 0 := by
      funext z
      simp [fwdDiff]
    rw [h0, iterate_fixed (by funext z; simp [fwdDiff])]
    rfl
  have hcast := cubeDiff_intCast N (fun a : ZMod p => (a.val : ℤ)) h x
  rw [show (p : ℤ) ^ (j + 1) = ((N : ℕ) : ℤ) by rw [hN]; push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]
  exact cubeDiff_eq_zero_of_iterate _ g hall t h x (by omega)

theorem hasPadicDegree_val_comp (ℓ : V →+ ZMod p) :
    HasPadicDegree p 1 (fun x => ((ℓ x).val : ℤ)) := by
  simpa using hasPadicDegree_val.comp_add ℓ 0

end B0057
