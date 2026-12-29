module

public import B0189.Incidence.Isomorphism
public import B0189.Incidence.Orthogonality

@[expose] public section

namespace B0189.Incidence

open MagicSquare

variable {R : Type} [Ring R] {K : R} {ι : Type} {p : ι → R}

structure Frame (p : ι → R) (K : R) where
  x : ι → R
  a : ι → R
  xk : ∀ i, x i * K = x i
  ka : ∀ i, K * a i = a i
  xa : ∀ i, x i * a i = p i
  ax : ∀ i, a i * x i = K
  disjoint : ∀ i j, i ≠ j → p i * p j = 0

namespace Frame

variable (f : Frame p K)

theorem left (i : ι) : p i * f.x i = f.x i := by
  rw [← f.xa, mul_assoc, f.ax, f.xk]

theorem right (i : ι) : f.a i * p i = f.a i := by
  rw [← f.xa, ← mul_assoc, f.ax, f.ka]

theorem off {i j : ι} (h : i ≠ j) : f.a i * f.x j = 0 := by
  rw [← f.right i, ← f.left j, mul_assoc, ← mul_assoc (p i), f.disjoint i j h,
    zero_mul, mul_zero]

def axes {i j k : ι} (h : i ≠ j) (g : i ≠ k) (e : j ≠ k) : Axes R K where
  x := f.x i
  y := f.x j
  z := f.x k
  a := f.a i
  b := f.a j
  c := f.a k
  xk := f.xk i
  yk := f.xk j
  zk := f.xk k
  ax := f.ax i
  ay := f.off h
  az := f.off g
  bx := f.off h.symm
  by' := f.ax j
  bz := f.off e
  cx := f.off g.symm
  cy := f.off e.symm
  cz := f.ax k

theorem normalized {i j k : ι} (h : i ≠ j) (g : i ≠ k) (e : j ≠ k) :
    (f.axes h g e).Normalized := ⟨f.ka i, f.ka j, f.ka k⟩

theorem total {i j k : ι} (h : i ≠ j) (g : i ≠ k) (e : j ≠ k) :
    (f.axes h g e).total = p i + p j + p k := by
  simp only [Axes.total, axes, f.xa]

theorem exists_frame [Algebra ℂ R] (i : ι) (hi : p i * p i = p i)
    (hz : ∀ j k, j ≠ k → p j * p k = 0) (S : ι → R)
    (hs : ∀ j, j ≠ i → ∃ X Y, IsGraphIdempotent (p j) (p i) (S j) X Y) :
    ∃ f : Frame p (p i), f.x i = p i ∧ f.a i = p i ∧
      ∀ j, j ≠ i → IsPair (S j) (f.x j + f.x i) (f.a j + f.a i) := by
  have hex : ∀ j, ∃ X Y, X * p i = X ∧ p i * Y = Y ∧ X * Y = p j ∧ Y * X = p i ∧
      (j = i → X = p i ∧ Y = p i) ∧ (j ≠ i → IsPair (S j) (X + p i) (Y + p i)) := by
    intro j
    by_cases h : j = i
    · subst j
      exact ⟨p i, p i, hi, hi, hi, hi, fun _ => ⟨rfl, rfl⟩, fun n => (n rfl).elim⟩
    obtain ⟨X, Y, hg⟩ := hs j h
    exact ⟨X, Y, hg.right, hg.inverse_left, hg.mul, hg.inverse_mul, fun he => (h he).elim,
      fun _ => hg.pair hi (hz i j (Ne.symm h)) (hz j i h)⟩
  choose X Y h using hex
  have h0 := (h i).2.2.2.2.1 rfl
  refine ⟨⟨X, Y, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2.1,
    fun j => (h j).2.2.2.1, hz⟩, h0.1, h0.2, ?_⟩
  intro j hj
  change IsPair (S j) (X j + X i) (Y j + Y i)
  rw [h0.1, h0.2]
  exact (h j).2.2.2.2.2 hj

end Frame

end B0189.Incidence
