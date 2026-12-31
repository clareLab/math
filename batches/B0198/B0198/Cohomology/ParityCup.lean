module

public import B0198.Cohomology.TameSplitting
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [AddCommGroup A] {φ τ : Q} {q : ℕ} {u v : Q → ℕ}

theorem TameParity.smul_mul (hq : Odd q) (eq : φ * τ = τ ^ q * φ)
    (coords : HasTameCoordinates φ τ) (h : TameParity φ τ u v) (h2 : ∀ a : A, a + a = 0)
    (x : A) (g l : Q) :
    u (g * l) • x = u g • x + u l • x ∧ v (g * l) • x = v g • x + v l • x := by
  have extend (f : Q → ℕ) (hf : IsLocallyConstant f)
      (e : ∀ a b i j : ℕ, f (τ ^ a * φ ^ b * (τ ^ i * φ ^ j)) • x =
        f (τ ^ a * φ ^ b) • x + f (τ ^ i * φ ^ j) • x) :
      f (g * l) • x = f g • x + f l • x := by
    have hf' := hf.comp (fun n => n • x)
    refine tame_ext coords (hf'.comp_continuous (continuous_id.mul (continuous_const (y := l))))
      (hf'.add (IsLocallyConstant.const (f l • x))) (fun a b => ?_) g
    refine tame_ext coords (hf'.comp_continuous
      ((continuous_const (y := τ ^ a * φ ^ b)).mul continuous_id))
      ((IsLocallyConstant.const (f (τ ^ a * φ ^ b) • x)).add hf') (e a b) l
  have modtwo (n : ℕ) : (n % 2) • x = n • x := by
    have t := congrArg (fun r : ℕ => r • x) (Nat.mod_add_div n 2)
    simpa only [add_smul, mul_smul, two_smul, h2, add_zero] using t
  have prod (a b i j : ℕ) : τ ^ a * φ ^ b * (τ ^ i * φ ^ j) =
      τ ^ (a + q ^ b * i) * φ ^ (b + j) := by
    rw [mul_assoc, ← mul_assoc (φ ^ b), tame_powers eq, pow_add, pow_add]
    simp only [mul_assoc]
  constructor
  · apply extend u h.1
    intro a b i j
    rw [prod, (h.2.2 _ _).1, (h.2.2 _ _).1, (h.2.2 _ _).1, modtwo, modtwo, modtwo, add_smul]
  · apply extend v h.2.1
    intro a b i j
    rw [prod, (h.2.2 _ _).2, (h.2.2 _ _).2, (h.2.2 _ _).2, modtwo, modtwo, modtwo,
      add_smul, mul_smul, odd_smul_eq h2 (hq.pow : Odd (q ^ b))]

theorem parity_cup (hq : Odd q) (eq : φ * τ = τ ^ q * φ)
    (coords : HasTameCoordinates φ τ) (h : TameParity φ τ u v) (h2 : ∀ a : A, a + a = 0)
    (x : A) :
    let c := fun g l => u g • v l • x
    CentralCocycle c ∧ relationError φ τ q c = x := by
  intro c
  constructor
  · refine ⟨((h.1.comp_continuous continuous_fst).prodMk
      (h.2.1.comp_continuous continuous_snd)).comp (fun p => p.1 • p.2 • x), ?_⟩
    intro g l k
    unfold c
    rw [(h.smul_mul hq eq coords h2 _ g l).1, (h.smul_mul hq eq coords h2 _ l k).2, smul_add]
    abel
  · have t (r : ℕ) : u (τ ^ r) = 0 := by simpa using (h.2.2 r 0).1
    have e : u 1 = 0 := by simpa using t 0
    have a : u φ = 1 := by simpa using (h.2.2 0 1).1
    have b : v τ = 1 := by simpa using (h.2.2 1 0).2
    simp [relationError, c, t, e, a, b]

theorem parity_representative [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hq : Odd q) (eq : φ * τ = τ ^ q * φ) (coords : HasTameCoordinates φ τ)
    (h : TameParity φ τ u v) (h2 : ∀ a : A, a + a = 0)
    {c : Q → Q → A} (hc : CentralCocycle c) :
    CentralBoundary (fun g l => c g l - u g • v l • relationError φ τ q c) := by
  obtain ⟨r, s, hr, hs, e, hb⟩ := (tameSplitting Q A φ τ q hq eq coords h2 c hc).1
  have er : r = u := funext (tame_ext coords hr h.1
    (fun a b => (e a b).1.trans (h.2.2 a b).1.symm))
  have es : s = v := funext (tame_ext coords hs h.2.1
    (fun a b => (e a b).2.trans (h.2.2 a b).2.symm))
  rwa [er, es] at hb

end B0198.Cohomology
