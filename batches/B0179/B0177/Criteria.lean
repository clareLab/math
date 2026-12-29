module

public import B0177.Statements.Main

@[expose] public section

namespace B0177

universe u v

namespace Criteria

def AlgebraRankRegular : Prop :=
  ∀ (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] (r : SylvesterRank A),
    ∃ (U : Type u) (_ : Ring U) (_ : Algebra k U) (s : SylvesterRank U) (f : A →ₐ[k] U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f.toRingHom s

def RegularRankCriterion : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    r.IsRegular ↔ ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)

def FaithfulRegularRealization : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R), r.IsRegular →
    ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f s ∧ (Countable R → Countable U) ∧
      ∀ d : ℕ, 0 < d → (∀ (m n : ℕ) (A : RM R m n), ∃ z : ℤ, (d : ℝ) * r.rank A = z) →
        ∀ (m n : ℕ) (B : RM U m n), ∃ z : ℤ, (d : ℝ) * s.rank B = z

def EpicRegularEnvelope : Prop :=
  ∀ (R U₁ U₂ : Type u) [Ring R] [Ring U₁] [Ring U₂] (r : SylvesterRank R)
    (s₁ : SylvesterRank U₁) (s₂ : SylvesterRank U₂) (f₁ : R →+* U₁) (f₂ : R →+* U₂),
    IsVonNeumannRegular U₁ → IsVonNeumannRegular U₂ → s₁.IsFaithful → s₂.IsFaithful →
    r.InducedBy f₁ s₁ → r.InducedBy f₂ s₂ → IsRingEpi f₁ →
    (∃! g : U₁ →+* U₂, g.comp f₁ = f₂) ∧
      ∀ g : U₁ →+* U₂, g.comp f₁ = f₂ →
        Function.Injective g ∧ s₁.InducedBy g s₂ ∧ (IsRingEpi f₂ → Function.Bijective g)

def EpiPreservesInvolution : Prop :=
  ∀ (R U₁ U₂ : Type u) [Ring R] [StarRing R] [Ring U₁] [StarRing U₁] [Ring U₂] [StarRing U₂]
    (f₁ : R →+* U₁) (f₂ : R →+* U₂), IsRingEpi f₁ →
    (∀ x, f₁ (star x) = star (f₁ x)) → (∀ x, f₂ (star x) = star (f₂ x)) →
    ∀ g : U₁ →+* U₂, g.comp f₁ = f₂ → ∀ y, g (star y) = star (g y)

def NonfaithfulEnvelopes : Prop :=
  ∃ (r : SylvesterRank (ℚ × ℚ)) (s : SylvesterRank ℚ),
    (∀ (m n : ℕ) (M : RM (ℚ × ℚ) m n), r.rank M = ((M.map Prod.fst).rank : ℝ)) ∧
    (∀ (m n : ℕ) (M : RM ℚ m n), s.rank M = (M.rank : ℝ)) ∧
    s.IsFaithful ∧ r.InducedBy (RingHom.fst ℚ ℚ) s ∧ r.InducedBy (RingHom.id (ℚ × ℚ)) r ∧
    IsVonNeumannRegular ℚ ∧ IsVonNeumannRegular (ℚ × ℚ) ∧
    IsRingEpi (RingHom.fst ℚ ℚ) ∧ IsRingEpi (RingHom.id (ℚ × ℚ)) ∧
    ¬ ∃ g : ℚ →+* ℚ × ℚ, g.comp (RingHom.fst ℚ ℚ) = RingHom.id (ℚ × ℚ)

def RegularRankMatrixTest : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    (∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f s) ↔
    ∀ n : ℕ, r.SatisfiesMatrixTest n

def MatrixTestSharpSize : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : SylvesterRank (ZMod (p ^ 2)),
    (∀ (m n : ℕ) (M : RM (ZMod (p ^ 2)) m n),
      r.rank M = Real.log (Nat.card (Set.range M.mulVec)) / (2 * Real.log p)) ∧
    IsLeast {n : ℕ | ¬ r.SatisfiesMatrixTest n} (2 ^ (p + 1) - 1)

def RankConditionIffSylvesterRank : Prop :=
  ∀ (R : Type u) [Ring R], RankCondition R ↔ Nonempty (SylvesterRank R)

def StablyFiniteSylvesterRank : Prop :=
  ∀ (R : Type u) [Ring R] [Nontrivial R] [IsStablyFiniteRing R], Nonempty (SylvesterRank R)

def RankConditionIffRegularTarget : Prop :=
  ∀ (R : Type u) [Ring R], RankCondition R ↔
    ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ Nonempty (R →+* U)

def SimpleRingRegularEmbedding : Prop :=
  ∀ (R : Type u) [Ring R] [IsSimpleRing R], RankCondition R →
    ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ Function.Injective f

def ProjectiveStateExtension : Prop :=
  ∀ (R : Type u) [Ring R] (χ : ProjectiveState R),
    ∃ r : SylvesterRank R, ∀ (n : ℕ) (e : RM R n n), e * e = e → r.rank e = χ.val e

def RegularProjectiveStateExtension : Prop :=
  ∀ (R : Type u) [Ring R] (χ : ProjectiveState R),
    ∃ r : SylvesterRank R, r.IsRegular ∧ ∀ (n : ℕ) (e : RM R n n), e * e = e → r.rank e = χ.val e

def RegularRankBelow : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    ∃ s : SylvesterRank R, s.IsRegular ∧ (∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ r.rank A) ∧
      ∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = r.rank e

end Criteria

end B0177

namespace B0177

universe u

namespace RankProfile

abbrev Profile (N : ℕ) := Finset (Fin N) → ℝ


variable {N : ℕ}

def columns {R : Type u} [Ring R] {m : ℕ} {n : Fin N → ℕ}
    (A : ∀ i, RM R m (n i)) (S : Finset (Fin N)) :
    Matrix (Fin m) (Σ i, Fin (n i)) R :=
  Matrix.of fun j p => if p.1 ∈ S then A p.1 j p.2 else 0

noncomputable def profile {R : Type u} [Ring R] (r : SylvesterRank R) {m : ℕ}
    {n : Fin N → ℕ} (A : ∀ i, RM R m (n i)) : Profile N :=
  fun S => r.rank ((columns A S).submatrix id (Fintype.equivFin _).symm)

def IsPolymatroid (h : Profile N) : Prop :=
  h ∅ = 0 ∧ (∀ S T, S ⊆ T → h S ≤ h T) ∧
    ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T

def regularProfiles (N : ℕ) : Set (Profile N) :=
  {h | ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (m : ℕ) (e : Fin N → RM U m m),
    IsVonNeumannRegular U ∧ s.IsFaithful ∧ (∀ i, e i * e i = e i) ∧
      h = profile s (n := fun _ => m) e}

def realizableProfiles (N : ℕ) : Set (Profile N) :=
  {h | ∃ (R : Type u) (_ : Ring R) (r : SylvesterRank R) (m : ℕ) (n : Fin N → ℕ)
    (A : ∀ i, RM R m (n i)), r.IsRegular ∧ h = profile r A}

end RankProfile

namespace Criteria

open RankProfile

def MatrixRankPolymatroid : Prop :=
  ∀ (R : Type u) [Ring R] (r : SylvesterRank R) (N m : ℕ) (n : Fin N → ℕ)
    (A : ∀ i, RM R m (n i)), IsPolymatroid (profile r A)

def RegularRankProfiles : Prop :=
  ∀ N : ℕ, realizableProfiles.{u} N = regularProfiles.{u} N

end Criteria

end B0177
