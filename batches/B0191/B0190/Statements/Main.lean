module

public import B0190.Statements.Criteria
public import B0190.Pictures.Colouring
public import B0187.Groups.Projective
public import B0187.Statements.Main
public import GroupApproximation.Leavitt.ElementaryRoots

@[expose] public section

namespace B0190.Statements

open B0062.Statements (EL HasPropertyT IsSofic IsLinearSofic)
open B0187 (ProjectiveElementaryGroup)
open B0187.Statements
open GroupApproximation (elementaryRoot)

universe u v w

def elementaryGenerators {R : Type u} [Ring R] (g : Fin 2 → R) :
    Fin 5 → B0187.ElementaryGroup 5 R :=
  ![elementaryRoot 0 1 (by decide) 1 *
      (elementaryRoot 3 2 (by decide) (g 0) * elementaryRoot 4 2 (by decide) (g 1)),
    elementaryRoot 1 2 (by decide) 1, elementaryRoot 2 3 (by decide) 1,
    elementaryRoot 3 4 (by decide) 1, elementaryRoot 4 0 (by decide) 1]

def HasUniformSeparation (k : Type w) [Field k] (H : Type u) [Group H] : Prop :=
  ∀ c : ℝ, c < 1 / 3 → ∀ (F : Finset H) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : H → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h)).val - (θ g).val * (θ h).val).rank : ℝ) ≤ ε * n) ∧
      ∀ g ∈ F, g ≠ 1 → c * n ≤ (((θ g).val - 1).rank : ℝ)

def HasJointEmbeddings (k : Type w) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) : Prop :=
  ∃ (D : Type w) (_ : Ring D) (r : RankFunction D) (f : ∀ j, G j →* Dˣ)
    (B : Type w) (_ : Ring B) (i : B →+* D) (b : Bˣ)
    (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
    Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
    r.IsUnique ∧ r.IsFaithful ∧ IsMatrixRealizable k r ∧ IsRegularSubring i r ∧
    HasSameCentre i ∧ IsDyadicMatrixCompletion i ∧ Nonempty (S ≃* ProjectiveElementaryGroup D) ∧
    Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
    (∃ t : Fin 5 → S, Subgroup.closure (Set.range t) = ⊤) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ π : EL 5 (FreeAlgebra ℤ (Fin m)) →* S, Function.Surjective π) ∧
    IsRankMetric k S e ∧ ¬ IsSofic S ∧ ¬ IsSofic Dˣ ∧ ¬ IsSofic Bˣ ∧
    IsLinearSofic k Dˣ ∧ IsLinearSofic k Bˣ ∧
    ∀ j, Function.Injective (f j) ∧
      (∀ g h, r 1 1 (Matrix.of fun _ _ => (f j g).val - (f j h).val) = d j g h) ∧
      (∀ g, ∃ a : Bˣ, Units.map i.toMonoidHom (a * b * a⁻¹ * b⁻¹) = f j g) ∧
      Function.Injective (ι j) ∧
      ∀ g h, 8 / 25 * d j g h ≤ e (ι j g) (ι j h) ∧ e (ι j g) (ι j h) ≤ 2 / 5 * d j g h

/-- R0507 Soficity of picture products: take any semigroup presentation by indexed relations between
  nonempty words (repetitions and self-relations allowed, each with a distinct formal inverse) and a
  group per letter. Multiply labels top to bottom in concatenation and dipole reduction.
  Reachability uses rewrites in either direction and permits arbitrary permutations for symmetric
  products, cyclic shifts for annular ones and no rearrangements for planar ones. A word is
  reachable from another iff a picture in the chosen geometry connects them. In each geometry the
  picture product at any word is sofic iff all letter groups occurring in reachable words are sofic.
  Likewise for linear soficity over each field. A sofic product is linear sofic over every field.
  Trivial letter groups give sofic products, including all symmetric diagram groups. The empty word
  gives the trivial group. For each reachable word, an isomorphism of the ambient symmetric picture
  products from that word to the original one restricts to an isomorphism of the chosen products.
  Composing straight labelling with this restriction embeds the direct product of the letter groups
  over the positions of the reachable word. For any field k, group G linear sofic over k, c < 1/3,
  finite F ⊆ G and ε > 0, some map θ from G to GL_n(k), n ≥ 1, fixes 1 and has normalized rank
  defect ≤ ε on F × F and rank(θ(g) − I) ≥ cn for g ∈ F ∖ {1} -/
def PictureProductCriterion : Prop :=
  (∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (IsSofic (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → IsSofic (G x)) ∧
    (∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → IsLinearSofic k (G x)) ∧
    (IsSofic (pictureProduct P G g a) →
      ∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a)) ∧
    IsSofic (pictureProduct P (fun _ => Unit) g a) ∧
    Subsingleton (pictureProduct P G g []) ∧
    (∀ b, ReachableWord P g a b ↔ ∃ Δ : Diagram P G a b, Δ.Readable g) ∧
    ∀ b, ReachableWord P g a b →
      ∃ (E : DiagramGroup P G b ≃* DiagramGroup P G a)
        (e : pictureProduct P G g b ≃* pictureProduct P G g a),
        (∀ x : pictureProduct P G g b, E x.val = (e x).val) ∧
        Function.Injective (e.toMonoidHom.comp (Diagram.straightHom P G b g))) ∧
  ∀ (k : Type w) [Field k] (H : Type v) [Group H], IsLinearSofic k H → HasUniformSeparation k H

/-- R0508 Finite quotients and local embeddings of picture products: in R0507, residual finiteness
  and local embeddability into finite groups each pass from the product to all letter groups
  occurring in reachable words. Either property implies soficity and linear soficity over every
  field. With length-preserving relations both transfers are equivalences. Suppose the relations
  preserve length and the product at w in geometry g is residually finite. On each finite subset of
  this product some homomorphism from the ambient symmetric picture product with the same letter
  groups to a finite group is injective. For every reduced symmetric (w,w)-picture that is
  nontrivial in the ambient group and whose edge letters each occur in some word reachable from w in
  geometry g, there are finite quotients Qₑ of the respective letter groups preserving nontriviality
  of the edge labels and a permutation action of the ambient group on (∑ₑ |Qₑ|)^|w| points detecting
  the picture -/
def FiniteApproximation : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (∀ c x, ReachableWord P g a c → x ∈ c →
      (Group.ResiduallyFinite (pictureProduct P G g a) → Group.ResiduallyFinite (G x)) ∧
      (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) →
        IsLocallyEmbeddableInFiniteGroups (G x))) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) ∨
      IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) →
      IsSofic (pictureProduct P G g a) ∧
      ∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G g a)) ∧
    ((∀ r, (P.lhs r).length = (P.rhs r).length) →
    (Group.ResiduallyFinite (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → Group.ResiduallyFinite (G x)) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) →
      ∀ F : Finset (pictureProduct P G g a),
        ∃ (H : Type (max u v)) (_ : Group H) (_ : Finite H) (f : DiagramGroup P G a →* H),
          Set.InjOn (fun x : pictureProduct P G g a => f x.val) F) ∧
    (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → IsLocallyEmbeddableInFiniteGroups (G x)) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) →
      ∀ L : Diagram P G a a, IsReducedLoop g L →
        ∃ (U : ∀ s : L.Edge, FiniteIndexNormalSubgroup (G (L.label s).1))
          (X : Type v) (_ : Finite X) (f : DiagramGroup P G a →* Equiv.Perm X),
          (∀ s, QuotientGroup.mk' (U s).toSubgroup (L.label s).2 = 1 ↔ (L.label s).2 = 1) ∧
          Nat.card X = (∑ s, Nat.card (G (L.label s).1 ⧸ (U s).toSubgroup)) ^ a.length ∧
          f (PresentedGroup.of L) ≠ 1))

/-- R0509 Common nonsofic targets for linear sofic groups: for every field k and sequence of
  countable groups with rank metrics as in R0494, the embeddings of R0494 and R0495 can be chosen
  together with S ≃ EL₅(D)/Z(EL₅(D)). S has at most five generators. S, Dˣ and Bˣ are nonsofic, Dˣ
  and Bˣ are linear sofic over k and B ⊆ D has the centre and dyadic matrix properties of R0491. For
  groups linear sofic over k one can choose the same input metrics for both with separation at least
  1/3 from the identity. For any unital ring R generated by a, b, every quotient of EL₅(R) is
  generated by the images of x₀₁(1)x₃₂(a)x₄₂(b), x₁₂(1), x₂₃(1), x₃₄(1), x₄₀(1), where xᵢⱼ(t) = I +
  tEᵢⱼ. For a sequence of countable picture products as in R0507 such metrics and embeddings exist
  iff all their reachable letter groups are linear sofic over k -/
def JointEmbeddings : Prop :=
  CommonEmbedding.{u,w} HasJointEmbeddings ∧
  (∀ (R : Type w) [Ring R] (g : Fin 2 → R), Subring.closure (Set.range g) = ⊤ →
    ∀ (S : Type u) [Group S] (π : B0187.ElementaryGroup 5 R →* S), Function.Surjective π →
      Subgroup.closure (Set.range (π ∘ elementaryGenerators g)) = ⊤) ∧
  ∀ (k : Type w) [Field k] (α : ℕ → Type u) (P : ∀ j, Presentation (α j))
    (G : ∀ j, α j → Type v) [∀ j x, Group (G j x)]
    (g : ℕ → Geometry) (a : ∀ j, List (α j)),
    (∀ j r, (P j).lhs r ≠ [] ∧ (P j).rhs r ≠ []) →
    let H := fun j => ↥(pictureProduct (P j) (G j) (g j) (a j))
    (∀ j, Countable (H j)) →
    ((∃ d : ∀ j, H j → H j → ℝ, (∀ j, IsRankMetric k (H j) (d j) ∧
        ∀ x, x ≠ 1 → 1 / 3 ≤ d j x 1) ∧ HasJointEmbeddings k H d) ↔
      ∀ j c x, ReachableWord (P j) (g j) (a j) c → x ∈ c → IsLinearSofic k (G j x))

end B0190.Statements
