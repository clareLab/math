module

public import B0192.GraphRing.FiberRepresentation
public import B0192.GraphRing.VertexConjugation
public import B0192.Tree.InducedAction
public import B0192.Tree.EdgeOrbit

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct

open MulAction

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {W : T.V → Type*} [∀ x, AddCommGroup (W x)]

def stabilizerElement (T : TreeAction G) (x : T.V) (u : X.homogeneousUnits ⊤)
    (h : X.totalDegree u • x = x) : X.sub (stabilizer G x) :=
  ⟨X.homogeneousValue u, by
    rw [X.homogeneousValue_eq]
    exact mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub h)⟩

def stabilizerAction (p : ∀ v, (i v).D →+* AddMonoid.End (W v)) :
    T.StabilizerAction X.totalDegree W where
  act x u h := p x ((i x).map (X.stabilizerElement T x u h))
  one x h m := by
    have he : X.stabilizerElement T x 1 h = 1 := Subtype.ext rfl
    rw [he, map_one, map_one]
    rfl
  mul x u v h k e m := by
    have he : X.stabilizerElement T x (v * u) e =
        X.stabilizerElement T x v k * X.stabilizerElement T x u h := Subtype.ext rfl
    rw [he, map_mul, map_mul]
    rfl

def vertexLift (T : TreeAction G) (x : T.V) : X.homogeneousUnits ⊤ :=
  X.lift ⊤ ⟨(transporter G x)⁻¹, Subgroup.mem_top _⟩

theorem inv_transporter_smul (T : TreeAction G) (x : T.V) :
    (transporter G x)⁻¹ • x = orbitRep G x :=
  inv_smul_eq_iff.mpr (transporter_smul x).symm

theorem vertexLift_smul (T : TreeAction G) (x : T.V) :
    X.totalDegree (X.vertexLift T x) • x = orbitRep G x := by
  change (X.degree ⊤ (X.lift ⊤ _) : G) • x = _
  rw [X.degree_lift]
  exact inv_transporter_smul T x

def vertexAction (p : ∀ v, (i v).D →+* AddMonoid.End (W v)) :
    T.FiberAction X.totalDegree (fun x => W (orbitRep G x)) :=
  (X.stabilizerAction (i := i) p).induce (X.vertexLift T)
    (fun u x _ h => h ▸ (orbitRep_smul (X.totalDegree u) x).symm) (X.vertexLift_smul T)

theorem vertexAction_fixed (p : ∀ v, (i v).D →+* AddMonoid.End (W v))
    (x : T.V) (u : X.homogeneousUnits ⊤) (h : X.totalDegree u • x = x)
    (s : X.sub (stabilizer G x)) (hs : s.val = X.homogeneousValue u) (m) :
    (X.vertexAction (i := i) p).act u h m =
      p (orbitRep G x) ((i (orbitRep G x)).map
        (X.stabilizerConjugation T (inv_transporter_smul T x) s)) m := by
  let v := X.vertexLift T x
  have he : X.totalDegree (v * u * v⁻¹) • orbitRep G x = orbitRep G x := by
    have hv : X.totalDegree v • x = orbitRep G x := X.vertexLift_smul T x
    rw [map_mul, map_mul, map_inv, mul_smul, ← hv, inv_smul_smul, mul_smul, h]
  have ha : X.stabilizerElement T _ _ he =
      X.stabilizerConjugation T (inv_transporter_smul T x) s := by
    apply Subtype.ext
    change X.homogeneousValue (v * u * v⁻¹) =
      (X.unit (transporter G x)⁻¹ : X.R) * s.val * ((X.unit (transporter G x)⁻¹)⁻¹ : X.Rˣ)
    rw [hs]
    rfl
  rw [← ha]
  rfl

end B0192.CrossedProduct

end
