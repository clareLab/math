module

public import B0196.Squier.Paths
public import B0196.Wreath.Lift

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory

noncomputable section

namespace Squier

theorem comp_eqToHom_of_heq {C : Type*} [Category C] {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') : f ≫ eqToHom hY = eqToHom hX ≫ f' := by
  subst hX hY
  rw [eq_of_heq h, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

theorem conj_of_mul_eq {H : Type*} [Group H] {s c d : H} (h : c * s = s * d) :
    s⁻¹ * c * s⁻¹⁻¹ = d := by
  rw [inv_inv, mul_assoc, h, inv_mul_cancel_left]

theorem zpow_conj_natCast {H : Type*} [Group H] (t c : H) (k : ℕ) :
    t ^ (k : ℤ) * c * (t ^ (k : ℤ))⁻¹ = t ^ k * c * (t ^ k)⁻¹ := by
  rw [zpow_natCast]

theorem pow_conj_of {H : Type*} [Group H] (t : H) (f : ℕ → H)
    (h : ∀ k, t * f k * t⁻¹ = f (k + 1)) (m : ℕ) : t ^ m * f 0 * (t ^ m)⁻¹ = f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← h, ← ih]
    group

theorem commute_conj_of {H A : Type*} [Group H] (t : H) (φ : ℕ → A → H)
    (hconj : ∀ m a, t ^ m * φ 0 a * (t ^ m)⁻¹ = φ m a)
    (hcomm : ∀ k, 1 ≤ k → ∀ a b, Commute (φ 0 a) (φ k b)) (a b : A) (m : ℤ) (hm : m ≠ 0) :
    Commute (φ 0 a) (t ^ m * φ 0 b * (t ^ m)⁻¹) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, hconj]
    exact hcomm k (by omega) a b
  · rw [← Commute.conj_iff (t ^ k)]
    have e : t ^ k * (t ^ (-(k : ℤ)) * φ 0 b * (t ^ (-(k : ℤ)))⁻¹) * (t ^ k)⁻¹ = φ 0 b := by
      rw [zpow_neg, zpow_natCast]
      group
    rw [e, hconj]
    exact (hcomm k (by omega) b a).symm

abbrev squierVertexGroup {α : Type*} (P : Presentation α) (G : α → Type*) [∀ s, Group (G s)]
    (w : List α) : Type _ :=
  squierObject P G w ⟶ squierObject P G w

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

variable (Q x z v) in
def leftEdgeInv :
    squierObject (wreathPresentation Q x z v) G ([x] ++ v) ⟶
      squierObject (wreathPresentation Q x z v) G [x] :=
  inv (leftEdge Q x z v)

@[reassoc]
theorem leftEdge_comp_inv : leftEdge Q x z v (G := G) ≫ leftEdgeInv Q x z v = 𝟙 _ :=
  IsIso.hom_inv_id _

@[reassoc]
theorem leftEdgeInv_comp : leftEdgeInv Q x z v (G := G) ≫ leftEdge Q x z v = 𝟙 _ :=
  IsIso.inv_hom_id _

@[reassoc]
theorem rmap_leftEdgeInv_comp (s : List α) :
    rmap s (leftEdgeInv Q x z v (G := G)) ≫ rmap s (leftEdge Q x z v) = 𝟙 _ := by
  rw [← rmap_comp, leftEdgeInv_comp, rmap_id]

variable (x z) in
def reductionHom :
    squierVertexGroup Q G v →* squierVertexGroup (wreathPresentation Q x z v) G [x] where
  toFun L := leftEdge Q x z v ≫ lmap [x] (imap L) ≫ leftEdgeInv Q x z v
  map_one' := by
    change leftEdge Q x z v ≫ lmap [x] (imap (𝟙 _)) ≫ leftEdgeInv Q x z v = 𝟙 _
    rw [imap_id, lmap_id, Category.id_comp, leftEdge_comp_inv]
  map_mul' L L' := by
    change leftEdge Q x z v ≫ lmap [x] (imap (L ≫ L')) ≫ leftEdgeInv Q x z v =
      (leftEdge Q x z v ≫ lmap [x] (imap L) ≫ leftEdgeInv Q x z v) ≫
        (leftEdge Q x z v ≫ lmap [x] (imap L') ≫ leftEdgeInv Q x z v)
    rw [imap_comp, lmap_comp]
    simp only [Category.assoc, leftEdgeInv_comp_assoc]

variable (Q x z v) in
def liftHom : squierVertexGroup (wreathPresentation Q x z v) G [x] →*
    squierVertexGroup (wreathPresentation Q x z v) G [x] where
  toFun T := leftEdge Q x z v ≫ rmap v T ≫ leftEdgeInv Q x z v
  map_one' := by
    change leftEdge Q x z v ≫ rmap v (𝟙 _) ≫ leftEdgeInv Q x z v = 𝟙 _
    rw [rmap_id, Category.id_comp, leftEdge_comp_inv]
  map_mul' T T' := by
    change leftEdge Q x z v ≫ rmap v (T ≫ T') ≫ leftEdgeInv Q x z v =
      (leftEdge Q x z v ≫ rmap v T ≫ leftEdgeInv Q x z v) ≫
        (leftEdge Q x z v ≫ rmap v T' ≫ leftEdgeInv Q x z v)
    rw [rmap_comp]
    simp only [Category.assoc, leftEdgeInv_comp_assoc]

variable (Q x z v) in
def zHom : squierVertexGroup (wreathPresentation Q x z v) G [x] →*
    squierVertexGroup (wreathPresentation Q x z v) G ([x] ++ [z]) where
  toFun T := rmap [z] T
  map_one' := rmap_id _ _
  map_mul' T T' := rmap_comp _ T T'

variable (Q x z v) in
def liftIter : ℕ → (squierVertexGroup (wreathPresentation Q x z v) G [x] →*
    squierVertexGroup (wreathPresentation Q x z v) G [x])
  | 0 => MonoidHom.id _
  | k + 1 => (liftHom Q x z v).comp (liftIter k)

variable (x z) in
def coordinate (k : ℕ) :
    squierVertexGroup Q G v →* squierVertexGroup (wreathPresentation Q x z v) G ([x] ++ [z]) :=
  (zHom Q x z v).comp ((liftIter Q x z v k).comp (reductionHom x z))

variable (Q x z v) in
def shiftLoop : squierVertexGroup (wreathPresentation Q x z v) G ([x] ++ [z]) :=
  lmap [x] (rightEdge Q x z v) ≫ eqToHom (congrArg _ (List.append_assoc [x] v [z]).symm) ≫
    rmap [z] (leftEdgeInv Q x z v)

theorem commute_reductionHom_liftHom (a : squierVertexGroup Q G v)
    (S : squierVertexGroup (wreathPresentation Q x z v) G [x]) :
    Commute (reductionHom x z a) (liftHom Q x z v S) := by
  change (leftEdge Q x z v ≫ lmap [x] (imap a) ≫ leftEdgeInv Q x z v) ≫
      (leftEdge Q x z v ≫ rmap v S ≫ leftEdgeInv Q x z v) =
    (leftEdge Q x z v ≫ rmap v S ≫ leftEdgeInv Q x z v) ≫
      (leftEdge Q x z v ≫ lmap [x] (imap a) ≫ leftEdgeInv Q x z v)
  simp only [Category.assoc, leftEdgeInv_comp_assoc]
  rw [reassoc_of% (interchange S (imap (x := x) (z := z) (v := v) a))]

theorem zHom_mul_shiftLoop (S : squierVertexGroup (wreathPresentation Q x z v) G [x]) :
    zHom Q x z v S * shiftLoop Q x z v = shiftLoop Q x z v * zHom Q x z v (liftHom Q x z v S) := by
  change rmap [z] S ≫ (lmap [x] (rightEdge Q x z v) ≫
      eqToHom (congrArg _ (List.append_assoc [x] v [z]).symm) ≫
        rmap [z] (leftEdgeInv Q x z v)) =
    (lmap [x] (rightEdge Q x z v) ≫ eqToHom (congrArg _ (List.append_assoc [x] v [z]).symm) ≫
        rmap [z] (leftEdgeInv Q x z v)) ≫
      rmap [z] (leftEdge Q x z v ≫ rmap v S ≫ leftEdgeInv Q x z v)
  rw [rmap_comp, rmap_comp]
  simp only [Category.assoc, rmap_leftEdgeInv_comp_assoc]
  rw [reassoc_of% (interchange S (rightEdge Q x z v)), reassoc_of% (comp_eqToHom_of_heq
    (congrArg (squierObject (wreathPresentation Q x z v) G) (List.append_assoc [x] v [z]).symm)
    (congrArg (squierObject (wreathPresentation Q x z v) G) (List.append_assoc [x] v [z]).symm)
    (rmap_rmap [z] v S).symm)]

theorem conj_coordinate (k : ℕ) (a : squierVertexGroup Q G v) :
    (shiftLoop Q x z v (G := G))⁻¹ * coordinate x z k a * ((shiftLoop Q x z v (G := G))⁻¹)⁻¹ =
      coordinate x z (k + 1) a :=
  conj_of_mul_eq (zHom_mul_shiftLoop (liftIter Q x z v k (reductionHom x z a)))

theorem pow_conj_coordinate (m : ℕ) (a : squierVertexGroup Q G v) :
    (shiftLoop Q x z v (G := G))⁻¹ ^ m * coordinate x z 0 a *
      ((shiftLoop Q x z v (G := G))⁻¹ ^ m)⁻¹ = coordinate x z m a :=
  pow_conj_of _ (fun k => coordinate x z k a) (fun k => conj_coordinate k a) m

theorem commute_coordinate {k : ℕ} (hk : 1 ≤ k) (a b : squierVertexGroup Q G v) :
    Commute (coordinate x z 0 a) (coordinate x z k b) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (commute_reductionHom_liftHom a (liftIter Q x z v j (reductionHom x z b))).map
    (zHom Q x z v)

theorem commute_conj_coordinate (a b : squierVertexGroup Q G v) (m : ℤ) (hm : m ≠ 0) :
    Commute (coordinate x z 0 a)
      ((shiftLoop Q x z v (G := G))⁻¹ ^ m * coordinate x z 0 b *
        ((shiftLoop Q x z v (G := G))⁻¹ ^ m)⁻¹) :=
  commute_conj_of _ (fun k a => coordinate x z k a) (fun m a => pow_conj_coordinate m a)
    (fun _ hk a b => commute_coordinate hk a b) a b m hm

variable (x z) in
def wreathHom : restrictedWreath (squierVertexGroup Q G v) →*
    squierVertexGroup (wreathPresentation Q x z v) G ([x] ++ [z]) :=
  restrictedWreath.lift (φ := coordinate x z 0) (τ := (shiftLoop Q x z v (G := G))⁻¹)
    (fun a b m hm => commute_conj_coordinate a b m hm)

theorem wreathHom_single_one (a : squierVertexGroup Q G v) :
    wreathHom x z (restrictedWreath.single 1 a) = coordinate x z 0 a :=
  restrictedWreath.lift_single_one _ a

theorem wreathHom_shift :
    wreathHom x z (G := G) (Q := Q) (v := v) restrictedWreath.shift = (shiftLoop Q x z v)⁻¹ :=
  restrictedWreath.lift_shift _

theorem wreathHom_single (k : ℕ) (a : squierVertexGroup Q G v) :
    wreathHom x z (restrictedWreath.single (Multiplicative.ofAdd (k : ℤ)) a) =
      coordinate x z k a := by
  exact (restrictedWreath.lift_single _ _ _).trans
    ((restrictedWreath.conjugates_apply _ _ _ _).trans
      ((zpow_conj_natCast _ _ k).trans (pow_conj_coordinate k a)))

end Squier

end

end B0196
