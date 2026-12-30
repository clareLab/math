module

public import B0192.Tree.EquivariantTransport

@[expose] public section

namespace B0192.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {U : Type*} [Group U]
  {d : U →* G} {W : T.V → Type*} [∀ x, AddCommGroup (W x)]

structure StabilizerAction (T : TreeAction G) (d : U →* G) (W : T.V → Type*)
    [∀ x, AddCommGroup (W x)] where
  act : ∀ (x : T.V) (u : U), d u • x = x → W x →+ W x
  one : ∀ x h m, act x 1 h m = m
  mul : ∀ x u v h k e m, act x (v * u) e m = act x v k (act x u h m)

namespace StabilizerAction

variable (P : StabilizerAction T d W) {r : T.V → T.V} (F : T.V → U)
  (hr : ∀ (u : U) (x y : T.V), d u • x = y → r x = r y)
  (hF : ∀ x, d (F x) • x = r x)

def move {a b : T.V} (hab : a = b) (u : U) (h : d u • a = b) : W a →+ W b := by
  subst b
  exact P.act a u h

theorem move_mul {a b c : T.V} (hab : a = b) (hbc : b = c) (u v : U)
    (h : d u • a = b) (k : d v • b = c) (e : d (v * u) • a = c) (m : W a) :
    P.move (hab.trans hbc) (v * u) e m = P.move hbc v k (P.move hab u h m) := by
  subst c b
  exact P.mul _ _ _ _ _ _ _

include hF in
theorem smul_representative {x y : T.V} (u : U) (h : d u • x = y) :
    d (F y * u * (F x)⁻¹) • r x = r y := by
  rw [map_mul, map_mul, map_inv, mul_smul, ← hF x, inv_smul_smul, mul_smul, h, hF]

def translate (u : U) {x y : T.V} (h : d u • x = y) : W (r x) →+ W (r y) :=
  P.move (hr u x y h) _ (smul_representative F hF u h)

theorem translate_mul (u v : U) {x y z : T.V} (h : d u • x = y) (k : d v • y = z)
    (e : d (v * u) • x = z) (m : W (r x)) :
    P.translate F hr hF (v * u) e m =
      P.translate F hr hF v k (P.translate F hr hF u h m) := by
  unfold translate
  have he : F z * v * (F y)⁻¹ * (F y * u * (F x)⁻¹) = F z * (v * u) * (F x)⁻¹ := by
    simp only [mul_assoc, inv_mul_cancel_left]
  have hm := P.move_mul (hr u x y h) (hr v y z k) _ _
    (smul_representative F hF u h) (smul_representative F hF v k)
    (by rw [he]; exact smul_representative F hF (v * u) e) m
  simpa only [he] using hm

theorem translate_id (u : U) (hu : u = 1) (x : T.V) (h : d u • x = x) (m : W (r x)) :
    P.translate F hr hF u h m = m := by
  subst u
  change P.act (r x) (F x * 1 * (F x)⁻¹) _ m = m
  have hh (t : U) (ht : t = 1) (k : d t • r x = r x) : P.act (r x) t k m = m := by
    subst t
    exact P.one _ _ _
  exact hh _ (by simp) _

def induce : T.FiberAction d (fun x => W (r x)) where
  act u x y h :=
    let k : d u⁻¹ • y = x := by rw [map_inv, ← h, inv_smul_smul]
    { toFun := P.translate F hr hF u h
      invFun := P.translate F hr hF u⁻¹ k
      left_inv := fun m => by
        rw [← P.translate_mul F hr hF u u⁻¹ h k (by simp)]
        exact P.translate_id F hr hF _ (inv_mul_cancel _) _ _ _
      right_inv := fun m => by
        rw [← P.translate_mul F hr hF u⁻¹ u k h (by simp)]
        exact P.translate_id F hr hF _ (mul_inv_cancel _) _ _ _
      map_add' := map_add _ }
  one x h m := P.translate_id F hr hF 1 rfl x h m
  mul u v _ _ _ h k e m := P.translate_mul F hr hF u v h k e m

end StabilizerAction

end B0192.TreeAction
