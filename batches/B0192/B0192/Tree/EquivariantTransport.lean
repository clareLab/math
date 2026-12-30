module

public import B0192.Tree.Transport
public import B0192.Propositions

@[expose] public section

namespace B0192.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {U : Type*} [Group U]
  {d : U →* G} {W : T.V → Type*} [∀ x, AddCommGroup (W x)]

structure FiberAction (T : TreeAction G) (d : U →* G) (W : T.V → Type*)
    [∀ x, AddCommGroup (W x)] where
  act : ∀ (u : U) {x y : T.V}, d u • x = y → W x ≃+ W y
  one : ∀ (x : T.V) (h : d 1 • x = x) (m : W x), act 1 h m = m
  mul : ∀ (u v : U) {x y z : T.V} (h : d u • x = y) (k : d v • y = z)
    (e : d (v * u) • x = z) (m : W x), act (v * u) e m = act v k (act u h m)

namespace FiberAction

variable (L : FiberAction T d W) {A : Type*} (s t : A → T.V) (B : ∀ a, W (s a) ≃+ W (t a))

def IsTranslate {x y : T.V} (R : W x ≃+ W y) : Prop :=
  ∃ (a : A) (u : U) (h : d u • s a = x) (k : d u • t a = y),
    ∀ m, R (L.act u h m) = L.act u k (B a m)

theorem exists_translate {x y : T.V} (a : A) (u : U) (h : d u • s a = x)
    (k : d u • t a = y) : ∃ R : W x ≃+ W y, L.IsTranslate s t B R := by
  refine ⟨(L.act u h).symm.trans ((B a).trans (L.act u k)), a, u, h, k, fun m => ?_⟩
  simp

theorem translate_unique
    (hs : ∀ a b (g : G), g • s a = s b → g • t a = t b → a = b)
    (hc : ∀ a u (h : d u • s a = s a) (k : d u • t a = t a) m,
      B a (L.act u h m) = L.act u k (B a m))
    {x y : T.V} {P Q : W x ≃+ W y} (hp : L.IsTranslate s t B P)
    (hq : L.IsTranslate s t B Q) : P = Q := by
  obtain ⟨a, u, h, k, he⟩ := hp
  obtain ⟨b, v, h', k', he'⟩ := hq
  have ha := hs a b ((d v)⁻¹ * d u) (by rw [mul_smul, h, ← h', inv_smul_smul])
    (by rw [mul_smul, k, ← k', inv_smul_smul])
  subst b
  let w := v⁻¹ * u
  have hw : d w • s a = s a := by
    unfold w
    rw [map_mul, map_inv, mul_smul, h, ← h', inv_smul_smul]
  have hw' : d w • t a = t a := by
    unfold w
    rw [map_mul, map_inv, mul_smul, k, ← k', inv_smul_smul]
  have hm {p q : T.V} (j : d u • p = q) (j' : d v • p = q)
      (j'' : d w • p = p) (m : W p) : L.act u j m = L.act v j' (L.act w j'' m) := by
    have e : v * w = u := mul_inv_cancel_left v u
    have hh := L.mul w v j'' j' (by rw [e, j]) m
    simpa only [e] using hh
  apply AddEquiv.ext
  intro m
  obtain ⟨m, rfl⟩ := (L.act u h).surjective m
  rw [he, hm h h' hw, he', hc a w hw hw', hm k k' hw']

theorem exists_equivariant_transport
    (hs : ∀ a b (g : G), g • s a = s b → g • t a = t b → a = b)
    (ht : ∀ x y, T.graph.Adj x y → ∃ a u, d u • s a = x ∧ d u • t a = y)
    (hr : ∀ a, L.IsTranslate s t B (B a).symm)
    (hc : ∀ a u (h : d u • s a = s a) (k : d u • t a = t a) m,
      B a (L.act u h m) = L.act u k (B a m)) :
    ∃ R : ∀ {x y}, T.graph.Adj x y → W x ≃+ W y,
      (∀ a (h : T.graph.Adj (s a) (t a)), R h = B a) ∧
      (∀ {x y} (h : T.graph.Adj x y), R h.symm = (R h).symm) ∧
      ∀ {x y x' y'} (h : T.graph.Adj x y) (h' : T.graph.Adj x' y')
        (u : U) (j : d u • x = x') (k : d u • y = y') m,
        R h' (L.act u j m) = L.act u k (R h m) := by
  have ht' (x y) (h : T.graph.Adj x y) : ∃ R : W x ≃+ W y, L.IsTranslate s t B R := by
    obtain ⟨a, u, j, k⟩ := ht x y h
    exact L.exists_translate s t B a u j k
  choose R hR using ht'
  have hu {x y} (h : T.graph.Adj x y) {P : W x ≃+ W y} (hp : L.IsTranslate s t B P) :
      R x y h = P := L.translate_unique s t B hs hc (hR x y h) hp
  have he {x y x' y' : T.V} {P : W x ≃+ W y} (hp : L.IsTranslate s t B P)
      (h' : T.graph.Adj x' y') (u : U) (j : d u • x = x') (k : d u • y = y') (m : W x) :
      R x' y' h' (L.act u j m) = L.act u k (P m) := by
    obtain ⟨a, v, hv, kv, hv'⟩ := hp
    have hj : d (u * v) • s a = x' := by rw [map_mul, mul_smul, hv, j]
    have hk : d (u * v) • t a = y' := by rw [map_mul, mul_smul, kv, k]
    let Q := (L.act (u * v) hj).symm.trans ((B a).trans (L.act (u * v) hk))
    have hQ (w) : Q (L.act (u * v) hj w) = L.act (u * v) hk (B a w) := by simp [Q]
    obtain ⟨w, rfl⟩ := (L.act v hv).surjective m
    rw [hu h' ⟨a, u * v, hj, hk, hQ⟩, ← L.mul v u hv j hj, hQ, hv', L.mul v u kv k hk]
  refine ⟨fun {_ _} h => R _ _ h, fun a h => hu h ?_, ?_,
    fun {_ _ _ _} h h' u j k m => he (hR _ _ h) h' u j k m⟩
  · exact ⟨a, 1, by simp, by simp, fun m => by rw [L.one, L.one]⟩
  · intro x y h
    apply AddEquiv.ext
    intro m
    obtain ⟨a, u, j, k, hq⟩ := hR _ _ h
    obtain ⟨w, rfl⟩ := (L.act u k).surjective m
    apply (R _ _ h).injective
    change R _ _ h (R _ _ h.symm (L.act u k w)) =
      R _ _ h ((R _ _ h).symm (L.act u k w))
    rw [he (hr a) h.symm u k j, hq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end FiberAction

end B0192.TreeAction
