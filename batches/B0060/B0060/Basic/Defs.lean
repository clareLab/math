module

public import B0060.Statements.Main
public import B0060.Basic.Projections

@[expose] public section

namespace B0060.Statements

variable {σ : Signature} {X X' A A' : Struct σ} {orac : Bool}

section Ring

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {p : X.Dom → A.Dom → 𝒜}

theorem IsQHom.proj (hp : IsQHom orac X A p) (x : X.Dom) (a : A.Dom) :
    IsStarProjection (p x a) :=
  hp.1 x a

theorem IsQHom.sum_eq_one (hp : IsQHom orac X A p) (x : X.Dom) : ∑ a, p x a = 1 :=
  hp.2.1 x

theorem IsQHom.idem (hp : IsQHom orac X A p) (x : X.Dom) (a : A.Dom) :
    p x a * p x a = p x a :=
  (hp.proj x a).isIdempotentElem.eq

theorem IsQHom.star_eq (hp : IsQHom orac X A p) (x : X.Dom) (a : A.Dom) : star (p x a) = p x a :=
  (hp.proj x a).isSelfAdjoint.star_eq

theorem IsQHom.forbid (hp : IsQHom orac X A p) {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom}
    (ht : t ∈ X.rel R) {s : Fin (σ.arity R) → A.Dom} (hs : s ∉ A.rel R) :
    (List.ofFn fun i => p (t i) (s i)).prod = 0 :=
  hp.2.2.1 R t ht s hs

theorem IsQHom.comm (hp : IsQHom true X A p) {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom}
    (ht : t ∈ X.rel R) (i j : Fin (σ.arity R)) (a b : A.Dom) : Commute (p (t i) a) (p (t j) b) :=
  hp.2.2.2 rfl R t ht i j a b

theorem IsQHom.of_orac (hp : IsQHom true X A p) (orac : Bool) : IsQHom orac X A p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun _ => hp.2.2.2 rfl⟩

theorem IsQHom.map {ℬ F : Type*} [Ring ℬ] [StarRing ℬ] [FunLike F 𝒜 ℬ] [RingHomClass F 𝒜 ℬ]
    [StarHomClass F 𝒜 ℬ] (φ : F) (hp : IsQHom orac X A p) :
    IsQHom orac X A (fun x a => φ (p x a)) := by
  refine ⟨fun x a => (hp.proj x a).map φ, fun x => ?_, fun R t ht s hs => ?_,
    fun ho R t ht i j a b => (hp.2.2.2 ho R t ht i j a b).map φ⟩
  · rw [← map_sum, hp.sum_eq_one, map_one]
  · have h := congrArg φ (hp.forbid ht hs)
    rw [map_zero, map_list_prod, List.map_ofFn] at h
    exact h

theorem IsQHom.transport (e : X.Dom ≃ X'.Dom) (he : ∀ R t, t ∈ X.rel R ↔ e ∘ t ∈ X'.rel R)
    {p : X'.Dom → A.Dom → 𝒜} (hp : IsQHom orac X' A p) :
    IsQHom orac X A (fun x a => p (e x) a) :=
  ⟨fun x a => hp.proj (e x) a, fun x => hp.sum_eq_one (e x),
    fun R t ht _ hs => hp.forbid ((he R t).mp ht) hs,
    fun ho R t ht i j a b => hp.2.2.2 ho R (e ∘ t) ((he R t).mp ht) i j a b⟩

theorem IsQHom.transport_target (e : A.Dom ≃ A'.Dom)
    (he : ∀ R s, s ∈ A.rel R ↔ e ∘ s ∈ A'.rel R) (hp : IsQHom orac X A p) :
    IsQHom orac X A' (fun x a' => p x (e.symm a')) := by
  refine ⟨fun x _ => hp.proj x _, fun x => ?_, fun R t ht s hs => hp.forbid ht ?_,
    fun ho R t ht i j _ _ => hp.2.2.2 ho R t ht i j _ _⟩
  · rw [← hp.sum_eq_one x]
    exact Equiv.sum_comp e.symm (p x)
  · intro hmem
    apply hs
    simpa [Function.comp_def] using (he R (fun i => e.symm (s i))).mp hmem

end Ring

theorem IsQHom.orth {𝒜 : Type*} [CStarAlgebra 𝒜] {p : X.Dom → A.Dom → 𝒜}
    (hp : IsQHom orac X A p) (x : X.Dom) {a b : A.Dom} (hab : a ≠ b) : p x a * p x b = 0 :=
  mul_eq_zero_of_sum_eq_one (hp.proj x) (hp.sum_eq_one x) hab

end B0060.Statements
