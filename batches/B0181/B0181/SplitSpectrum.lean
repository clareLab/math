module

public import B0181.Configuration.Subexpressions
public import B0181.Configuration.SplitTriples

@[expose] public section

open B0178

namespace B0181

open DifferencePolynomial TripleLabel

variable {m k : ℕ} {ι K : Type} [Field K]

namespace TripleLabel

variable [Fintype ι] (idx : DifferencePolynomial m k → ι)
  (E : List (DifferencePolynomial m k))

noncomputable def splitRelations : List (List (Bool × SplitLabel ι (Fin k))) :=
  ((Finset.univ.toList.map (equality (J := Fin k)) ++
    (E.flatMap subexpressions).map (equation idx) ++
    E.map (fun f => leftTerms (idx f)))).map expandRelation

theorem exists_eval_of_solves (σ : Fin k → K ≃+* K) (c : SplitLabel ι (Fin k) → K)
    (h : (splitSystem ι (Fin k)).Solves (splitRelations idx E) σ c) :
    ∃ x : Fin m → K, ∀ f ∈ E, f.eval σ x = 0 := by
  let v := project c
  have H := h.2
  simp only [splitRelations, List.forall_mem_map, signedSum_expandRelation,
    List.forall_mem_append] at H
  have hl (i : ι) : leftSum v i = rightSum v i :=
    (signedSum_equality _ _).mp (H.1.1 i (by simp))
  refine ⟨fun i => leftSum v (idx (var i)), fun f hf => ?_⟩
  have hh (g : DifferencePolynomial m k) (hg : g ∈ f.subexpressions) :
      signedSum v (equation idx g) = 0 :=
    H.1.2 g (List.mem_flatMap.mpr ⟨f, hf, hg⟩)
  rw [← leftSum_eq_eval idx (isSolution_project h.1) hl f hh, ← signedSum_leftTerms]
  exact H.2 f hf

theorem hasSolution_of_eval [Infinite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : Fin k → K ≃+* K) (x : Fin m → K) (hx : ∀ f ∈ E, f.eval σ x = 0)
    (u : ι → DifferencePolynomial m k) (hu : ∀ f ∈ E.flatMap subexpressions, u (idx f) = f) :
    (splitSystem ι (Fin k)).HasSolution (splitRelations idx E) σ := by
  let y (i : ι) := (u i).eval σ x
  obtain ⟨v, hv, hl, hr⟩ := exists_splitSolution (p := p) y σ
  have hsol := isSolution_project hv.toIsSolution
  have heq (i : ι) : leftSum (project v) i = rightSum (project v) i := by rw [hl, hr]
  have he (f : DifferencePolynomial m k) (hf : f ∈ E.flatMap subexpressions) :
      leftSum (project v) (idx f) = f.eval σ x := by
    rw [hl]
    unfold y
    rw [hu f hf]
  refine ⟨v, hv, ?_⟩
  simp only [splitRelations, List.forall_mem_map, signedSum_expandRelation,
    List.forall_mem_append]
  refine ⟨⟨fun i _ => (signedSum_equality _ _).mpr (heq i), fun g hg => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
    exact signedSum_of_eval idx hsol heq x g fun a ha =>
      he a (List.mem_flatMap.mpr ⟨f, hf, subexpressions_subset hgf a ha⟩)
  · rw [signedSum_leftTerms, he f (List.mem_flatMap.mpr ⟨f, hf, mem_subexpressions f⟩), hx f hf]

end TripleLabel

namespace DifferenceSystem

structure Realizes (E : List (DifferencePolynomial m k)) (l s : Set ℕ) : Prop where
  linear : ∀ (p : ℕ) [Fact p.Prime], p ∈ l → ∃ x : Fin m → AlgebraicClosure (ZMod p),
    ∀ f ∈ E, f.eval (fun _ => 1) x = 0
  monomial : ∀ p ∈ s, p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
    (n : Fin k → ℕ) (τ : Fin k → L ≃+* L) (x : Fin m → L),
      Function.Injective n ∧ (∀ j, 0 < n j) ∧ (∀ j z, τ j z = z ^ p ^ n j) ∧
        ∀ f ∈ E, f.eval τ x = 0
  linear_subset : ∀ (L : Type) [Field L] (x : Fin m → L),
    (∀ f ∈ E, f.eval (fun _ => 1) x = 0) → ringChar L ∈ l
  finite_subset : ∀ (p : ℕ), p.Prime → ∀ (L : Type) [Field L] [Finite L] [CharP L p]
    (τ : Fin k → L ≃+* L) (x : Fin m → L), (∀ f ∈ E, f.eval τ x = 0) → p ∈ s

theorem Realizes.rankThree {E : List (DifferencePolynomial m k)} {l s : Set ℕ}
    (h : Realizes E l s) (hl : l.Finite) (hlp : l ⊆ primes) (hls : l ⊆ s) :
    SplitSystem.HasRankThree l s := by
  classical
  let I := insert (const (m := m) (k := k) 0) (E.flatMap subexpressions).toFinset
  let : Nonempty I := ⟨⟨const 0, Finset.mem_insert_self _ _⟩⟩
  let idx := Function.invFun (Subtype.val : I → DifferencePolynomial m k)
  have he (f : DifferencePolynomial m k) (hf : f ∈ E.flatMap subexpressions) :
      (idx f).val = f := by
    have hi : f ∈ I := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hf)
    exact congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective
      (⟨f, hi⟩ : I))
  refine SplitSystem.Realizes.rankThree (E := splitRelations idx E) (splitSystem_admissible _ _)
    hl hlp hls ⟨?_, ?_, ?_, ?_⟩
  · intro p _ hp
    obtain ⟨x, hx⟩ := h.linear p hp
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective _
    exact hasSolution_of_eval (p := p) idx E _ x hx Subtype.val he
  · intro p hp
    obtain ⟨hprime, L, _, _, _, n, τ, x, hn, hn', ht, hx⟩ := h.monomial p hp
    have : Fact p.Prime := ⟨hprime⟩
    exact ⟨hprime, L, inferInstance, inferInstance, inferInstance, n, τ, hn, hn', ht,
      hasSolution_of_eval (p := p) idx E τ x hx Subtype.val he⟩
  · intro L _ c hc
    obtain ⟨x, hx⟩ := exists_eval_of_solves idx E _ c hc
    exact h.linear_subset L x hx
  · intro p hp L _ _ _ τ c hc
    obtain ⟨x, hx⟩ := exists_eval_of_solves idx E τ c hc
    exact h.finite_subset p hp L τ x hx

end DifferenceSystem

end B0181
