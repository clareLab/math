module

public import B0189.Haemers.RelativeBounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

def productEquiv (G H : Graph) :
    Fin (strongProduct G H).n ≃ Fin G.n × Fin H.n := (Fintype.equivFin _).symm

theorem productEquiv_rel (G H : Graph) (i j : Fin (strongProduct G H).n) :
    (strongProduct G H).rel i j ↔
      G.rel (productEquiv G H i).1 (productEquiv G H j).1 ∧
      H.rel (productEquiv G H i).2 (productEquiv G H j).2 := Iff.rfl

theorem exists_equiv_power_product (G H : Graph) (n : ℕ) :
    ∃ e : Fin (strongPower (strongProduct G H) n).n ≃
      Fin (strongPower G n).n × Fin (strongPower H n).n, ∀ i j,
      (strongPower (strongProduct G H) n).rel i j ↔
        (strongPower G n).rel (e i).1 (e j).1 ∧ (strongPower H n).rel (e i).2 (e j).2 := by
  induction n with
  | zero =>
    simp only [strongPower, edgeless]
    let e : Fin 1 × Fin 1 ≃ Fin 1 := finProdFinEquiv
    exact ⟨e.symm, fun i j => iff_of_true (Subsingleton.elim _ _)
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    simp only [strongPower]
    let f := (productEquiv (strongPower (strongProduct G H) n) (strongProduct G H)).trans
      (Equiv.prodCongr e (productEquiv G H))
    let g := Equiv.prodProdProdComm (Fin (strongPower G n).n) (Fin (strongPower H n).n)
      (Fin G.n) (Fin H.n)
    let u := Equiv.prodCongr (productEquiv (strongPower G n) G).symm
      (productEquiv (strongPower H n) H).symm
    refine ⟨(f.trans g).trans u, fun i j => ?_⟩
    rw [productEquiv_rel, he, productEquiv_rel G H, productEquiv_rel, productEquiv_rel]
    have h₁ (x) : productEquiv (strongPower G n) G (((f.trans g).trans u x).1) =
        (g (f x)).1 := Equiv.apply_symm_apply _ _
    have h₂ (x) : productEquiv (strongPower H n) H (((f.trans g).trans u x).2) =
        (g (f x)).2 := Equiv.apply_symm_apply _ _
    erw [h₁ i, h₁ j, h₂ i, h₂ j]
    exact and_and_and_comm

variable {G H : Graph} {m : ℕ}

theorem classical_of_equiv (e : Fin G.n ≃ Fin H.n)
    (he : ∀ i j, G.rel i j ↔ H.rel (e i) (e j))
    (h : ClassicalCohomomorphism (edgeless m) G) :
    ClassicalCohomomorphism (edgeless m) H := by
  obtain ⟨f, hf⟩ := h
  exact ⟨e ∘ f, fun i j hij hr => hf i j hij ((he _ _).mpr hr)⟩

theorem quantum_of_equiv (e : Fin G.n ≃ Fin H.n)
    (he : ∀ i j, G.rel i j ↔ H.rel (e i) (e j))
    (h : QuantumCohomomorphism (edgeless m) G) :
    QuantumCohomomorphism (edgeless m) H := by
  obtain ⟨d, hd, P, ⟨hs, hp, ho⟩, hP⟩ := h
  refine ⟨d, hd, fun i y => P i (e.symm y),
    ⟨fun i => (e.symm.sum_comp (P i)).trans (hs _), fun i y z => ?_,
      fun i j y z hij hyz => ho _ _ _ _ hij ?_⟩, fun _ _ => hP _ _⟩
  · simp only [hp, e.symm.injective.eq_iff]
  · exact (he _ _).mpr (by simpa using hyz)

theorem independenceNumber_power_product {R : Graph → Graph → Prop}
    (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism) (G H : Graph) (n : ℕ) :
    independenceNumber R (strongPower (strongProduct G H) n) ≤
      independenceNumber R (strongProduct (strongPower G n) (strongPower H n)) := by
  obtain ⟨e, he⟩ := exists_equiv_power_product G H n
  let f := e.trans (productEquiv (strongPower G n) (strongPower H n)).symm
  have hf (i j) : (strongPower (strongProduct G H) n).rel i j ↔
      (strongProduct (strongPower G n) (strongPower H n)).rel (f i) (f j) := by
    rw [he, productEquiv_rel]
    simp [f]
  have hl : ClassicalCohomomorphism ≤ R := by
    rcases hr with rfl | rfl
    · exact le_rfl
    · exact classical_le_quantum
  have hu : R ≤ IdempotentCohomomorphism := by
    rcases hr with rfl | rfl
    · exact classical_le_quantum.trans quantum_le_idempotent
    · exact quantum_le_idempotent
  let C := strongProduct (strongPower G n) (strongPower H n)
  have hb : BddAbove {s | R (edgeless s) C} := by
    refine ⟨⌈fractionalHaemersBound ℂ C⌉₊, fun s hs => ?_⟩
    have h := fractionalHaemersMonotone _ _ (hu _ _ hs)
    rw [fractionalHaemersBound_edgeless] at h
    exact_mod_cast h.trans (Nat.le_ceil _)
  apply le_csSup hb
  have hm := independenceNumber_mem_of_bounds hl hu (strongPower (strongProduct G H) n)
  rcases hr with rfl | rfl
  · exact classical_of_equiv f hf hm
  · exact quantum_of_equiv f hf hm

end B0189

end
