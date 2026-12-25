module

public import B0119.Nilspace.Transport
public import B0119.Twisted.Homogeneous
public import B0119.Twisted.NotSubabelian
public import B0063.Abelian.Main
public import B0063.Subabelian.Main

@[expose] public section

namespace B0119

open Function B0058 B0063

attribute [local instance] neZero_of_prime

universe u

theorem isIsomorphism_filtered_iff_le_add_one (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∀ (X : Type u) [Finite X] [Nonempty X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
        IsHomogeneousFiltration p G ∧ G (k + 1) = ⊥ ∧ ∃ e : X ≃ A,
          CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e) ↔
      k ≤ p + 1 := by
  constructor
  · intro hall
    by_contra hk
    have : Fact p.Prime := ⟨hp⟩
    have hN := isStep_transportNilspace (isStep_of_le (isStep_twistedNilspace (p := p) le_rfl)
      (show p + 1 + 1 ≤ k by omega)) Equiv.ulift.{u}.symm
    have hH := Nilspace.isHomogeneous_of_isIsomorphism
      (isIsomorphism_transportNilspace (twistedNilspace p 1 le_rfl) Equiv.ulift.{u}.symm)
      (isHomogeneous_twistedNilspace (p := p) le_rfl)
    obtain ⟨A, _, G, hG, -, -, e, he⟩ := hall _ _ hN hH
    exact not_isIsomorphism_twistedCubes hG (isIsomorphism_trans
      (isIsomorphism_transportNilspace (twistedNilspace p 1 le_rfl) Equiv.ulift.{u}.symm) he)
  · intro hk X _ _ N hN hH
    exact homogeneousNilspacesOfStepAtMostPrimeSucc p hp k hk X N hN hH

theorem injective_isMorphism_degree_iff_le_add_two (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∀ (X : Type u) [Finite X] (N : Nilspace X), N.IsStep k → N.IsHomogeneous p →
      ∃ (A : Type u) (_ : AddCommGroup A) (f : X → A), Function.Injective f ∧
        N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f) ↔
      k ≤ p + 2 := by
  constructor
  · intro hall
    by_contra hk
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨b, rfl⟩ : ∃ b, k = p + 1 + b := ⟨k - (p + 1), by omega⟩
    have hN := isStep_transportNilspace (isStep_twistedNilspace (p := p) (b := b) (by omega))
      Equiv.ulift.{u}.symm
    have hH := Nilspace.isHomogeneous_of_isIsomorphism
      (isIsomorphism_transportNilspace (twistedNilspace p b (by omega)) Equiv.ulift.{u}.symm)
      (isHomogeneous_twistedNilspace (p := p) (b := b) (by omega))
    obtain ⟨A, _, f, hinj, hf⟩ := hall _ _ hN hH
    exact not_injective_of_isMorphism_twistedCubes p hp b (by omega) A (fun x => f (ULift.up x))
      (fun n c hc => hf n (fun w => ULift.up (c w)) hc) (hinj.comp ULift.up_injective)
  · intro hk X _ N hN hH
    exact subabelianHomogeneousNilspaces p hp k hk X N hN hH

section Isomorphism

variable {X A : Type*} [AddCommGroup A] {N : Nilspace X} {k : ℕ} {G : ℕ → AddSubgroup A}
  {e : X ≃ A}

theorem eq_bot_of_isIsomorphism (hN : N.IsStep k)
    (he : CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e) :
    G (k + 1) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  let α : Finset (Fin (k + 1)) → A := fun S => if S = Finset.univ then a else 0
  let c : (Fin (k + 1) → Fin 2) → A := fun v =>
    ∑ S, if ∀ i ∈ S, v i = 1 then α S else 0
  have hc : c ∈ (CubeStructure.filtered G).cube (k + 1) := by
    refine ⟨α, fun S => ?_, fun v => Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl⟩
    by_cases hS : S = Finset.univ
    · subst hS
      simpa [α, Finset.card_univ, Fintype.card_fin] using ha
    · simp [α, hS]
  have h0 : (fun _ : Fin (k + 1) → Fin 2 => (0 : A)) ∈
      (CubeStructure.filtered G).cube (k + 1) :=
    ⟨fun _ => 0, fun _ => zero_mem _, fun v => by simp⟩
  have hS0 : ∀ v : Fin (k + 1) → Fin 2, ∀ S ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))),
      S ≠ Finset.univ →
      (if ∀ i ∈ S, v i = 1 then α S else 0) = 0 := fun v S _ hS => by
    simp [α, hS]
  have hc1 : c 1 = a := by
    simp only [c]
    rw [Finset.sum_eq_single Finset.univ (hS0 1) fun h => absurd (Finset.mem_univ _) h]
    simp [α]
  have hcne : ∀ v, v ≠ 1 → c v = 0 := by
    intro v hv
    have hv' : ¬ ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), v i = 1 :=
      fun h => hv (funext fun i => h i (Finset.mem_univ i))
    simp only [c]
    rw [Finset.sum_eq_single Finset.univ (hS0 v) fun h => absurd (Finset.mem_univ _) h,
      ite_eq_right hv']
  have key := hN _ (he.2 _ _ hc) _ (he.2 _ _ h0) fun v hv => by
    simp only [Function.comp_apply, hcne v hv]
  have h1 : c 1 = 0 := e.symm.injective (congrFun key 1)
  rw [AddSubgroup.mem_bot, ← hc1]
  exact h1

theorem isMorphism_degree_of_isIsomorphism (hN : N.IsStep k) (hG : IsFiltration G)
    (he : CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) e) :
    N.toCubeStructure.IsMorphism (CubeStructure.degree k A) e := by
  intro n c hc
  obtain ⟨a, ha, hca⟩ := he.1 n c hc
  refine ⟨a, fun S hS => ?_, fun v => (hca v).trans
    (Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl)⟩
  have h := hG.antitone (show k + 1 ≤ S.card by omega) (ha S)
  rwa [eq_bot_of_isIsomorphism hN he, AddSubgroup.mem_bot] at h

end Isomorphism

theorem twistedProductNilspaces : Statements.TwistedProductNilspaces.{u} := by
  intro p hp b hb
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨twistedNilspace p b hb, rfl, isStep_twistedNilspace hb, not_isStep_twistedNilspace hb,
    isHomogeneous_twistedNilspace hb, fun A _ G hG e he => ?_,
    fun h2 A _ f hf => not_injective_of_isMorphism_twistedCubes p hp b h2 A f hf⟩
  rcases Nat.lt_or_ge b 2 with h | h
  · obtain rfl : b = 1 := by omega
    exact not_isIsomorphism_twistedCubes hG he
  · exact not_injective_of_isMorphism_twistedCubes p hp b h A e
      (isMorphism_degree_of_isIsomorphism (isStep_twistedNilspace hb) hG he) e.injective

theorem homogeneousNilspaceStepThresholds : Statements.HomogeneousNilspaceStepThresholds.{u} :=
  fun p hp k => ⟨(isIsomorphism_filtered_iff_le_add_one p hp k).symm,
    (injective_isMorphism_degree_iff_le_add_two p hp k).symm⟩

end B0119
