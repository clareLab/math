module

public import B0178.Flock.Derivations
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section

namespace B0178

theorem lattice_induction {E : Type} [Fintype E] [DecidableEq E] {P : (E → ℤ) → Prop}
    (h0 : P 0) (h : ∀ a i, P a ↔ P (a + Pi.single i 1)) : ∀ a, P a := by
  have hstep : ∀ a i (n : ℤ), P a → P (a + Pi.single i n) := by
    intro a i n ha
    refine Int.induction_on n ?_ ?_ ?_
    · simpa using ha
    · intro n ih
      rw [Pi.single_add, ← add_assoc]
      exact (h _ i).1 ih
    · intro n ih
      have e : a + Pi.single i (-(n : ℤ) - 1) + Pi.single i 1 = a + Pi.single i (-(n : ℤ)) := by
        rw [add_assoc, ← Pi.single_add, sub_add_cancel]
      rw [← e] at ih
      exact (h _ i).2 ih
  intro a
  have key : ∀ s : Finset E, P (∑ i ∈ s, Pi.single i (a i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h0
    · intro j s hj ih
      rw [Finset.sum_insert hj, add_comm]
      exact hstep _ j (a j) ih
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

variable {Ω : Type} [Field Ω] {k : Type} [Field k] [Algebra k Ω]

theorem map_mem_adjoin (τ : Ω →+* Ω)
    (hk : ∀ c : k, τ (algebraMap k Ω c) ∈ Set.range (algebraMap k Ω)) {S T : Set Ω}
    (hST : ∀ s ∈ S, τ s ∈ IntermediateField.adjoin k T) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin k S) : τ z ∈ IntermediateField.adjoin k T := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hST x hx
  | algebraMap c =>
    obtain ⟨c', hc'⟩ := hk c
    rw [← hc']
    exact IntermediateField.algebraMap_mem _ c'
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

theorem IsDerivationOn.conj {D : Ω → Ω} (τ : Ω ≃+* Ω)
    (hk : ∀ c : k, τ.symm (algebraMap k Ω c) ∈ Set.range (algebraMap k Ω)) {F G : Set Ω}
    (hGF : ∀ z ∈ G, τ.symm z ∈ F) (hD : IsDerivationOn k F D) :
    IsDerivationOn k G (fun z => τ (D (τ.symm z))) := by
  refine ⟨fun c => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨c', hc'⟩ := hk c
    simp only [← hc', hD.1 c', _root_.map_zero]
  · simp only [_root_.map_add, hD.2.1 _ (hGF a ha) _ (hGF b hb)]
  · simp only [_root_.map_mul, hD.2.2 _ (hGF a ha) _ (hGF b hb), _root_.map_add,
      RingEquiv.apply_symm_apply]

theorem algebraicIndependent_iff_of_pow {E : Type} (y y' : E → Ω) (i : E) (p : ℕ) (hp : 0 < p)
    (hy : ∀ j, j ≠ i → y' j = y j) (hyi : y' i ^ p = y i) (I : Set E) :
    AlgebraicIndependent k (fun j : I => y j) ↔ AlgebraicIndependent k (fun j : I => y' j) := by
  by_cases hi : i ∈ I
  · set i0 : I := ⟨i, hi⟩
    have hfam : (fun j : {j : I // j ≠ i0} => y' j.1.1) =
        fun j : {j : I // j ≠ i0} => y j.1.1 :=
      funext fun j => hy j.1.1 fun h => j.2 (Subtype.ext h)
    have himg : (fun j : I => y' j) '' {i0}ᶜ = (fun j : I => y j) '' {i0}ᶜ :=
      Set.image_congr fun j hj => hy j fun h => hj (Subtype.ext h)
    have key : Transcendental (Algebra.adjoin k ((fun j : I => y j) '' {i0}ᶜ)) (y i) ↔
        Transcendental (Algebra.adjoin k ((fun j : I => y j) '' {i0}ᶜ)) (y' i) := by
      rw [← hyi, ← IntermediateField.transcendental_adjoin_iff,
        ← IntermediateField.transcendental_adjoin_iff]
      exact ⟨fun h h' => h (h'.isIntegral.pow p).isAlgebraic, fun h => h.pow hp⟩
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image i0,
      AlgebraicIndependent.iff_transcendental_adjoin_image i0 (x := fun j : I => y' j), himg]
    rw [hfam]
    exact and_congr Iff.rfl key
  · have hfam : (fun j : I => y' j) = fun j : I => y j :=
      funext fun j => hy j fun h => hi (h ▸ j.2)
    rw [hfam]

variable (p : ℕ) [ExpChar Ω p] [PerfectRing Ω p]

def frobeniusTwist {E : Type} (x : E → Ω) (a : E → ℤ) : E → Ω :=
  fun e => (frobeniusEquiv Ω p ^ (-a e)) (x e)

variable {p}

theorem frobeniusEquiv_zpow_pow (n : ℤ) (z : Ω) :
    ((frobeniusEquiv Ω p ^ (-(n + 1))) z) ^ p = (frobeniusEquiv Ω p ^ (-n)) z := by
  rw [← frobeniusEquiv_def, ← RingAut.mul_apply, ← zpow_one_add,
    show (1 : ℤ) + -(n + 1) = -n by ring]

theorem frobeniusEquiv_zpow_natCast (n : ℕ) (z : Ω) :
    (frobeniusEquiv Ω p ^ (n : ℤ)) z = z ^ p ^ n := by
  rw [zpow_natCast, ← iterateFrobeniusEquiv_eq_pow, iterateFrobeniusEquiv_def]

theorem frobeniusTwist_zero {E : Type} (x : E → Ω) : frobeniusTwist p x 0 = x := by
  funext e
  simp [frobeniusTwist, RingAut.one_apply]

theorem frobeniusTwist_add_one_pow {E : Type} (x : E → Ω) (a : E → ℤ) (e : E) :
    frobeniusTwist p x (a + 1) e ^ p = frobeniusTwist p x a e :=
  frobeniusEquiv_zpow_pow (a e) (x e)

theorem frobeniusTwist_add_single_pow {E : Type} [DecidableEq E] (x : E → Ω) (a : E → ℤ)
    (i : E) : frobeniusTwist p x (a + Pi.single i 1) i ^ p = frobeniusTwist p x a i := by
  have h : (a + Pi.single i 1 : E → ℤ) i = a i + 1 := by simp
  simp only [frobeniusTwist]
  rw [h]
  exact frobeniusEquiv_zpow_pow (a i) (x i)

theorem frobeniusTwist_add_single_of_ne {E : Type} [DecidableEq E] (x : E → Ω) (a : E → ℤ)
    {i e : E} (he : e ≠ i) : frobeniusTwist p x (a + Pi.single i 1) e = frobeniusTwist p x a e := by
  simp [frobeniusTwist, Pi.single_eq_of_ne he]

theorem frobeniusTwist_of_eq_neg {E : Type} (x : E → Ω) (a : E → ℤ) {e : E} {n : ℕ}
    (h : a e = -(n : ℤ)) : frobeniusTwist p x a e = x e ^ p ^ n := by
  simp only [frobeniusTwist, h, neg_neg]
  exact frobeniusEquiv_zpow_natCast n (x e)

theorem algebraicIndependent_frobeniusTwist_iff {E : Type} [Fintype E] [DecidableEq E]
    (hp : 0 < p) (x : E → Ω) (a : E → ℤ) (I : Set E) :
    AlgebraicIndependent k (fun i : I => frobeniusTwist p x a i) ↔
      AlgebraicIndependent k (fun i : I => x i) := by
  revert I
  refine lattice_induction (P := fun a => ∀ I : Set E,
    AlgebraicIndependent k (fun i : I => frobeniusTwist p x a i) ↔
      AlgebraicIndependent k (fun i : I => x i)) ?_ ?_ a
  · intro I
    rw [frobeniusTwist_zero]
  · intro a i
    refine forall_congr' fun I => ?_
    rw [algebraicIndependent_iff_of_pow (frobeniusTwist p x a)
      (frobeniusTwist p x (a + Pi.single i 1)) i p hp
      (fun j hj => frobeniusTwist_add_single_of_ne x a hj)
      (frobeniusTwist_add_single_pow x a i) I]

end B0178
