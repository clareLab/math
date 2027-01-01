module

public import B0198.Moment.Cube.CubeSums

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem activeTuple_ext {k : ℕ} {F : Type} [Field F] [NumberField F] {t t' : ActiveTuple k F}
    (h : ∀ y, positionPrime t y = positionPrime t' y) : t = t' := by
  obtain ⟨t1, tA, tB⟩ := t
  obtain ⟨t1', tA', tB'⟩ := t'
  have h1 : t1 = t1' := funext fun i => h (.inl i)
  have hA : tA = tA' := h (.inr false)
  have hB : tB = tB' := h (.inr true)
  rw [h1, hA, hB]

theorem cornerAt_cornerAt {k : ℕ} {F : Type} [Field F] [NumberField F]
    (t₀ t₁ : ActiveTuple k F) (θ ε : Fin k ⊕ Bool → Bool) :
    cornerAt t₀ (cornerAt t₀ t₁ θ) ε = cornerAt t₀ t₁ fun z => ε z && θ z := by
  apply activeTuple_ext
  intro y
  rw [positionPrime_cornerAt, positionPrime_cornerAt, positionPrime_cornerAt]
  cases ε y <;> cases θ y <;> simp

namespace CubeFrame

variable (fr : CubeFrame D)

theorem face_mem_powerMultiples (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    {j : ℕ} (hj : 1 ≤ j) (t₀ t₁ : ActiveTuple fr.k D.F)
    (hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε))
    (c : (Fin fr.k ⊕ Bool → Bool) → Gal(D.L/D.F) → Residue D fr.d.lattice j)
    (hc : ∀ ε, ε ≠ (fun _ => true) →
      c ε ∈ representatives fr.d j (fr.twistAt (cornerAt t₀ t₁ ε)))
    (ℓ : fr.StrictLabel j)
    (hℓ : ∀ ε, ε ≠ (fun _ => true) → fr.strictLabel j (cornerAt t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε, ε ≠ (fun _ => true) →
      ∀ g, residueMap D fr.d.lattice j 1 (c ε g) = fr.d.column g)
    (J : List (Fin fr.k ⊕ Bool)) (hJ : J.Nodup) (ε : Fin fr.k ⊕ Bool → Bool)
    {y : Fin fr.k ⊕ Bool} (hy : y ∉ J) (hεy : ε y = false) (g : Gal(D.L/D.F)) :
    mixedDifference (fun ε => c ε g) J ε ∈
      powerMultiples (Residue D fr.d.lattice j) (min J.length j) := by
  let θ : Fin fr.k ⊕ Bool → Bool := Function.update (fun _ => true) y false
  have hne : ∀ ε' : Fin fr.k ⊕ Bool → Bool, (fun z => ε' z && θ z) ≠ (fun _ => true) := by
    intro ε' h
    have := congrFun h y
    simp [θ] at this
  have hsame : ∀ ε' : Fin fr.k ⊕ Bool → Bool,
      (fun z => ε' z && θ z) = Function.update ε' y false := by
    intro ε'
    funext z
    by_cases hz : z = y
    · subst hz
      simp [θ]
    · simp [θ, Function.update_of_ne hz]
  have key : mixedDifference (fun ε' => c (fun z => ε' z && θ z) g) J ε ∈
      powerMultiples (Residue D fr.d.lattice j) (min J.length j) :=
    fr.mixedDifference_mem_powerMultiples hS hsec hsep hj t₀ (cornerAt t₀ t₁ θ)
      (fun ε' => by rw [cornerAt_cornerAt]; exact hadm _ (hne ε'))
      (fun ε' => c fun z => ε' z && θ z)
      (fun ε' => by rw [cornerAt_cornerAt]; exact hc _ (hne ε'))
      ℓ (fun ε' => by rw [cornerAt_cornerAt]; exact hℓ _ (hne ε'))
      (fun ε' g => hcol _ (hne ε') g) J hJ ε g
  have h1 : ∀ ε' : Fin fr.k ⊕ Bool → Bool,
      c (fun z => ε' z && θ z) g = c (Function.update ε' y false) g :=
    fun ε' => by rw [hsame ε']
  rwa [mixedDifference_congr h1 J ε, mixedDifference_update (fun ε => c ε g) J hy ε,
    Function.update_eq_self_iff.mpr hεy.symm] at key

end CubeFrame

end B0198.Moment.Cube
