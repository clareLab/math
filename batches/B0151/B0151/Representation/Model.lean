module

public import B0151.Representation.Operators
public import B0151.Group.Simulation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Group.End

@[expose] public section

namespace B0151

section Translations

variable {W : Type*} [AddCommGroup W]

def translation (v : W) : Equiv.Perm W where
  toFun p := p + v
  invFun p := p - v
  left_inv p := add_sub_cancel_right p v
  right_inv p := sub_add_cancel p v

theorem translation_apply (v p : W) : translation v p = p + v := rfl

theorem translation_zero : translation (0 : W) = 1 :=
  Equiv.ext fun p => add_zero p

theorem translation_mul (v w : W) : translation v * translation w = translation (v + w) :=
  Equiv.ext fun p => by
    simp only [Equiv.Perm.mul_apply, translation_apply]
    abel

theorem translation_inv (v : W) : (translation v)⁻¹ = translation (-v) := by
  rw [inv_eq_iff_mul_eq_one, translation_mul, add_neg_cancel, translation_zero]

theorem commute_translation (v w : W) : Commute (translation v) (translation w) := by
  show translation v * translation w = translation w * translation v
  rw [translation_mul, translation_mul, add_comm]

theorem translation_injective {v w : W} (h : translation v = translation w) : v = w := by
  have := congrArg (fun σ : Equiv.Perm W => σ 0) h
  simpa [translation_apply] using this

def additivePermSubgroup (W : Type*) [AddCommGroup W] : Subgroup (Equiv.Perm W) where
  carrier := {σ | ∀ p q, σ (p + q) = σ p + σ q}
  mul_mem' {σ τ} hσ hτ p q := by
    simp only [Equiv.Perm.mul_apply, hτ p q]
    exact hσ _ _
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ p q := by
    apply σ.injective
    show σ (σ.symm (p + q)) = σ (σ.symm p + σ.symm q)
    rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem conjugate_translation {σ : Equiv.Perm W} (hσ : σ ∈ additivePermSubgroup W) (v : W) :
    conjugate (translation v) σ = translation (σ⁻¹ v) := by
  have hσ' := inv_mem hσ
  refine Equiv.ext fun p => ?_
  simp only [conjugate, Equiv.Perm.mul_apply, translation_apply]
  rw [hσ' (σ p) v]
  congr 1
  exact σ.symm_apply_apply p

theorem commute_of_conjugate_eq {G : Type*} [Group G] {x g : G} (h : conjugate x g = x) :
    Commute x g := by
  rw [conjugate] at h
  show x * g = g * x
  calc x * g = g * (g⁻¹ * x * g) := by group
    _ = g * x := by rw [h]

theorem neg_eq_of_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (v : W) : -v = v := by
  rw [← neg_one_smul (ZMod 2) v, show (-1 : ZMod 2) = 1 by decide, one_smul]

end Translations

namespace RepresentationSpace

variable {K : ℕ}

section Tables

def letterTable (t : Fin 4) : CoefficientTable := if t.val % 2 = 0 then tableG else tableB

def letterTableInverse (t : Fin 4) : CoefficientTable :=
  if t.val % 2 = 0 then tableGInverse else tableBInverse

def letterFlag (t : Fin 4) (n : Fin K) : Fin (K + 1) := if t.val < 2 then n.succ else 0

theorem letterTable_cases (t : Fin 4) : letterTable t = tableG ∨ letterTable t = tableB := by
  unfold letterTable
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem compose_letterTable_comm (t t' : Fin 4) :
    ∀ a j u, compose (letterTable t) (letterTable t') a j u =
      compose (letterTable t') (letterTable t) a j u := by
  rcases letterTable_cases t with h | h <;> rcases letterTable_cases t' with h' | h' <;>
    rw [h, h']
  · exact compose_self _
  · exact compose_G_B
  · exact fun a j u => (compose_G_B a j u).symm
  · exact compose_self _

theorem compose_letterTable_inverse (t : Fin 4) :
    ∀ a j u, compose (letterTable t) (letterTableInverse t) a j u = identityTable a j u := by
  unfold letterTable letterTableInverse
  split_ifs
  · exact compose_G_GInverse
  · exact compose_B_BInverse

theorem compose_letterTableInverse (t : Fin 4) :
    ∀ a j u, compose (letterTableInverse t) (letterTable t) a j u = identityTable a j u := by
  unfold letterTable letterTableInverse
  split_ifs
  · exact compose_GInverse_G
  · exact compose_BInverse_B

theorem letterFlag_cases (t : Fin 4) (n : Fin K) :
    letterFlag t n = n.succ ∨ letterFlag t n = 0 := by
  unfold letterFlag
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem coordinateMap_letter_comm (t t' : Fin 4) (n m : Fin K) (f f' : Fin (K + 1)) :
    coordinateMap n (letterTable t) f ∘ₗ coordinateMap m (letterTable t') f' =
      coordinateMap m (letterTable t') f' ∘ₗ coordinateMap n (letterTable t) f := by
  by_cases h : n = m
  · subst h
    exact coordinateMap_comm_same (compose_letterTable_comm t t')
  · exact coordinateMap_comm_ne h

end Tables

section Images

variable {n : Fin K} {f : Fin (K + 1)} {x : RepresentationIndex K}

theorem shiftAt_zero_of {j : Fin 3} (hx : x.1 n = j) : shiftAt n j 0 x = x := by
  have := shiftAt_zero n x
  rwa [hx] at this

theorem coordinateMap_G_single (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) :
    coordinateMap n tableG f (Finsupp.single x 1) =
      Finsupp.single x 1 + Finsupp.single (shiftAt n 0 1 x) 1 +
        Finsupp.single (shiftAt n 1 0 x) 1 + Finsupp.single (shiftAt n 2 0 x) 1 := by
  rw [coordinateMap_single, one_smul, coordinateImage_of_notMem hf, hx]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, tableG, shiftAt_zero_of hx]

theorem coordinateMap_GInverse_single (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) :
    coordinateMap n tableGInverse f (Finsupp.single x 1) = Finsupp.single (shiftAt n 2 0 x) 1 := by
  rw [coordinateMap_single, one_smul, coordinateImage_of_notMem hf, hx]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, tableGInverse]

theorem coordinateMap_B_single (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) :
    coordinateMap n tableB f (Finsupp.single x 1) =
      Finsupp.single (shiftAt n 0 1 x) 1 + Finsupp.single (shiftAt n 1 0 x) 1 +
        Finsupp.single (shiftAt n 2 0 x) 1 := by
  rw [coordinateMap_single, one_smul, coordinateImage_of_notMem hf, hx]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, tableB]

theorem coordinateMap_BInverse_single (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) :
    coordinateMap n tableBInverse f (Finsupp.single x 1) = Finsupp.single (shiftAt n 1 0 x) 1 := by
  rw [coordinateMap_single, one_smul, coordinateImage_of_notMem hf, hx]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, tableBInverse]

theorem coordinateMap_B_eq (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) (f' : Fin (K + 1))
    (hf' : f' ∉ x.2.2.2) :
    coordinateMap n tableB f (Finsupp.single x 1) =
      coordinateMap n tableG f' (Finsupp.single x 1) + -Finsupp.single x 1 := by
  rw [coordinateMap_B_single hx hf, coordinateMap_G_single hx hf']
  abel

theorem coordinateMap_G_flag_eq (hf : f ∉ x.2.2.2) (f' : Fin (K + 1)) (hf' : f' ∉ x.2.2.2) :
    coordinateMap n tableG f (Finsupp.single x 1) =
      coordinateMap n tableG f' (Finsupp.single x 1) := by
  rw [coordinateMap_single, coordinateMap_single, coordinateImage_of_notMem hf,
    coordinateImage_of_notMem hf']

theorem star_single (hx : x.1 n = 0) (hf : f ∉ x.2.2.2) :
    -Finsupp.single x 1 + (coordinateMap n tableG f (Finsupp.single x 1) +
      (-coordinateMap n tableGInverse f (Finsupp.single x 1) +
        coordinateMap n tableBInverse f (Finsupp.single x 1))) =
      (Finsupp.single (shiftAt n 0 1 x) 1 : RepresentationSpace K) := by
  rw [coordinateMap_G_single hx hf, coordinateMap_GInverse_single hx hf,
    coordinateMap_BInverse_single hx hf]
  have key : ∀ a b c d : RepresentationSpace K, -a + (a + b + c + d + (-d + c)) = b + (c + c) :=
    fun a b c d => by abel
  rw [key, add_self, add_zero]

theorem flag_single (hf : f ∉ x.2.2.2) :
    -Finsupp.single x 1 + flagMap f (Finsupp.single x 1) =
      (Finsupp.single (flagAt f x) 1 : RepresentationSpace K) := by
  rw [flagMap_single, one_smul, flagImage_of_notMem hf]
  abel

end Images

section Submodules

structure IsInvariant (J : Submodule (ZMod 2) (RepresentationSpace K)) : Prop where
  coordinate_succ : ∀ n k, J ≤ J.comap (coordinateMap n k n.succ)
  coordinate_zero : ∀ n k, J ≤ J.comap (coordinateMap n k 0)
  flag : ∀ f, J ≤ J.comap (flagMap f)

theorem IsInvariant.sup {J J' : Submodule (ZMod 2) (RepresentationSpace K)} (h : IsInvariant J)
    (h' : IsInvariant J') : IsInvariant (J ⊔ J') where
  coordinate_succ n k := sup_le ((h.coordinate_succ n k).trans (Submodule.comap_mono le_sup_left))
    ((h'.coordinate_succ n k).trans (Submodule.comap_mono le_sup_right))
  coordinate_zero n k := sup_le ((h.coordinate_zero n k).trans (Submodule.comap_mono le_sup_left))
    ((h'.coordinate_zero n k).trans (Submodule.comap_mono le_sup_right))
  flag f := sup_le ((h.flag f).trans (Submodule.comap_mono le_sup_left))
    ((h'.flag f).trans (Submodule.comap_mono le_sup_right))

theorem IsInvariant.letter {J : Submodule (ZMod 2) (RepresentationSpace K)} (h : IsInvariant J)
    (n : Fin K) (k : CoefficientTable) (t : Fin 4) :
    J ≤ J.comap (coordinateMap n k (letterFlag t n)) := by
  rcases letterFlag_cases t n with e | e <;> rw [e]
  · exact h.coordinate_succ n k
  · exact h.coordinate_zero n k

theorem span_le_comap {s : Set (RepresentationSpace K)}
    {φ : RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K}
    (h : ∀ v ∈ s, φ v ∈ Submodule.span (ZMod 2) s) :
    Submodule.span (ZMod 2) s ≤ (Submodule.span (ZMod 2) s).comap φ :=
  Submodule.span_le.mpr fun v hv => h v hv

variable (M : List (CounterCommand K))

noncomputable def machineGenerators : Set (RepresentationSpace K) :=
  {v | ∃ θ ∈ M, ∃ (κ : Fin K → Fin 3) (δ : Fin K → ℕ) (β : Finset (Fin (K + 1))),
      (∀ n ∈ θ.zeroTest, δ n = 0) ∧ flagSet θ.zeroTest ⊆ β ∧
      v = Finsupp.single (κ, θ.source, fun n => δ n + if n ∈ θ.decrement then 1 else 0, β) 1 -
        Finsupp.single (κ, θ.target, fun n => δ n + if n ∈ θ.increment then 1 else 0, β) 1} ∪
  {v | ∃ (κ : Fin K → Fin 3) (δ : Fin K → ℕ) (β : Finset (Fin (K + 1))), 0 ∈ β ∧
      v = Finsupp.single (κ, 0, δ, β) 1}

noncomputable def machineSubmodule : Submodule (ZMod 2) (RepresentationSpace K) :=
  Submodule.span (ZMod 2) (machineGenerators M)

variable {M}

theorem zero_mem_flagSet (E : Finset (Fin K)) : (0 : Fin (K + 1)) ∈ flagSet E :=
  Finset.mem_insert_self _ _

theorem succ_mem_flagSet {E : Finset (Fin K)} {n : Fin K} : n.succ ∈ flagSet E ↔ n ∈ E := by
  simp only [flagSet, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (h | ⟨m, hm, e⟩)
    · exact absurd h (Fin.succ_ne_zero n)
    · rwa [← Fin.succ_injective _ e]
  · exact fun h => Or.inr ⟨n, h, rfl⟩

theorem shiftAt_machine (n : Fin K) (j : Fin 3) (s : ℕ) (κ : Fin K → Fin 3) (i : ℕ)
    (δ : Fin K → ℕ) (S : Finset (Fin K)) (β : Finset (Fin (K + 1))) :
    shiftAt n j s (κ, i, fun m => δ m + if m ∈ S then 1 else 0, β) =
      (Function.update κ n j, i,
        fun m => Function.update δ n (δ n + s) m + if m ∈ S then 1 else 0, β) := by
  simp only [shiftAt, Prod.mk.injEq, true_and, and_true]
  funext m
  by_cases h : m = n
  · subst h
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne h]

theorem machine_coordinate_mem (n : Fin K) (k : CoefficientTable) (f : Fin (K + 1))
    (hf : f = n.succ ∨ f = 0) {v : RepresentationSpace K} (hv : v ∈ machineGenerators M) :
    coordinateMap n k f v ∈ machineSubmodule M := by
  rcases hv with ⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩ | ⟨κ, δ, β, h0, rfl⟩
  · rw [map_sub, coordinateMap_single, coordinateMap_single, one_smul, one_smul]
    by_cases hfβ : f ∈ β
    · rw [coordinateImage_of_mem hfβ, coordinateImage_of_mem hfβ]
      exact Submodule.subset_span (Or.inl ⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩)
    have hn : n ∉ θ.zeroTest := by
      rcases hf with rfl | rfl
      · exact fun h => hfβ (hβ (succ_mem_flagSet.mpr h))
      · exact absurd (hβ (zero_mem_flagSet _)) hfβ
    rw [coordinateImage_of_notMem hfβ, coordinateImage_of_notMem hfβ, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨θ, hθ, Function.update κ n j,
      Function.update δ n (δ n + s), β, fun m hm => ?_, hβ, ?_⟩))
    · rw [Function.update_of_ne (show m ≠ n from fun e => hn (e ▸ hm))]
      exact hδ m hm
    · rw [shiftAt_machine, shiftAt_machine]
  · rw [coordinateMap_single, one_smul]
    by_cases hfβ : f ∈ β
    · rw [coordinateImage_of_mem hfβ]
      exact Submodule.subset_span (Or.inr ⟨κ, δ, β, h0, rfl⟩)
    rw [coordinateImage_of_notMem hfβ]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨_, _, β, h0, rfl⟩))

theorem machine_flag_mem (f : Fin (K + 1)) {v : RepresentationSpace K}
    (hv : v ∈ machineGenerators M) : flagMap f v ∈ machineSubmodule M := by
  rcases hv with ⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩ | ⟨κ, δ, β, h0, rfl⟩
  · rw [map_sub, flagMap_single, flagMap_single, one_smul, one_smul]
    by_cases hfβ : f ∈ β
    · rw [flagImage_of_mem hfβ, flagImage_of_mem hfβ]
      exact Submodule.subset_span (Or.inl ⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩)
    rw [flagImage_of_notMem hfβ, flagImage_of_notMem hfβ, add_sub_add_comm]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨θ, hθ, κ, δ, β, hδ, hβ, rfl⟩))
      (Submodule.subset_span (Or.inl ⟨θ, hθ, κ, δ, insert f β, hδ,
        hβ.trans (Finset.subset_insert _ _), rfl⟩))
  · rw [flagMap_single, one_smul]
    by_cases hfβ : f ∈ β
    · rw [flagImage_of_mem hfβ]
      exact Submodule.subset_span (Or.inr ⟨κ, δ, β, h0, rfl⟩)
    rw [flagImage_of_notMem hfβ]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨κ, δ, β, h0, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨κ, δ, insert f β, Finset.mem_insert_of_mem h0, rfl⟩))

theorem isInvariant_machineSubmodule : IsInvariant (machineSubmodule M) where
  coordinate_succ n k := span_le_comap fun _ hv => machine_coordinate_mem n k _ (Or.inl rfl) hv
  coordinate_zero n k := span_le_comap fun _ hv => machine_coordinate_mem n k _ (Or.inr rfl) hv
  flag f := span_le_comap fun _ hv => machine_flag_mem f hv

end Submodules

section Quotient

variable (J : Submodule (ZMod 2) (RepresentationSpace K))

noncomputable def quotientPerm (φ ψ : RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K)
    (hφ : J ≤ J.comap φ) (hψ : J ≤ J.comap ψ) (h1 : φ ∘ₗ ψ = LinearMap.id)
    (h2 : ψ ∘ₗ φ = LinearMap.id) : Equiv.Perm (RepresentationSpace K ⧸ J) where
  toFun := J.mapQ J φ hφ
  invFun := J.mapQ J ψ hψ
  left_inv p := Submodule.Quotient.induction_on J p fun z => by
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, ← LinearMap.comp_apply ψ φ, h2,
      LinearMap.id_apply]
  right_inv p := Submodule.Quotient.induction_on J p fun z => by
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, ← LinearMap.comp_apply φ ψ, h1,
      LinearMap.id_apply]

variable {J} {φ ψ φ' ψ' : RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K}
  {hφ : J ≤ J.comap φ} {hψ : J ≤ J.comap ψ} {h1 : φ ∘ₗ ψ = LinearMap.id}
  {h2 : ψ ∘ₗ φ = LinearMap.id} {hφ' : J ≤ J.comap φ'} {hψ' : J ≤ J.comap ψ'}
  {h1' : φ' ∘ₗ ψ' = LinearMap.id} {h2' : ψ' ∘ₗ φ' = LinearMap.id}

theorem quotientPerm_mk (z : RepresentationSpace K) :
    quotientPerm J φ ψ hφ hψ h1 h2 (Submodule.Quotient.mk z) = Submodule.Quotient.mk (φ z) := rfl

theorem quotientPerm_inv_mk (z : RepresentationSpace K) :
    (quotientPerm J φ ψ hφ hψ h1 h2)⁻¹ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (ψ z) := rfl

theorem quotientPerm_zero : quotientPerm J φ ψ hφ hψ h1 h2 0 = 0 := map_zero (J.mapQ J φ hφ)

theorem quotientPerm_mem : quotientPerm J φ ψ hφ hψ h1 h2 ∈ additivePermSubgroup _ :=
  fun p q => map_add (J.mapQ J φ hφ) p q

theorem commute_quotientPerm (h : φ ∘ₗ φ' = φ' ∘ₗ φ) :
    Commute (quotientPerm J φ ψ hφ hψ h1 h2) (quotientPerm J φ' ψ' hφ' hψ' h1' h2') := by
  show _ * _ = _ * _
  refine Equiv.ext fun p => Submodule.Quotient.induction_on J p fun z => ?_
  simp only [Equiv.Perm.mul_apply, quotientPerm_mk]
  rw [← LinearMap.comp_apply φ φ', h, LinearMap.comp_apply]

variable (hJ : IsInvariant J)

noncomputable def letterPerm (t : Fin 4) (n : Fin K) : Equiv.Perm (RepresentationSpace K ⧸ J) :=
  quotientPerm J (coordinateMap n (letterTable t) (letterFlag t n))
    (coordinateMap n (letterTableInverse t) (letterFlag t n)) (hJ.letter n _ t) (hJ.letter n _ t)
    (coordinateMap_inverse (compose_letterTable_inverse t))
    (coordinateMap_inverse (compose_letterTableInverse t))

noncomputable def flagPerm (f : Fin (K + 1)) : Equiv.Perm (RepresentationSpace K ⧸ J) :=
  quotientPerm J (flagMap f) (flagMap f) (hJ.flag f) (hJ.flag f) (flagMap_flagMap f)
    (flagMap_flagMap f)

noncomputable def letter (t : Fin 4) (n : Fin K) : Equiv.Perm (RepresentationSpace K ⧸ J) :=
  (letterPerm hJ t n)⁻¹

noncomputable def flagLetter (f : Fin (K + 1)) : Equiv.Perm (RepresentationSpace K ⧸ J) :=
  (flagPerm hJ f)⁻¹

noncomputable def stateVector (J : Submodule (ZMod 2) (RepresentationSpace K)) (N i : ℕ)
    (β : Finset (Fin (K + 1))) : RepresentationSpace K ⧸ J :=
  if i ≤ N then Submodule.Quotient.mk (Finsupp.single (0, i, 0, β) 1) else 0

noncomputable def stateTranslation (J : Submodule (ZMod 2) (RepresentationSpace K)) (N i : ℕ)
    (β : Finset (Fin (K + 1))) : Equiv.Perm (RepresentationSpace K ⧸ J) :=
  translation (stateVector J N i β)

variable {hJ} {N : ℕ}

theorem letterPerm_zero (t : Fin 4) (n : Fin K) : letterPerm hJ t n 0 = 0 := quotientPerm_zero

theorem flagPerm_zero (f : Fin (K + 1)) : flagPerm hJ f 0 = 0 := quotientPerm_zero

theorem letter_mem (t : Fin 4) (n : Fin K) : letter hJ t n ∈ additivePermSubgroup _ :=
  inv_mem quotientPerm_mem

theorem flagLetter_mem (f : Fin (K + 1)) : flagLetter hJ f ∈ additivePermSubgroup _ :=
  inv_mem quotientPerm_mem

theorem conjugate_letter (v : RepresentationSpace K ⧸ J) (t : Fin 4) (n : Fin K) :
    conjugate (translation v) (letter hJ t n) = translation (letterPerm hJ t n v) := by
  rw [conjugate_translation (letter_mem t n), letter, inv_inv]

theorem conjugate_letter_inv (v : RepresentationSpace K ⧸ J) (t : Fin 4) (n : Fin K) :
    conjugate (translation v) (letter hJ t n)⁻¹ = translation ((letterPerm hJ t n)⁻¹ v) := by
  rw [conjugate_translation (inv_mem (letter_mem t n)), inv_inv, letter]

theorem conjugate_flagLetter (v : RepresentationSpace K ⧸ J) (f : Fin (K + 1)) :
    conjugate (translation v) (flagLetter hJ f) = translation (flagPerm hJ f v) := by
  rw [conjugate_translation (flagLetter_mem f), flagLetter, inv_inv]

theorem commute_letter (t t' : Fin 4) (n m : Fin K) :
    Commute (letter hJ t n) (letter hJ t' m) :=
  (commute_quotientPerm (coordinateMap_letter_comm t t' n m _ _)).inv_inv

theorem commute_flagLetter (f f' : Fin (K + 1)) :
    Commute (flagLetter hJ f) (flagLetter hJ f') :=
  (commute_quotientPerm (flagMap_comm f f')).inv_inv

theorem commute_flagLetter_letter {f : Fin (K + 1)} {t : Fin 4} {n : Fin K}
    (h : f ≠ letterFlag t n) : Commute (flagLetter hJ f) (letter hJ t n) :=
  (commute_quotientPerm (flagMap_coordinateMap_comm h)).inv_inv

theorem letterPerm_stateVector_of_mem {t : Fin 4} {n : Fin K} {i : ℕ}
    {β : Finset (Fin (K + 1))} (h : letterFlag t n ∈ β) :
    letterPerm hJ t n (stateVector J N i β) = stateVector J N i β := by
  unfold stateVector
  split_ifs
  · exact congrArg Submodule.Quotient.mk (coordinateMap_single_of_mem (x := (0, i, 0, β)) h)
  · exact letterPerm_zero t n

theorem flagPerm_stateVector_of_mem {f : Fin (K + 1)} {i : ℕ} {β : Finset (Fin (K + 1))}
    (h : f ∈ β) : flagPerm hJ f (stateVector J N i β) = stateVector J N i β := by
  unfold stateVector
  split_ifs
  · exact congrArg Submodule.Quotient.mk (flagMap_single_of_mem (x := (0, i, 0, β)) h)
  · exact flagPerm_zero f

theorem flagPerm_stateVector {f : Fin (K + 1)} {i : ℕ} {β : Finset (Fin (K + 1))} (h : f ∉ β) :
    flagPerm hJ f (stateVector J N i β) = stateVector J N i β + stateVector J N i (insert f β) := by
  unfold stateVector
  split_ifs
  · show Submodule.Quotient.mk (flagMap f _) = _
    rw [flagMap_single, one_smul, flagImage_of_notMem h, Submodule.Quotient.mk_add]
    rfl
  · rw [flagPerm_zero, add_zero]

theorem letterPerm_one_stateVector {n : Fin K} {i : ℕ} {β : Finset (Fin (K + 1))}
    (h : n.succ ∉ β) :
    letterPerm hJ 1 n (stateVector J N i β) =
      letterPerm hJ 0 n (stateVector J N i β) + -stateVector J N i β := by
  unfold stateVector
  split_ifs
  · show Submodule.Quotient.mk (coordinateMap n tableB n.succ _) =
      Submodule.Quotient.mk (coordinateMap n tableG n.succ _) + _
    rw [coordinateMap_B_eq (x := (0, i, 0, β)) rfl h n.succ h, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_neg]
  · rw [letterPerm_zero, letterPerm_zero, neg_zero, add_zero]

theorem letterPerm_three_stateVector {n : Fin K} {i : ℕ} {β : Finset (Fin (K + 1))}
    (h : 0 ∉ β) :
    letterPerm hJ 3 n (stateVector J N i β) =
      letterPerm hJ 2 n (stateVector J N i β) + -stateVector J N i β := by
  unfold stateVector
  split_ifs
  · show Submodule.Quotient.mk (coordinateMap n tableB 0 _) =
      Submodule.Quotient.mk (coordinateMap n tableG 0 _) + _
    rw [coordinateMap_B_eq (x := (0, i, 0, β)) rfl h 0 h, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_neg]
  · rw [letterPerm_zero, letterPerm_zero, neg_zero, add_zero]

theorem letterPerm_two_stateVector {n : Fin K} {i : ℕ} {β : Finset (Fin (K + 1))}
    (h0 : 0 ∉ β) (h : n.succ ∉ β) :
    letterPerm hJ 2 n (stateVector J N i β) = letterPerm hJ 0 n (stateVector J N i β) := by
  unfold stateVector
  split_ifs
  · show Submodule.Quotient.mk (coordinateMap n tableG 0 _) =
      Submodule.Quotient.mk (coordinateMap n tableG n.succ _)
    rw [coordinateMap_G_flag_eq (x := (0, i, 0, β)) h0 n.succ h]
  · rw [letterPerm_zero, letterPerm_zero]

end Quotient

end RepresentationSpace

end B0151
