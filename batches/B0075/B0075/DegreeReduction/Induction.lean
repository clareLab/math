module

public import B0075.DegreeReduction.FibreConstancy
public import B0075.DegreeReduction.Support

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

def characterHom {Q b : ℕ} [NeZero Q] (a : Fin b → ZMod Q) :
    (Fin b → ZMod Q) →+ UnitAddCircle :=
  AddMonoidHom.mk' (character a) (character_add a)

open scoped Classical in
theorem exists_refinement {p : ℕ} [hp : Fact p.Prime] {n E d b ℓ : ℕ} [NeZero (p ^ E)] (hd : 1 ≤ d)
    (hE : d - 1 ≤ E) {X : Type*} {φ : (Fin n → ZMod p) → X}
    (P : (Fin n → ZMod p) → Fin b → ZMod (p ^ E))
    (hP : ∀ i, IsNonclassicalPoly d (fun z => P z i))
    (L : (Fin n → ZMod p) → Fin ℓ → ZMod (p ^ E))
    (hL : ∀ i, IsNonclassicalPoly (d - 1) (fun z => L z i))
    (K : AddSubgroup (Fin b → ZMod (p ^ E))) (β : (Fin ℓ → ZMod (p ^ E)) → Fin b → ZMod (p ^ E))
    (Φ : (Fin b → ZMod (p ^ E)) → (Fin ℓ → ZMod (p ^ E)) → X) (hΦ : ∀ z, φ z = Φ (P z) (L z))
    (hK : ∀ z, P z - β (L z) ∈ K) (a : Fin b → ZMod (p ^ E)) (ha : ∃ x ∈ K, character a x ≠ 0)
    {S : ℕ} {τ : ℝ}
    (hS : ∀ P' : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly (d - 1 + 1) P' →
      τ ≤ ‖gowersNormPow (d - 1 + 1) (fun y => (AddCircle.toCircle (P' y) : ℂ))‖ →
        ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
          (F : (Fin m → UnitAddCircle) → UnitAddCircle),
          m ≤ S ∧ (∀ i, IsNonclassicalPoly (d - 1) (Q i)) ∧ ∀ x, P' x = F fun i => Q i x)
    (hbig : τ ≤ ‖gowersNormPow d (fun z => (AddCircle.toCircle (character a (P z)) : ℂ))‖) :
    ∃ (m : ℕ) (L' : (Fin n → ZMod p) → Fin (ℓ + m) → ZMod (p ^ E))
      (K' : AddSubgroup (Fin b → ZMod (p ^ E)))
      (β' : (Fin (ℓ + m) → ZMod (p ^ E)) → Fin b → ZMod (p ^ E))
      (Φ' : (Fin b → ZMod (p ^ E)) → (Fin (ℓ + m) → ZMod (p ^ E)) → X),
      m ≤ S ∧ (∀ i, IsNonclassicalPoly (d - 1) (fun z => L' z i)) ∧
      (univ.filter (· ∈ K')).card < (univ.filter (· ∈ K)).card ∧
      (∀ z, φ z = Φ' (P z) (L' z)) ∧ ∀ z, P z - β' (L' z) ∈ K' := by
  classical
  have hd1 : d - 1 + 1 = d := by omega
  have hθ := isNonclassicalPoly_character hP a
  obtain ⟨m, Qs, F, hm, hQs, hθF⟩ := hS (fun z => character a (P z)) (by rwa [hd1])
    (by rwa [hd1])
  have hnorm : ∀ i, ∃ Q' : (Fin n → ZMod p) → ZMod (p ^ E),
      IsNonclassicalPoly (d - 1) Q' ∧ ∀ z, Qs i z - Qs i 0 = ZMod.toAddCircle (Q' z) := by
    intro i
    have h1 : IsNonclassicalPoly (d - 1) (fun z => Qs i z - Qs i 0) :=
      (hQs i).sub (isNonclassicalPoly_const _ _)
    exact exists_zmod_of_isNonclassicalPoly h1 (sub_self _) hE
  choose Q' hQ' hQ'eq using hnorm
  let fst : (Fin (ℓ + m) → ZMod (p ^ E)) → Fin ℓ → ZMod (p ^ E) := fun y i => y (Fin.castAdd m i)
  let snd : (Fin (ℓ + m) → ZMod (p ^ E)) → Fin m → ZMod (p ^ E) := fun y i => y (Fin.natAdd ℓ i)
  let L' : (Fin n → ZMod p) → Fin (ℓ + m) → ZMod (p ^ E) := fun z =>
    Fin.append (L z) (fun i => Q' i z)
  have hfst : ∀ z, fst (L' z) = L z := fun z => funext fun i => Fin.append_left _ _ _
  have hsnd : ∀ z, snd (L' z) = fun i => Q' i z := fun z => funext fun i => Fin.append_right _ _ _
  let Ft : (Fin m → ZMod (p ^ E)) → UnitAddCircle := fun w =>
    F fun i => ZMod.toAddCircle (w i) + Qs i 0
  have hθ' : ∀ z, character a (P z) = Ft (snd (L' z)) := by
    intro z
    rw [hθF z, hsnd]
    congr 1
    funext i
    rw [← hQ'eq i z, sub_add_cancel]
  let ϑ : (Fin (ℓ + m) → ZMod (p ^ E)) → UnitAddCircle := fun y =>
    Ft (snd y) - character a (β (fst y))
  let pick : UnitAddCircle → Fin b → ZMod (p ^ E) := fun t =>
    if h : ∃ x ∈ K, character a x = t then h.choose else 0
  have hpick : ∀ t, (∃ x ∈ K, character a x = t) → pick t ∈ K ∧ character a (pick t) = t := by
    intro t ht
    simp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact ht.choose_spec
  let K' : AddSubgroup (Fin b → ZMod (p ^ E)) := K ⊓ (characterHom a).ker
  refine ⟨m, L', K', fun y => β (fst y) + pick (ϑ y), fun x y => Φ x (fst y), hm, ?_, ?_,
    fun z => by show φ z = Φ (P z) (fst (L' z)); rw [hfst]; exact hΦ z, fun z => ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [L', Fin.append_left] using hL i
    · simpa only [L', Fin.append_right] using hQ' i
  · obtain ⟨x₀, hx₀K, hx₀⟩ := ha
    refine card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩, fun hsub => ?_⟩
    · exact (AddSubgroup.mem_inf.1 (mem_filter.1 hx).2).1
    · have h1 := hsub (mem_filter.2 ⟨mem_univ _, hx₀K⟩)
      have h2 := (AddSubgroup.mem_inf.1 (mem_filter.1 h1).2).2
      rw [AddMonoidHom.mem_ker] at h2
      exact hx₀ h2
  · have hϑ : ϑ (L' z) = character a (P z - β (L z)) := by
      simp only [ϑ, hfst, character_sub, ← hθ']
    obtain ⟨hpK, hpχ⟩ := hpick (ϑ (L' z)) ⟨P z - β (L z), hK z, hϑ.symm⟩
    have hmem : P z - (β (fst (L' z)) + pick (ϑ (L' z))) =
        (P z - β (L z)) - pick (ϑ (L' z)) := by
      rw [hfst]
      abel
    refine AddSubgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [hmem]
      exact K.sub_mem (hK z) hpK
    · rw [AddMonoidHom.mem_ker]
      show character a _ = 0
      rw [hmem, character_sub, hpχ, hϑ, sub_self]

universe u

open scoped Classical in
theorem exists_degree_reduction (p : ℕ) [hp : Fact p.Prime] (k N d b E : ℕ) [NeZero (p ^ E)]
    (hd : k + 1 ≤ d) (hE : d - 1 ≤ E) :
    ∃ Λ : ℕ, ∀ (n : ℕ) (X : Type u) [Fintype X] [DecidableEq X] (S : Nilspace X), S.IsStep k →
      Fintype.card X ≤ N → ∀ φ : (Fin n → ZMod p) → X,
      (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism S.toCubeStructure φ →
      ∀ P : (Fin n → ZMod p) → Fin b → ZMod (p ^ E), (∀ i, IsNonclassicalPoly d (fun z => P z i)) →
      ∀ Φ₀ : (Fin b → ZMod (p ^ E)) → X, (∀ z, φ z = Φ₀ (P z)) →
        ∃ (ℓ : ℕ) (L : (Fin n → ZMod p) → Fin ℓ → ZMod (p ^ E))
          (Φ : (Fin ℓ → ZMod (p ^ E)) → X), ℓ ≤ Λ ∧
          (∀ i, IsNonclassicalPoly (d - 1) (fun z => L z i)) ∧ ∀ z, φ z = Φ (L z) := by
  set Q := p ^ E with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  let Mf : ℕ → ℕ := fun ℓ => 2 ^ ((d - 1) * (1 * (Q ^ ℓ) ^ 2 - 1))
  have hMmono : Monotone Mf := by
    intro ℓ ℓ' h
    refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_)
    have : Q ^ ℓ ≤ Q ^ ℓ' := Nat.pow_le_pow_right hQ1 h
    have : (Q ^ ℓ) ^ 2 ≤ (Q ^ ℓ') ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hMpos : ∀ ℓ, 0 < Mf ℓ := fun ℓ => by positivity
  let τf : ℕ → ℝ := fun ℓ => 1 / (2 * Mf ℓ * ((N : ℝ) + 1) ^ (2 ^ (k + 1) + 1) * (Q : ℝ) ^ b)
  have hτpos : ∀ ℓ, 0 < τf ℓ := fun ℓ => by
    have := hMpos ℓ
    have : (0 : ℝ) < Q := by exact_mod_cast hQ1
    positivity
  have hinv : ∀ ℓ : ℕ, ∃ S : ℕ, ∀ (n : ℕ) (P' : (Fin n → ZMod p) → UnitAddCircle),
      IsNonclassicalPoly (d - 1 + 1) P' →
      τf ℓ ^ (2 ^ d) ≤ ‖gowersNormPow (d - 1 + 1) (fun y => (AddCircle.toCircle (P' y) : ℂ))‖ →
        ∃ (m : ℕ) (Qs : Fin m → (Fin n → ZMod p) → UnitAddCircle)
          (F : (Fin m → UnitAddCircle) → UnitAddCircle),
          m ≤ S ∧ (∀ i, IsNonclassicalPoly (d - 1) (Qs i)) ∧ ∀ x, P' x = F fun i => Qs i x :=
    fun ℓ => exists_inverse p (d - 1) (pow_pos (hτpos ℓ) _)
  choose Sf hSf using hinv
  let ℓs : ℕ → ℕ := fun j => Nat.rec 0 (fun _ acc => acc + Sf acc) j
  have hℓs_succ : ∀ j, ℓs (j + 1) = ℓs j + Sf (ℓs j) := fun j => rfl
  have hℓs_mono : Monotone ℓs := monotone_nat_of_le_succ fun j => by
    rw [hℓs_succ]
    exact Nat.le_add_right _ _
  refine ⟨ℓs (Q ^ b), fun n X _ _ S hk hN φ hφ P hP Φ₀ hΦ₀ => ?_⟩
  have hcardB : Fintype.card (Fin b → ZMod Q) = Q ^ b := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have key : ∀ t (ℓ : ℕ) (L : (Fin n → ZMod p) → Fin ℓ → ZMod Q) (K : AddSubgroup (Fin b → ZMod Q))
      (β : (Fin ℓ → ZMod Q) → Fin b → ZMod Q) (Φ : (Fin b → ZMod Q) → (Fin ℓ → ZMod Q) → X),
      (univ.filter (· ∈ K)).card = t → ℓ ≤ ℓs (Q ^ b - t) →
      (∀ i, IsNonclassicalPoly (d - 1) (fun z => L z i)) → (∀ z, φ z = Φ (P z) (L z)) →
      (∀ z, P z - β (L z) ∈ K) →
        ∃ (ℓ' : ℕ) (L' : (Fin n → ZMod p) → Fin ℓ' → ZMod Q) (Φ' : (Fin ℓ' → ZMod Q) → X),
          ℓ' ≤ ℓs (Q ^ b) ∧ (∀ i, IsNonclassicalPoly (d - 1) (fun z => L' z i)) ∧
            ∀ z, φ z = Φ' (L' z) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro ℓ L K β Φ hKt hℓ hL hΦ hK
    have htB : t ≤ Q ^ b := by
      rw [← hKt, ← hcardB]
      exact card_le_univ _
    by_cases hsmall : ∀ a, (∃ x ∈ K, character a x ≠ 0) →
        ‖gowersNormPow d (fun z => (AddCircle.toCircle (character a (P z)) : ℂ))‖ <
          τf (ℓs (Q ^ b - t)) ^ (2 ^ d)
    · have hCcard : Nat.card (Fin ℓ → ZMod Q) = p ^ (E * ℓ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hQ,
          ← pow_mul]
      have hLvec : IsNonclassicalPoly (d - 1) L := IsNonclassicalPoly.pi hL
      have hM : ∀ z, Fintype.card (Fin n → ZMod p) ≤
          Mf ℓ * #(univ.filter fun z' => L z' = L z) := by
        intro z
        have h1 := card_le_two_pow_mul_card_fibre hp.out hCcard hLvec z
        have h2 : Nat.card (Fin ℓ → ZMod Q) = Q ^ ℓ := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [h2] at h1
        exact h1
      have hτ : τf (ℓs (Q ^ b - t)) * Mf ℓ * (Fintype.card X : ℝ) ^ (2 ^ (k + 1) + 1) *
          (Q : ℝ) ^ b < 1 := by
        have hM1 : (Mf ℓ : ℝ) ≤ Mf (ℓs (Q ^ b - t)) := by exact_mod_cast hMmono hℓ
        have hX1 : (Fintype.card X : ℝ) ^ (2 ^ (k + 1) + 1) ≤
            ((N : ℝ) + 1) ^ (2 ^ (k + 1) + 1) := by
          have : (Fintype.card X : ℝ) ≤ N + 1 := by
            have : (Fintype.card X : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) this _
        have hQb : (0 : ℝ) < (Q : ℝ) ^ b := by
          have : (0 : ℝ) < Q := by exact_mod_cast hQ1
          positivity
        have hMp : (0 : ℝ) < Mf (ℓs (Q ^ b - t)) := by exact_mod_cast hMpos _
        have hNp : (0 : ℝ) < ((N : ℝ) + 1) ^ (2 ^ (k + 1) + 1) := by positivity
        have heq : τf (ℓs (Q ^ b - t)) * Mf (ℓs (Q ^ b - t)) * ((N : ℝ) + 1) ^ (2 ^ (k + 1) + 1) *
            (Q : ℝ) ^ b = 1 / 2 := by
          simp only [τf]
          field_simp
        have hτ0 := hτpos (ℓs (Q ^ b - t))
        have h1 := mul_le_mul_of_nonneg_left hM1 hτ0.le
        have h2 := mul_le_mul h1 hX1 (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 hQb.le
        linarith
      have hconst := eq_of_small_gowersNormPow S hk hφ hd P L hL K β Φ hΦ hK (Mf ℓ) hM
        (hτpos _).le hτ hsmall
      have : Nonempty (Fin n → ZMod p) := ⟨0⟩
      refine ⟨ℓ, L, fun y => φ (Function.invFun L y), hℓ.trans (hℓs_mono (Nat.sub_le _ _)), hL,
        fun z => hconst z _ (Function.invFun_eq ⟨z, rfl⟩).symm⟩
    · push Not at hsmall
      obtain ⟨a, ha, hbig⟩ := hsmall
      obtain ⟨m, L', K', β', Φ', hm, hL', hcard, hΦ', hK'⟩ :=
        exists_refinement (by omega) hE P hP L hL K β Φ hΦ hK a ha (hSf (ℓs (Q ^ b - t)) n) hbig
      rw [hKt] at hcard
      refine ih _ hcard (ℓ + m) L' K' β' Φ' rfl ?_ hL' hΦ' hK'
      calc ℓ + m ≤ ℓs (Q ^ b - t) + Sf (ℓs (Q ^ b - t)) := Nat.add_le_add hℓ hm
        _ = ℓs (Q ^ b - t + 1) := (hℓs_succ _).symm
        _ ≤ _ := hℓs_mono (show Q ^ b - t + 1 ≤ Q ^ b - #(univ.filter (· ∈ K')) by omega)
  have htop : (univ.filter (· ∈ (⊤ : AddSubgroup (Fin b → ZMod Q)))).card = Q ^ b := by
    rw [← hcardB, ← card_univ]
    congr 1
    ext x
    simp
  obtain ⟨ℓ', L', Φ', hℓ', hL', hΦ'⟩ := key (Q ^ b) 0 (fun _ i => i.elim0) ⊤ (fun _ => 0)
    (fun x _ => Φ₀ x) htop (Nat.zero_le _) (fun i => i.elim0) (fun z => hΦ₀ z)
    (fun z => AddSubgroup.mem_top _)
  exact ⟨ℓ', L', Φ', hℓ', hL', hΦ'⟩

end

end B0075
