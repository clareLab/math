module

public import B0057.Construction
public import B0133.DifferenceUniqueness
public import B0133.Statements.Main

@[expose] public section

namespace B0133

open Finset B0057 B0057.Statements B0057.AffineInvariantFamily
open scoped BigOperators Classical

theorem eq_zero_of_toCircle_eq_zero (N : ℕ) [NeZero N] {a : ZMod N} (h : toCircle N a = 0) :
    a = 0 := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_zero_iff (NeZero.pos N), pow_one] at h
  have h1 : N ∣ a.val := by exact_mod_cast h
  have : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)
  exact (ZMod.val_eq_zero a).1 this

theorem isNonclassicalPoly_of_mem_carrier {p q a b k : ℕ} [hp : Fact p.Prime]
    (A : AdmissibleFamily p q a b k) {r : ℕ} {V : (Fin r → ZMod q) → ResidueTriple p}
    (hV : V ∈ A.family.carrier r) : IsNonclassicalPoly k V := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨h1, h2, h3⟩ := A.isNonclassicalPoly r V hV
  intro h x
  have key : ∀ (N : ℕ) [NeZero N] (π : ResidueTriple p →+ ZMod N),
      IsNonclassicalPoly k (fun y => toCircle N (π (V y))) → π (cubeDiff V h x) = 0 := by
    intro N _ π hπ
    apply eq_zero_of_toCircle_eq_zero N
    have e := mixedDiff_comp_hom ((toCircleHom N).comp π) V h univ x
    simp only [AddMonoidHom.comp_apply, toCircleHom_apply] at e
    rw [cubeDiff_eq_mixedDiff, ← e, ← cubeDiff_eq_mixedDiff]
    exact hπ h x
  refine Prod.ext (key (p ^ 2) (AddMonoidHom.fst _ _) h1)
    (Prod.ext (key p ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) h2)
      (key (p ^ 2) ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)) h3))

theorem card_cubeParameter_le {p q a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (A : AdmissibleFamily p q a b k) (M s : ℕ) :
    Fintype.card (CubeParameter (A.family.filtration M) s) ≤
      p ^ (5 * ∑ d ∈ range k,
        (d + 1) * (s + 1 + (s + 1)) * (M + (s + 1 + (s + 1))) ^ d) := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : Fin M → Fin (M + (s + 1 + (s + 1))) → ZMod q,
      h = fun i => Pi.single (Fin.castAdd (s + 1 + (s + 1)) i) 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (s + 1) → Fin (M + (s + 1 + (s + 1))) → ZMod q,
      c = fun j => Pi.single (Fin.natAdd M (Fin.castAdd (s + 1) j)) 1 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (s + 1) → Fin (M + (s + 1 + (s + 1))) → ZMod q,
      c' = fun j => Pi.single (Fin.natAdd M (Fin.natAdd (s + 1) j)) 1 := ⟨_, rfl⟩
  have happ : Fin.append h (Fin.append c c') = fun l => Pi.single l 1 := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun l => ?_) l
    · rw [Fin.append_left, hh]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Fin.append_right, Fin.append_left, hc]
      · rw [Fin.append_right, Fin.append_right, hc']
  have hL : HasLeftInverse (Fin.append h (Fin.append c c')) :=
    ⟨LinearMap.id, fun i => by rw [happ]; rfl⟩
  have hsurj := A.family.cubeMap_surjective h c c' hL
  choose Vf hVf using fun κ : CubeParameter (A.family.filtration M) s => hsurj (0, κ, 0)
  have hres : ∀ κ, A.family.restrictionHom h (Vf κ) = 0 := fun κ =>
    congrArg Prod.fst (hVf κ)
  have hmob : ∀ κ, A.family.mobiusHom h c (Vf κ) = κ := fun κ =>
    congrArg (fun T => T.2.1) (hVf κ)
  let T := Σ d : Fin k, Fin (d + 1) × Fin (s + 1 + (s + 1)) ×
    (Fin d → Fin (M + (s + 1 + (s + 1))))
  let Ψ : ((Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p) → T → ResidueTriple p :=
    fun W t => cubeDiff W (fun i => Pi.single
      (Fin.insertNth (α := fun _ => Fin (M + (s + 1 + (s + 1)))) t.2.1 (Fin.natAdd M t.2.2.1)
        t.2.2.2 i) (1 : ZMod q)) 0
  have hinj : Function.Injective fun κ : CubeParameter (A.family.filtration M) s =>
      Ψ (Vf κ : (Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p) := by
    intro κ κ' hΨ
    suffices hV : Vf κ = Vf κ' by rw [← hmob κ, ← hmob κ', hV]
    apply Subtype.ext
    have hWmem : (Vf κ : (Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p) -
        (Vf κ' : (Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p) ∈
        A.family.carrier (M + (s + 1 + (s + 1))) :=
      AddSubgroup.sub_mem _ (Vf κ).2 (Vf κ').2
    have hspan : ∀ (κ₀ : CubeParameter (A.family.filtration M) s) (t : Fin M → ZMod q),
        (Vf κ₀ : (Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p)
          (combination h t) = 0 := by
      intro κ₀ t
      have h1 : (Vf κ₀ : (Fin (M + (s + 1 + (s + 1))) → ZMod q) → ResidueTriple p)
          (0 + combination h t) = 0 :=
        congrArg (fun V : A.family.carrier M => (V : (Fin M → ZMod q) → ResidueTriple p) t)
          (hres κ₀)
      rwa [zero_add] at h1
    have hW0 := eq_zero_of_cubeDiff_single k _ (isNonclassicalPoly_of_mem_carrier A hWmem)
      (by
        intro d hd τ
        by_cases hall : ∀ i, (τ i : ℕ) < M
        · rw [cubeDiff]
          refine sum_eq_zero fun S _ => ?_
          have hpt : (0 : Fin (M + (s + 1 + (s + 1))) → ZMod q) +
              ∑ i ∈ S, Pi.single (τ i) (1 : ZMod q) =
              combination h (∑ i ∈ S, Pi.single (⟨τ i, hall i⟩ : Fin M) 1) := by
            rw [zero_add, map_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [combination_single, hh]
            exact congrArg (fun l => (Pi.single l (1 : ZMod q) :
              Fin (M + (s + 1 + (s + 1))) → ZMod q)) (Fin.ext rfl)
          rw [hpt, Pi.sub_apply, hspan, hspan, sub_zero, smul_zero]
        · simp only [not_forall, not_lt] at hall
          obtain ⟨j, hj⟩ := hall
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := j.2; omega⟩
          have hlt := (τ j).2
          obtain ⟨v, hv⟩ : ∃ v : Fin (s + 1 + (s + 1)), v = ⟨τ j - M, by omega⟩ := ⟨_, rfl⟩
          have hτj : τ j = Fin.natAdd M v := Fin.ext (by
            rw [hv]
            simp only [Fin.val_natAdd]
            omega)
          have hτ : τ = Fin.insertNth (α := fun _ => Fin (M + (s + 1 + (s + 1)))) j
              (Fin.natAdd M v) (Fin.removeNth j τ) := by
            rw [← hτj]
            exact (Fin.insertNth_self_removeNth j τ).symm
          have hΨt := congrFun hΨ ⟨⟨d', by omega⟩, j, v, Fin.removeNth j τ⟩
          rw [hτ, cubeDiff_sub_fun, sub_eq_zero]
          exact hΨt)
    exact sub_eq_zero.1 hW0
  have hcardR : Fintype.card (ResidueTriple p) = p ^ 5 := by
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have hcardT : Fintype.card T = ∑ d ∈ range k,
      (d + 1) * (s + 1 + (s + 1)) * (M + (s + 1 + (s + 1))) ^ d := by
    simp only [T, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    refine (Fin.sum_univ_eq_sum_range
      (fun d => (d + 1) * ((s + 1 + (s + 1)) * (M + (s + 1 + (s + 1))) ^ d)) k).trans ?_
    exact sum_congr rfl fun d _ => by ring
  calc Fintype.card (CubeParameter (A.family.filtration M) s)
      ≤ Fintype.card (T → ResidueTriple p) := Fintype.card_le_of_injective _ hinj
    _ = _ := by rw [Fintype.card_fun, hcardR, hcardT, ← pow_mul]

theorem card_cubeParameter_le_cubeParameterExponent {p q a b k : ℕ} [hp : Fact p.Prime]
    [NeZero q] (A : AdmissibleFamily p q a b k) (M : ℕ) :
    Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) ≤
      p ^ (5 * cubeParameterExponent k M) := by
  have := card_cubeParameter_le A M (k + 1)
  rw [show k + 1 + 1 + (k + 1 + 1) = 2 * k + 4 by ring,
    show M + (2 * k + 4) = M + 2 * k + 4 by ring] at this
  exact this

theorem cubeParameterExponent_le (k M : ℕ) (hk : 1 ≤ k) :
    cubeParameterExponent k M ≤ k ^ 2 * (2 * k + 4) ^ k * (M + 1) ^ (k - 1) := by
  unfold cubeParameterExponent
  have hterm : ∀ d ∈ range k, (d + 1) * (2 * k + 4) * (M + 2 * k + 4) ^ d ≤
      k * ((2 * k + 4) ^ k * (M + 1) ^ (k - 1)) := by
    intro d hd
    have hd' := mem_range.1 hd
    have h1 : M + 2 * k + 4 ≤ (2 * k + 4) * (M + 1) := by nlinarith
    have h2 : (M + 2 * k + 4) ^ d ≤ ((2 * k + 4) * (M + 1)) ^ (k - 1) :=
      (Nat.pow_le_pow_left h1 d).trans (Nat.pow_le_pow_right (by positivity) (by omega))
    rw [mul_pow] at h2
    have h3 : (2 * k + 4) ^ k = (2 * k + 4) * (2 * k + 4) ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc (d + 1) * (2 * k + 4) * (M + 2 * k + 4) ^ d
        ≤ k * (2 * k + 4) * ((2 * k + 4) ^ (k - 1) * (M + 1) ^ (k - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h2
      _ = k * ((2 * k + 4) ^ k * (M + 1) ^ (k - 1)) := by rw [h3]; ring
  calc ∑ d ∈ range k, (d + 1) * (2 * k + 4) * (M + 2 * k + 4) ^ d
      ≤ ∑ _d ∈ range k, k * ((2 * k + 4) ^ k * (M + 1) ^ (k - 1)) := sum_le_sum hterm
    _ = k ^ 2 * (2 * k + 4) ^ k * (M + 1) ^ (k - 1) := by
        rw [sum_const, card_range, smul_eq_mul]
        ring

end B0133
