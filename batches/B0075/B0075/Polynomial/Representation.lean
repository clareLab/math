module

public import B0075.Structure.Order
public import B0075.Polynomial.GroupRing
public import B0075.Structure.Bundle

@[expose] public section

namespace B0075

open Finset

universe u v

def representationDegree (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => representationDegree N m * (N ^ (2 ^ (m + 3) + 1) + 1) + (m + 2)

theorem exists_polynomial_representation {p : ℕ} (hp : p.Prime) (N k : ℕ) :
    ∀ (Z : Type u) [AddCommGroup Z] (X : Type v) [Finite X] (S : Nilspace X), S.IsStep k →
      (∃ r, Nat.card X = p ^ r) → Nat.card X ≤ N → ∀ φ : Z → X,
        (CubeStructure.degree 1 Z).IsMorphism S.toCubeStructure φ →
        ∃ (C : Type v) (_ : AddCommGroup C) (_ : Finite C) (Q : Z → C) (F : C → X),
          Nat.card C = Nat.card X ∧ IsNonclassicalPoly (representationDegree N k) Q ∧
            ∀ z, φ z = F (Q z) := by
  induction k with
  | zero =>
    intro Z _ X _ S hk _ _ φ _
    have := Nilspace.subsingleton_of_isStep_zero hk
    have : Unique X := ⟨⟨φ 0⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨PUnit, inferInstance, inferInstance, fun _ => 0, fun _ => φ 0, by simp,
      isNonclassicalPoly_const _ _, fun _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    classical
    intro Z _ X _ S hk hr hN φ hφ
    obtain ⟨r, hr⟩ := hr
    have : Finite (S.Factor m) := Quotient.finite _
    have hcard := Nilspace.card_eq_card_factor_mul (N := S) m hk
    have hX : 0 < Nat.card X := Nat.card_pos_iff.2 ⟨⟨φ 0⟩, inferInstance⟩
    obtain ⟨r', -, hr'⟩ := (Nat.dvd_prime_pow hp).1
      (show Nat.card (S.Factor m) ∣ p ^ r from hr ▸ hcard ▸ dvd_mul_right _ _)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1
      (show Nat.card (S.StructureGroup m hk) ∣ p ^ r from hr ▸ hcard ▸ dvd_mul_left _ _)
    have hG0 : Nat.card (S.StructureGroup m hk) ≠ 0 := by
      rw [ha]
      exact pow_ne_zero _ hp.ne_zero
    have : Finite (S.StructureGroup m hk) := Nat.finite_of_card_ne_zero hG0
    have hGexp : ∀ τ : S.StructureGroup m hk, p ^ a • τ = 0 := fun τ => by
      rw [← ha]
      exact card_nsmul_eq_zero'
    have hX'N : Nat.card (S.Factor m) ≤ N :=
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hG0)).trans (hcard ▸ hN)
    have haN : a ≤ N := (Nat.lt_pow_self hp.one_lt).le.trans
      (ha ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by
        rw [hr']; exact pow_ne_zero _ hp.ne_zero))).trans (hcard ▸ hN))
    let φ' : Z → S.Factor m := fun z => S.factorMap m (φ z)
    have hφ' : (CubeStructure.degree 1 Z).IsMorphism (S.factor m).toCubeStructure φ' :=
      fun n c hc => ⟨φ ∘ c, hφ n c hc, rfl⟩
    obtain ⟨C', _, _, Q', F', hC', hQ', hφQ⟩ :=
      ih Z (S.Factor m) (S.factor m) (S.factor_isStep m) ⟨r', hr'⟩ hX'N φ' hφ'
    let s : S.Factor m → X := Quotient.out
    let L : ((Fin (m + 2) → Fin 2) → S.Factor m) → (Fin (m + 2) → Fin 2) → X := fun d =>
      if hd : d ∈ (S.factor m).cube (m + 2) then Classical.choose hd else fun ω => s (d ω)
    have hL : ∀ d ∈ (S.factor m).cube (m + 2), L d ∈ S.cube (m + 2) ∧
        d = S.factorMap m ∘ L d := fun d hd => by
      simp only [L, dite_eq_left hd]
      exact Classical.choose_spec hd
    let Ψ : ((Fin (m + 2) → Fin 2) → C') → S.StructureGroup m hk := fun y =>
      -mobius (fun ω => Nilspace.difference hk (L (fun ω => F' (y ω)) ω) (s (F' (y ω)))) univ
    let q : Z → S.StructureGroup m hk := fun z => Nilspace.difference hk (s (φ' z)) (φ z)
    have hstep : ∀ (h : Fin (m + 2) → Z) (z : Z),
        cubeDiff q h z = Ψ (fun ω => Q' (z + ∑ i ∈ support ω, h i)) := by
      intro h z
      set γ : (Fin (m + 2) → Fin 2) → Z := fun ω => z + ∑ i ∈ support ω, h i with hγ
      set d : (Fin (m + 2) → Fin 2) → S.Factor m := fun ω => F' (Q' (γ ω)) with hd
      have hdφ : ∀ ω, d ω = φ' (γ ω) := fun ω => (hφQ (γ ω)).symm
      have hc : φ ∘ γ ∈ S.cube (m + 2) := hφ _ _ (parallelepiped_mem z h)
      have hdc : d ∈ (S.factor m).cube (m + 2) := ⟨φ ∘ γ, hc, funext hdφ⟩
      obtain ⟨hLc, hLd⟩ := hL d hdc
      have hrel : ∀ ω, S.Rel m (L d ω) (φ (γ ω)) := fun ω =>
        Nilspace.factorMap_eq_iff.1 ((congrFun hLd ω).symm.trans (hdφ ω))
      have hrel1 : ∀ ω, S.Rel m (L d ω) (s (d ω)) := fun ω =>
        Nilspace.factorMap_eq_iff.1 ((congrFun hLd ω).symm.trans
          (Nilspace.factorMap_out (d ω)).symm)
      have hrel2 : ∀ ω, S.Rel m (s (d ω)) (φ (γ ω)) := fun ω => by
        rw [hdφ ω]
        exact Nilspace.rel_out_factorMap m _
      have hdeg := Nilspace.isDegreeLT_difference (hk := hk)
        (Nilspace.mem_cubeOn_fin.2 hLc) (Nilspace.mem_cubeOn_fin.2 hc) hrel
      have h0 := mobius_univ_eq_zero hdeg (by simp)
      have hsplit : (fun ω => Nilspace.difference hk (L d ω) ((φ ∘ γ) ω)) =
          fun ω => q (γ ω) + Nilspace.difference hk (L d ω) (s (d ω)) := by
        funext ω
        rw [Function.comp_apply, ← Nilspace.difference_add_difference (hrel1 ω) (hrel2 ω)]
        simp only [q, hdφ ω]
      rw [hsplit, mobius_add, mobius_parallelepiped] at h0
      exact eq_neg_of_add_eq_zero_left h0
    let G : Z × (Fin (m + 2) → Z) → (Fin (m + 2) → Fin 2) → C' := fun w ω =>
      Q' (w.1 + ∑ i ∈ support ω, w.2 i)
    have hG : IsNonclassicalPoly (representationDegree N m) G := by
      refine IsNonclassicalPoly.pi fun ω => ?_
      let Lω : Z × (Fin (m + 2) → Z) →+ Z :=
        AddMonoidHom.mk' (fun w => w.1 + ∑ i ∈ support ω, w.2 i) fun w w' => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
          abel
      have := hQ'.comp_addMonoidHom Lω 0
      convert this using 2 with w
      simp [Lω, G]
    have hCcard : Nat.card ((Fin (m + 2) → Fin 2) → C') = p ^ (r' * 2 ^ (m + 2)) := by
      rw [Nat.card_fun, hC', hr', Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_mul]
    have hΨG := isNonclassicalPoly_comp hp hCcard hGexp hG Ψ
    have hq := IsNonclassicalPoly.of_cubeDiff (t := m + 2) (f := q) fun h => by
      have := hΨG.comp_addMonoidHom (AddMonoidHom.inl Z (Fin (m + 2) → Z)) (0, h)
      convert this using 1
      funext z
      rw [hstep]
      simp [G]
    have hCle : Nat.card ((Fin (m + 2) → Fin 2) → C') ≤ N ^ 2 ^ (m + 2) := by
      rw [Nat.card_fun, hC', Nat.card_fun, Nat.card_fin, Nat.card_fin]
      exact Nat.pow_le_pow_left hX'N _
    have hM : a * Nat.card ((Fin (m + 2) → Fin 2) → C') ^ 2 ≤ N ^ (2 ^ (m + 3) + 1) := by
      calc a * Nat.card ((Fin (m + 2) → Fin 2) → C') ^ 2 ≤ N * (N ^ 2 ^ (m + 2)) ^ 2 :=
            Nat.mul_le_mul haN (Nat.pow_le_pow_left hCle 2)
        _ = N ^ (2 ^ (m + 3) + 1) := by
          rw [← pow_mul, mul_comm, ← pow_succ]
          ring_nf
    have hle : representationDegree N m *
        (a * Nat.card ((Fin (m + 2) → Fin 2) → C') ^ 2 - 1) + (m + 2) ≤
        representationDegree N (m + 1) := by
      simp only [representationDegree]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hle' : representationDegree N m ≤ representationDegree N (m + 1) := by
      simp only [representationDegree]
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
    refine ⟨C' × S.StructureGroup m hk, inferInstance, inferInstance, fun z => (Q' z, q z),
      fun y => y.2 +ᵥ s (F' y.1), ?_, (hQ'.mono hle').prodMk (hq.mono hle), fun z => ?_⟩
    · rw [Nat.card_prod, hC', hcard]
    · change φ z = q z +ᵥ s (F' (Q' z))
      rw [← hφQ z]
      exact (Nilspace.difference_vadd (Nilspace.rel_out_factorMap m (φ z))).symm

theorem exists_zmod_factorisation {p q : ℕ} [Fact (1 < q)] (hp : p.Prime)
    (hpq : (p : ZMod q) = 0) (N k : ℕ) (Z : Type u) [AddCommGroup Z] (X : Type v) [Finite X]
    (S : Nilspace X) (hk : S.IsStep k) (hr : ∃ r, Nat.card X = p ^ r) (hN : Nat.card X ≤ N)
    (φ : Z → X) (hφ : (CubeStructure.degree 1 Z).IsMorphism S.toCubeStructure φ) :
    ∃ (m : ℕ) (g : Z → Fin m → ZMod q) (h : (Fin m → ZMod q) → X), m ≤ N ∧
      IsNonclassicalPoly (representationDegree N k * N ^ 2) g ∧ φ = h ∘ g := by
  classical
  obtain ⟨C, _, _, Q, F, hC, hQ, hφQ⟩ := exists_polynomial_representation hp N k Z X S hk hr hN φ hφ
  obtain ⟨r, hr⟩ := hr
  let e : C ≃ Fin (Nat.card C) := Finite.equivFin C
  let R : C → Fin (Nat.card C) → ZMod q := fun c i => if e c = i then 1 else 0
  have hR : Function.Injective R := by
    intro c c' h
    have h1 := congrFun h (e c)
    by_contra hne
    have hne' : e c' ≠ e c := fun h2 => hne (e.injective h2).symm
    simp [R, hne'] at h1
  have hexp : ∀ y : Fin (Nat.card C) → ZMod q, p ^ 1 • y = 0 := fun y => by
    funext i
    rw [Pi.smul_apply, pow_one, nsmul_eq_mul, hpq, zero_mul, Pi.zero_apply]
  have hg := isNonclassicalPoly_comp hp (hC.trans hr) hexp hQ R
  have hCN : Nat.card C ≤ N := hC ▸ hN
  refine ⟨Nat.card C, fun z => R (Q z), fun y => F (Function.invFun R y), hCN, hg.mono ?_, ?_⟩
  · have h2 : 1 * Nat.card C ^ 2 - 1 ≤ N ^ 2 := by
      have := Nat.pow_le_pow_left hCN 2
      omega
    exact Nat.mul_le_mul_left _ h2
  · funext z
    simp only [Function.comp_apply, Function.leftInverse_invFun hR (Q z)]
    exact hφQ z

end B0075
