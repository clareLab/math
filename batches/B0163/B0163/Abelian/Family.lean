module

public import B0163.Abelian.Reduction
public import B0163.Abelian.CommutatorAverage
public import B0163.Abelian.Differentiation
public import B0163.Abelian.CharacterBasis
public import B0163.Abelian.Pigeonhole

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
  [DecidableEq F] {d : ℕ}

theorem card_carrySet_mul_le {M B H : ℕ} [NeZero M] (hwrap : r * B * d ≤ M * H)
    {u : (Fin r → ℤ) × F} (hu : u ∈ box r F B) :
    (carrySet (reduction r F M) (symmetricLift r F M) u).card * d ≤
      Fintype.card ((Fin r → ZMod M) × F) * H := by
  have h := card_carrySet_le (M := M) hu
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp at h
    simp [h]
  · have e : M ^ r = M ^ (r - 1) * M := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    calc (carrySet (reduction r F M) (symmetricLift r F M) u).card * d ≤
          r * B * M ^ (r - 1) * Fintype.card F * d := Nat.mul_le_mul_right _ h
      _ = M ^ (r - 1) * Fintype.card F * (r * B * d) := by ring
      _ ≤ M ^ (r - 1) * Fintype.card F * (M * H) := Nat.mul_le_mul_left _ hwrap
      _ = M ^ r * Fintype.card F * H := by rw [e]; ring

theorem exists_near_family (hF : (Fintype.card F : k) ≠ 0) (g : (Fin r → ℤ) × F → GL (Fin d) k)
    (hg0 : g 0 = 1) (H : ℕ)
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    {L b M : ℕ} [NeZero M] (hM : (M : k) ≠ 0) (hMb : 2 * (b + 2 * L) < M)
    (hwrap : r * (b + 2 * L) * d ≤ M * H) (hb : 129 * (r * (2 * (2 * L))) ≤ 2 * b + 1) :
    ∃ Z : (Fin r → ℤ) × F → Matrix (Fin d) (Fin d) k,
      (box r F L).card * ((blockHankel Z (box r F L)).rank - d + (Z 0 - 1).rank) +
        ∑ u ∈ box r F L, (Z u - g u).rank ≤ 774 * H * (box r F L).card := by
  classical
  set K := (Fin r → ZMod M) × F
  set m := Fintype.card K with hm
  have hK : (m : k) ≠ 0 := by
    rw [hm, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ hM) hF
  have hmpos : 0 < m := Fintype.card_pos
  set π := reduction r F M
  set σ := symmetricLift r F M
  set τA := translation k K (Fin d)
  set B := conjugateTranslation (fun z => g (σ z))
  have hclaim : ∀ u ∈ box r F (b + 2 * L),
      (((B (Multiplicative.ofAdd (π u)) : GL (Fin d × K) k) : Matrix (Fin d × K) (Fin d × K) k) -
        blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))).rank ≤ 2 * m * H := by
    intro u hu
    have h1 : _ ≤ m * H + (carrySet π σ u).card * d := rank_conjugateTranslation_sub_le g hg π σ u
    have h2 : (carrySet π σ u).card * d ≤ m * H := card_carrySet_mul_le (M := M) hwrap hu
    have : 2 * m * H = m * H + m * H := by ring
    exact h1.trans (by omega)
  have hcomm : ∀ u ∈ box r F (b + 2 * L), ∀ x : K,
      (((B (Multiplicative.ofAdd (π u)) : GL (Fin d × K) k) : Matrix (Fin d × K) (Fin d × K) k) *
          (τA (Multiplicative.ofAdd x) : Matrix (Fin d × K) (Fin d × K) k) -
        (τA (Multiplicative.ofAdd x) : Matrix (Fin d × K) (Fin d × K) k) *
          (B (Multiplicative.ofAdd (π u)) : Matrix (Fin d × K) (Fin d × K) k)).rank ≤
        4 * m * H := by
    intro u hu x
    have h1 : _ ≤ 2 * (m * H + (carrySet π σ u).card * d) :=
      rank_commutator_conjugateTranslation_le g hg π σ u x
    have h2 : (carrySet π σ u).card * d ≤ m * H := card_carrySet_mul_le (M := M) hwrap hu
    rw [← rank_neg, neg_sub]
    have : 4 * m * H = 2 * (m * H + m * H) := by ring
    exact h1.trans (by omega)
  set σ' := Multiplicative K
  set φ := constantEmbedding k σ'
  set Bk : Multiplicative K →* GL (Fin d × K) (FractionRing (MvPolynomial σ' k)) :=
    (Units.map (RingHom.mapMatrix φ).toMonoidHom).comp B
  set Q := reducedBox r F M b
  set P := reducedBox r F M (2 * L)
  have hQ : Q.Nonempty := ⟨_, Finset.mem_image.2 ⟨0, zero_mem_box b, rfl⟩⟩
  have hP : ∀ v ∈ P, (((Q.image (v * ·)) \ Q).card : ℝ) ≤ 1 / 128 * Q.card := by
    intro v hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
    exact card_image_reducedBox_sdiff_le hMb hb hv'
  have hc : ∀ x : Multiplicative K,
      (((τA x : Matrix (Fin d × K) (Fin d × K) k).map φ) *
          (∑ v ∈ P, indeterminate k v • ((B v : Matrix (Fin d × K) (Fin d × K) k)).map φ) -
        (∑ v ∈ P, indeterminate k v • ((B v : Matrix (Fin d × K) (Fin d × K) k)).map φ) *
          (τA x : Matrix (Fin d × K) (Fin d × K) k).map φ).rank ≤ 32 * m * H := by
    intro x
    have h := rank_commutator_sum_le Bk ((τA x : Matrix (Fin d × K) (Fin d × K) k).map φ)
      (4 * m * H) hQ (fun q hq => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
        have h1 := hcomm u (box_mono (by omega) hu) (Multiplicative.toAdd x)
        rw [ofAdd_toAdd] at h1
        show ((((B (Multiplicative.ofAdd (π u)) : Matrix (Fin d × K) (Fin d × K) k).map φ) *
          (τA x : Matrix (Fin d × K) (Fin d × K) k).map φ -
          (τA x : Matrix (Fin d × K) (Fin d × K) k).map φ *
          ((B (Multiplicative.ofAdd (π u)) : Matrix (Fin d × K) (Fin d × K) k)).map φ)).rank ≤ _
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ), rank_map_eq]
        exact h1) P hP (fun v => indeterminate k v)
    have e : (32 : ℕ) * m * H = 8 * (4 * m * H) := by ring
    rw [e]
    exact h
  obtain ⟨s, J, T, X, E, Fm, hs, hX⟩ := exists_derivative_factorisation τA
    (by rw [Fintype.card_multiplicative]; exact hK) P
    (fun v => (B v : Matrix (Fin d × K) (Fin d × K) k)) (32 * m * H) hc
  have : Fintype (Multiplicative K →* kˣ) := @Fintype.ofFinite _ (finite_characters hK)
  have hcard : Fintype.card (Multiplicative K →* kˣ) = m := card_characters hK
  set e : Fin m ≃ (Multiplicative K →* kˣ) := (Fintype.equivFinOfCardEq hcard).symm
  have hτA : ∀ x : K, (τA (Multiplicative.ofAdd x) : Matrix (Fin d × K) (Fin d × K) k) =
      blockTranslation x (fun _ => (1 : Matrix (Fin d) (Fin d) k)) := fun x =>
    translation_val (Fin d) x
  let X' : (Fin r → ℤ) × F → Matrix (Fin d × K) (Fin d × K) k := fun u =>
    if Multiplicative.ofAdd (π u) ∈ P then X (Multiplicative.ofAdd (π u)) else 0
  have hX'comm : ∀ u (x : K), blockTranslation x (fun _ => (1 : Matrix (Fin d) (Fin d) k)) *
      X' u = X' u * blockTranslation x (fun _ => (1 : Matrix (Fin d) (Fin d) k)) := by
    intro u x
    by_cases hu : Multiplicative.ofAdd (π u) ∈ P
    · simp only [X', ite_eq_left hu]
      have := (hX _ hu).1 (Multiplicative.ofAdd x)
      rwa [hτA] at this
    · simp only [X', ite_eq_right hu, Matrix.mul_zero, Matrix.zero_mul]
  let Y : (Fin r → ℤ) × F → Matrix (Fin m × Fin d) (Fin m × Fin d) k := fun u =>
    characterBasisInv (Fin d) e * X' u * characterBasis (Fin d) e
  have hYt : ∀ u, (Y u).BlockTriangular Prod.fst := fun u =>
    blockTriangular_characterBasisInv_mul_mul hK e (X' u) (hX'comm u)
  have hBmul : ∀ a b, (B (Multiplicative.ofAdd (π (a + b))) : Matrix (Fin d × K) (Fin d × K) k) =
      (B (Multiplicative.ofAdd (π a)) : Matrix (Fin d × K) (Fin d × K) k) *
        (B (Multiplicative.ofAdd (π b)) : Matrix (Fin d × K) (Fin d × K) k) := by
    intro a b
    rw [map_add, ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨pp, qq, hpp, hqq, hHk⟩ := exists_sum_rank_blockHankel_le (box r F L) Y hYt
    (fun a => characterBasisInv (Fin d) e *
      (B (Multiplicative.ofAdd (π a)) : Matrix (Fin d × K) (Fin d × K) k))
    (fun b => (B (Multiplicative.ofAdd (π b)) : Matrix (Fin d × K) (Fin d × K) k) *
      characterBasis (Fin d) e)
    (T * characterBasis (Fin d) e) (characterBasisInv (Fin d) e * J) (fun a ha b hb => by
      have hab : Multiplicative.ofAdd (π (a + b)) ∈ P := Finset.mem_image.2 ⟨a + b, by
        have := add_mem_box ha hb
        rwa [← two_mul] at this, rfl⟩
      refine ⟨characterBasisInv (Fin d) e * E (Multiplicative.ofAdd (π (a + b))),
        Fm (Multiplicative.ofAdd (π (a + b))) * characterBasis (Fin d) e, ?_⟩
      have h := (hX _ hab).2
      rw [sub_eq_iff_eq_add] at h
      simp only [Y, X', ite_eq_left hab]
      rw [h, hBmul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel)
  have hps : ∑ i, (1 - pp i).rank ≤ s := hpp.trans ((rank_mul_le_left _ _).trans
    ((rank_le_card_height T).trans (by simp)))
  have hqs : ∑ i, (1 - qq i).rank ≤ s := hqq.trans ((rank_mul_le_right _ _).trans
    ((rank_le_card_width J).trans (by simp)))
  have hHm : ∑ i, (blockHankel (fun u => qq i * diagonalBlock (Y u) i * pp i) (box r F L)).rank ≤
      m * d := by
    refine hHk.trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hYsum : ∀ u ∈ box r F L, ∑ i, (diagonalBlock (Y u) i -
      characterValue (e i) (π u) • (g u : Matrix (Fin d) (Fin d) k)).rank ≤ 2 * s + 2 * m * H := by
    intro u hu
    have hu2 : u ∈ box r F (2 * L) := box_mono (by omega) hu
    have huP : Multiplicative.ofAdd (π u) ∈ P := Finset.mem_image.2 ⟨u, hu2, rfl⟩
    have hMcomm : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix (Fin d) (Fin d) k)) *
        (X' u - blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))) =
        (X' u - blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))) *
          blockTranslation x (fun _ => (1 : Matrix (Fin d) (Fin d) k)) := by
      intro x
      rw [Matrix.mul_sub, Matrix.sub_mul, hX'comm u x, blockTranslation_mul_comm_const _ _ _ _
        (by rw [Matrix.one_mul, Matrix.mul_one])]
    have hblock : ∀ i, diagonalBlock (Y u) i -
        characterValue (e i) (π u) • (g u : Matrix (Fin d) (Fin d) k) =
        characterProjection (Fin d) (e i) *
          (X' u - blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))) *
          characterEmbedding (Fin d) (e i) := by
      intro i
      rw [diagonalBlock_characterBasisInv_mul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc (characterProjection (Fin d) (e i))
          (blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))),
        blockTranslation_mul_characterEmbedding, Matrix.mul_smul, ← Matrix.mul_assoc,
        characterProjection_mul_characterEmbedding_self (Fin d) hK, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun i _ => by rw [hblock i]]
    rw [Equiv.sum_comp e (fun χ => (characterProjection (Fin d) χ *
      (X' u - blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))) *
      characterEmbedding (Fin d) χ).rank)]
    refine (sum_rank_characterProjection_mul_le (Fin d) hK _ hMcomm).trans ?_
    have hXB : X' u - (B (Multiplicative.ofAdd (π u)) : Matrix (Fin d × K) (Fin d × K) k) =
        E (Multiplicative.ofAdd (π u)) * T + J * Fm (Multiplicative.ofAdd (π u)) := by
      simp only [X', ite_eq_left huP]
      exact (hX _ huP).2
    refine (rank_sub_le_sub_add_sub _
      (B (Multiplicative.ofAdd (π u)) : Matrix (Fin d × K) (Fin d × K) k) _).trans ?_
    rw [hXB]
    have h1 := hclaim u (box_mono (by omega) hu)
    have h2 := rank_add_le (E (Multiplicative.ofAdd (π u)) * T)
      (J * Fm (Multiplicative.ofAdd (π u)))
    have h3 : (E (Multiplicative.ofAdd (π u)) * T).rank ≤ s :=
      (rank_mul_le_right _ _).trans ((rank_le_card_height T).trans (by simp))
    have h4 : (J * Fm (Multiplicative.ofAdd (π u))).rank ≤ s :=
      (rank_mul_le_left _ _).trans ((rank_le_card_width J).trans (by simp))
    omega
  obtain ⟨Z, hZ⟩ := exists_good_character hmpos (box r F L) (zero_mem_box L)
    (fun i u => diagonalBlock (Y u) i) (fun i u => characterValue (e i) (π u))
    (fun i a b => by rw [map_add, characterValue_add]) (fun i u => characterValue_ne_zero _ _)
    pp qq s hps hqs hHm (fun u => (g u : Matrix (Fin d) (Fin d) k)) (by rw [hg0]; rfl)
    (2 * s + 2 * m * H) hYsum
  refine ⟨Z, Nat.le_of_mul_le_mul_left (hZ.trans ?_) hmpos⟩
  have h5 := Nat.mul_le_mul_right (box r F L).card hs
  nlinarith

end B0163
