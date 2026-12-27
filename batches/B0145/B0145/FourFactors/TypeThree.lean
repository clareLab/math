module

public import B0145.FourFactors.Cover
public import B0145.FourFactors.Certificate
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

noncomputable section

def hyperplanes : Fin 7 → Fin 50 := ![7, 14, 24, 25, 31, 32, 34]

theorem card_sub (j : Fin 50) :
    Nat.card (sub j) =
      (Finset.univ.filter fun v : V => (maskOf j).testBit (code v) = true).card := by
  rw [show Nat.card (sub j) = Nat.card {v : V // (maskOf j).testBit (code v) = true} from rfl,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem hyperplanes_card : ∀ i : Fin 7,
    (Finset.univ.filter fun v : V =>
      (maskOf (hyperplanes i)).testBit (code v) = true).card = 8 := by
  decide +kernel

theorem hyperplanes_bound : ∀ J : Finset (Fin 7), 2 ^ J.card *
    (Finset.univ.filter fun v : V => ∀ i ∈ J, (maskOf (hyperplanes i)).testBit (code v) = true).card
      ≤ 128 := by
  decide +kernel

variable {E : Type} [AddCommGroup E]

def doubling (E : Type) [AddCommGroup E] : V →+ W × E where
  toFun v := (up v, 0)
  map_zero' := rfl
  map_add' u v := Prod.ext (up_add u v) (add_zero 0).symm

theorem two_smul_quotient (exp : ∀ t : E, t + t = 0) (K : AddSubgroup (W × E)) (g : W × E) :
    (2 : ℕ) • (g : (W × E) ⧸ K) = ((doubling E (low g.1) : W × E) : (W × E) ⧸ K) := by
  rw [← QuotientAddGroup.mk_nsmul, two_nsmul]
  congr 1
  exact Prod.ext (double g.1).symm (exp g.2)

variable [Finite E]

theorem card_power_of_two (exp : ∀ t : E, t + t = 0) : ∃ k, Nat.card (W × E) = 2 ^ k := by
  let _ : Module (ZMod 2) E := AddCommGroup.zmodModule (fun t => by rw [two_smul]; exact exp t)
  have : Fintype E := Fintype.ofFinite E
  refine ⟨8 + Module.finrank (ZMod 2) E, ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := E), Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, pow_add]
  congr 1
  simp [Nat.card_eq_fintype_card, Fintype.card_prod]

theorem index_natural {G : Type} [AddCommGroup G] [Finite G] (hG : ∃ k, Nat.card G = 2 ^ k)
    {A B : AddSubgroup G} (le : A ≤ B) :
    ∃ n : ℕ, (Real.log (Nat.card B) - Real.log (Nat.card A)) / Real.log (2 : ℕ) = n := by
  obtain ⟨k, hk⟩ := hG
  have hB := B.card_addSubgroup_dvd_card
  have hA := AddSubgroup.card_dvd_of_le le
  rw [hk, Nat.dvd_prime_pow Nat.prime_two] at hB
  obtain ⟨b, -, eb⟩ := hB
  rw [eb, Nat.dvd_prime_pow Nat.prime_two] at hA
  obtain ⟨a, ha, ea⟩ := hA
  refine ⟨b - a, ?_⟩
  rw [eb, ea, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, ← sub_mul,
    mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ))).ne', mul_one,
    Nat.cast_sub ha]

theorem linear_term_natural (exp : ∀ t : E, t + t = 0) {I : Type} [Fintype I] [DecidableEq I]
    (H : I → AddSubgroup (W × E)) :
    ∃ e : I → ℕ, ∀ i, logIndex 2 H Finset.univ - logIndex 2 H (Finset.univ \ {i}) = e i := by
  have key : ∀ i, ∃ n : ℕ,
      logIndex 2 H Finset.univ - logIndex 2 H (Finset.univ \ {i}) = n := fun i => by
    obtain ⟨n, hn⟩ := index_natural (card_power_of_two exp)
      (Finset.inf_mono (Finset.sdiff_subset) : Finset.univ.inf H ≤ (Finset.univ \ {i}).inf H)
    refine ⟨n, ?_⟩
    rw [← hn, logIndex, logIndex]
    ring
  choose e he using key
  exact ⟨e, he⟩

theorem card_sup_mul_inf {P : Type} [AddCommGroup P] [Finite P] (X Y : AddSubgroup P) :
    Nat.card ↥(X ⊔ Y) * Nat.card ↥(X ⊓ Y) = Nat.card X * Nat.card Y := by
  let f : X × Y →+ P := X.subtype.coprod Y.subtype
  have range : f.range = X ⊔ Y := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact AddSubgroup.mem_sup.mpr ⟨a.1, a.2, b.1, b.2, rfl⟩
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have zero : ∀ z : f.ker, (z.1.1 : P) + z.1.2 = 0 := fun z => AddMonoidHom.mem_ker.mp z.2
  have fwd : ∀ z : f.ker, (z.1.1 : P) ∈ X ⊓ Y := fun z =>
    ⟨z.1.1.2, by rw [eq_neg_of_add_eq_zero_left (zero z)]; exact Y.neg_mem z.1.2.2⟩
  have bwd : ∀ w : ↥(X ⊓ Y), ((⟨w.1, w.2.1⟩, ⟨-w.1, Y.neg_mem w.2.2⟩) : X × Y) ∈ f.ker :=
    fun w => by
      rw [AddMonoidHom.mem_ker]
      change w.1 + -w.1 = 0
      rw [add_neg_cancel]
  have ker : Nat.card f.ker = Nat.card ↥(X ⊓ Y) := Nat.card_congr
    { toFun := fun z => ⟨z.1.1, fwd z⟩
      invFun := fun w => ⟨_, bwd w⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext
        (neg_eq_of_add_eq_zero_right (zero z))))
      right_inv := fun _ => rfl }
  rw [← range, ← ker, card_range_mul, Nat.card_prod]

variable (H : Fin 7 → AddSubgroup (W × E))

def layer (i : Fin 7) : V →+ (W × E) ⧸ H i := (QuotientAddGroup.mk' (H i)).comp (doubling E)

def layers : V →+ (∀ i, (W × E) ⧸ H i) := (diagonal H).comp (doubling E)

omit [Finite E] in
theorem mem_ker_layer (i : Fin 7) (v : V) : v ∈ (layer H i).ker ↔ doubling E v ∈ H i :=
  QuotientAddGroup.eq_zero_iff _

omit [Finite E] in
theorem card_layer (i : Fin 7) : Nat.card (layer H i).range * Nat.card (layer H i).ker = 16 := by
  rw [card_range_mul, card_V]

omit [Finite E] in
theorem card_layers : Nat.card (layers H).range * Nat.card (layers H).ker = 16 := by
  rw [card_range_mul, card_V]

omit [Finite E] in
theorem mem_ker_layers (v : V) : v ∈ (layers H).ker ↔ ∀ i, v ∈ (layer H i).ker := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun i => Iff.rfl

omit [Finite E] in
theorem ker_layer_cases (exp : ∀ t : E, t + t = 0) (hs : ∀ i, reduction (H i) = sub (hyperplanes i))
    (i : Fin 7) : (layer H i).ker = sub (hyperplanes i) ∨ (layer H i).ker = ⊤ := by
  have le : sub (hyperplanes i) ≤ (layer H i).ker := fun v hv => by
    rw [mem_ker_layer]
    rw [← hs i] at hv
    exact double_mem exp hv
  have c8 : Nat.card (sub (hyperplanes i)) = 8 := by rw [card_sub, hyperplanes_card]
  have dvd := (layer H i).ker.card_addSubgroup_dvd_card
  rw [card_V, show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.dvd_prime_pow Nat.prime_two] at dvd
  obtain ⟨k, hk, ek⟩ := dvd
  have ge : 8 ≤ Nat.card (layer H i).ker := c8 ▸ AddSubgroup.card_le_of_le le
  interval_cases k
  · rw [ek] at ge; norm_num at ge
  · rw [ek] at ge; norm_num at ge
  · rw [ek] at ge; norm_num at ge
  · left
    exact (AddSubgroup.eq_of_le_of_card_ge le (by rw [ek, c8]; norm_num)).symm
  · right
    rw [← AddSubgroup.card_eq_iff_eq_top, ek, card_V]
    norm_num

omit [Finite E] in
open Classical in
theorem layers_bound (exp : ∀ t : E, t + t = 0) (hs : ∀ i, reduction (H i) = sub (hyperplanes i)) :
    (∏ i, Nat.card (layer H i).range) * Nat.card (layers H).ker ≤ 128 := by
  let J := Finset.univ.filter fun i => (layer H i).ker ≠ ⊤
  have range_card : ∀ i, Nat.card (layer H i).range = if i ∈ J then 2 else 1 := fun i => by
    have c := card_layer H i
    rcases ker_layer_cases H exp hs i with h | h
    · have hJ : i ∈ J := by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, h]
        intro e
        have := congrArg (fun K : AddSubgroup V => Nat.card K) e
        simp only [card_sub, hyperplanes_card, AddSubgroup.card_top, card_V] at this
        omega
      rw [ite_eq_left hJ]
      rw [h, card_sub, hyperplanes_card] at c
      omega
    · have hJ : i ∉ J := by simp [J, h]
      rw [ite_eq_right hJ]
      rw [h, AddSubgroup.card_top, card_V] at c
      omega
  have prod : ∏ i, Nat.card (layer H i).range = 2 ^ J.card := by
    rw [Finset.prod_congr rfl fun i _ => range_card i, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  have ker : Nat.card (layers H).ker = (Finset.univ.filter fun v : V =>
      ∀ i ∈ J, (maskOf (hyperplanes i)).testBit (code v) = true).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    rw [mem_ker_layers]
    constructor
    · intro h i hi
      rcases ker_layer_cases H exp hs i with e | e
      · rw [← mem_sub, ← e]; exact h i
      · exact absurd e (Finset.mem_filter.mp hi).2
    · intro h i
      by_cases hi : i ∈ J
      · rcases ker_layer_cases H exp hs i with e | e
        · rw [e, mem_sub]; exact h i hi
        · rw [e]; exact AddSubgroup.mem_top v
      · have : (layer H i).ker = ⊤ := by simpa [J] using hi
        rw [this]; exact AddSubgroup.mem_top v
  rw [prod, ker]
  exact hyperplanes_bound J

theorem lift_add_self : ∀ v : V, lift v + lift v = up v := by decide

omit [Finite E] in
theorem layers_le : (layers H).range ≤
    (diagonal H).range ⊓ (nsmulAddMonoidHom (α := ∀ i, (W × E) ⧸ H i) 2).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨⟨doubling E v, rfl⟩, diagonal H ((lift v, 0) : W × E), ?_⟩
  change 2 • diagonal H (lift v, 0) = diagonal H (doubling E v)
  rw [← map_nsmul, two_nsmul]
  exact congrArg (diagonal H) (Prod.ext (lift_add_self v) (add_zero 0))

omit [Finite E] in
theorem card_pi_univ {K : ∀ i : Fin 7, AddSubgroup ((W × E) ⧸ H i)} :
    Nat.card ↥(AddSubgroup.pi Set.univ K) = ∏ i, Nat.card (K i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Finite E] in
theorem twos_le (exp : ∀ t : E, t + t = 0) :
    (nsmulAddMonoidHom (α := ∀ i, (W × E) ⧸ H i) 2).range ≤
      AddSubgroup.pi Set.univ fun i => (layer H i).range := by
  rintro _ ⟨q, rfl⟩ i _
  change 2 • q i ∈ (layer H i).range
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (q i)
  rw [← hg, two_smul_quotient exp]
  exact ⟨low g.1, rfl⟩

theorem two_smul_char {P : Type} [AddCommGroup P] (ψ : AddChar P ℂ) (x : P) :
    ((2 : ℕ) • ψ) x = ψ ((2 : ℕ) • x) := by
  rw [AddChar.map_nsmul_eq_pow]
  rfl

theorem dual_two_card :
    Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).range * Nat.card (diagonal H).range =
      Nat.card ↥((diagonal H).range ⊔ (nsmulAddMonoidHom (α := ∀ i, (W × E) ⧸ H i) 2).range) := by
  set T := (nsmulAddMonoidHom (α := ∀ i, (W × E) ⧸ H i) 2).range
  have r := card_range_mul (nsmulAddMonoidHom (α := dualAmbient H) 2)
  have a1 := card_annihilator (diagonal H).range
  have a2 := card_annihilator ((diagonal H).range ⊔ T)
  have memT : ∀ ψ : AddChar (∀ i, (W × E) ⧸ H i) ℂ,
      ψ ∈ annihilator T ↔ ∀ x, ψ ((2 : ℕ) • x) = 1 := fun ψ =>
    ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩
  have memK : ∀ ψ : dualAmbient H,
      ψ ∈ (nsmulAddMonoidHom (α := dualAmbient H) 2).ker ↔ ψ.1 ∈ annihilator T := fun ψ => by
    rw [AddMonoidHom.mem_ker, memT]
    constructor
    · intro h x
      have := congrArg (fun χ : dualAmbient H => χ.1 x) h
      rw [← two_smul_char]
      exact this
    · intro h
      apply Subtype.ext
      apply AddChar.ext
      intro x
      change ((2 : ℕ) • ψ.1) x = 1
      rw [two_smul_char]
      exact h x
  have k : Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).ker =
      Nat.card ↥(annihilator ((diagonal H).range ⊔ T)) := by
    have fwd : ∀ ψ : (nsmulAddMonoidHom (α := dualAmbient H) 2).ker,
        ψ.1.1 ∈ annihilator ((diagonal H).range ⊔ T) := fun ψ => by
      rw [annihilator_sup]
      exact ⟨ψ.1.2, (memK ψ.1).mp ψ.2⟩
    have amb : ∀ χ, χ ∈ annihilator ((diagonal H).range ⊔ T) → χ ∈ dualAmbient H := fun χ h => by
      rw [annihilator_sup] at h
      exact h.1
    have bwd : ∀ χ (h : χ ∈ annihilator ((diagonal H).range ⊔ T)),
        (⟨χ, amb χ h⟩ : dualAmbient H) ∈ (nsmulAddMonoidHom (α := dualAmbient H) 2).ker :=
      fun χ h => by
        rw [memK]
        rw [annihilator_sup] at h
        exact h.2
    exact Nat.card_congr
      { toFun := fun ψ => ⟨ψ.1.1, fwd ψ⟩
        invFun := fun χ => ⟨⟨χ.1, amb χ.1 χ.2⟩, bwd χ.1 χ.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have pos := Nat.card_pos (α := (nsmulAddMonoidHom (α := dualAmbient H) 2).ker)
  rw [k] at r pos
  change Nat.card (dualAmbient H) * _ = _ at a1
  apply Nat.eq_of_mul_eq_mul_left pos
  calc Nat.card ↥(annihilator ((diagonal H).range ⊔ T)) *
        (Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).range * Nat.card (diagonal H).range)
      = (Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).range *
          Nat.card ↥(annihilator ((diagonal H).range ⊔ T))) * Nat.card (diagonal H).range := by
        ring
    _ = Nat.card (dualAmbient H) * Nat.card (diagonal H).range := by rw [r]
    _ = Nat.card (∀ i, (W × E) ⧸ H i) := a1
    _ = _ := a2.symm

theorem two_dual_bound (exp : ∀ t : E, t + t = 0)
    (hs : ∀ i, reduction (H i) = sub (hyperplanes i)) :
    Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).range ≤ 8 := by
  set T := (nsmulAddMonoidHom (α := ∀ i, (W × E) ⧸ H i) 2).range
  set R2 := Nat.card (nsmulAddMonoidHom (α := dualAmbient H) 2).range
  have e1 := dual_two_card H
  have e2 := card_sup_mul_inf (diagonal H).range T
  have e3 := AddSubgroup.card_le_of_le (layers_le H)
  have e4 := AddSubgroup.card_le_of_le (twos_le H exp)
  rw [card_pi_univ] at e4
  have e5 := card_layers H
  have e6 := layers_bound H exp hs
  have pc := Nat.card_pos (α := (diagonal H).range)
  have h1 : Nat.card (diagonal H).range * (R2 * Nat.card (layers H).range) ≤
      Nat.card (diagonal H).range * ∏ i, Nat.card (layer H i).range :=
    calc Nat.card (diagonal H).range * (R2 * Nat.card (layers H).range)
        = R2 * Nat.card (diagonal H).range * Nat.card (layers H).range := by ring
      _ ≤ R2 * Nat.card (diagonal H).range * Nat.card ↥((diagonal H).range ⊓ T) :=
          Nat.mul_le_mul_left _ e3
      _ = Nat.card ↥((diagonal H).range ⊔ T) * Nat.card ↥((diagonal H).range ⊓ T) := by rw [e1]
      _ = Nat.card (diagonal H).range * Nat.card T := e2
      _ ≤ Nat.card (diagonal H).range * ∏ i, Nat.card (layer H i).range :=
          Nat.mul_le_mul_left _ e4
  have h2 := Nat.le_of_mul_le_mul_left h1 pc
  have h3 : R2 * 16 ≤ 128 :=
    calc R2 * 16 = (R2 * Nat.card (layers H).range) * Nat.card (layers H).ker := by
          rw [← e5]; ring
      _ ≤ (∏ i, Nat.card (layer H i).range) * Nat.card (layers H).ker := Nat.mul_le_mul_right _ h2
      _ ≤ 128 := e6
  omega

omit [Finite E] in
theorem four_smul_zero (exp : ∀ t : E, t + t = 0) (g : W × E) : (4 : ℕ) • g = 0 := by
  have a : ∀ z : Fin 4, (4 : ℕ) • z = 0 := by decide
  refine Prod.ext (Prod.ext (a _) (Prod.ext (a _) (Prod.ext (a _) (a _)))) ?_
  change (4 : ℕ) • g.2 = 0
  rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul, exp]

theorem hyperplane_mixed (exp : ∀ t : E, t + t = 0)
    (hs : ∀ i, reduction (H i) = sub (hyperplanes i)) : IsMixedRepresentable (logIndex 2 H) := by
  have expP : ∀ x : ∀ i, (W × E) ⧸ H i, (4 : ℕ) • x = 0 := fun x => funext fun i => by
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (x i)
    change (4 : ℕ) • x i = 0
    rw [← hg, ← QuotientAddGroup.mk_nsmul, four_smul_zero exp, QuotientAddGroup.mk_zero]
  have exp4 : ∀ ψ : dualAmbient H, (4 : ℕ) • ψ = 0 := fun ψ =>
    Subtype.ext (exponent_addChar 4 expP ψ.1)
  obtain ⟨F, _, _, expF, π, hπ⟩ := exists_cover _ exp4 (two_dual_bound H exp hs)
  have mix := mixed_of_cover expF π hπ (by simp) (dualFamily H)
  rw [logIndex_dualFamily] at mix
  obtain ⟨e, he⟩ := linear_term_natural exp H
  have lin : IsRepresentable 2 fun s : Finset (Fin 7) =>
      ∑ i ∈ s, (logIndex 2 H Finset.univ - logIndex 2 H (Finset.univ \ {i})) := by
    simp only [he]
    exact representable_linear e
  rcases mix with hf | ⟨f, g, hf, hg, heq⟩
  · left
    have inv := dual_inversion (logIndex 2 H) _ 0 (logIndex_empty 2 H) (add_zero _).symm
    have d0 : dualFunction (0 : Finset (Fin 7) → ℝ) = 0 := by
      funext s
      simp [dualFunction]
    rw [inv, d0, add_zero]
    exact representable_add lin (representable_dual hf)
  · right
    exact ⟨_, dualFunction g, representable_add lin (representable_dual hf),
      hg.imp representable_dual representable_dual, dual_inversion _ f g (logIndex_empty 2 H) heq⟩

end

end B0145.FourFactors
