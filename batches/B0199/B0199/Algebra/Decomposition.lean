module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.SupIndep

@[expose] public section

noncomputable section

namespace B0199.Cyclic

section Stable

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]

def IsStableUnder (T : ι → Module.End K V) (W : Submodule K V) : Prop :=
  ∀ i, ∀ x ∈ W, T i x ∈ W

def IsSimpleUnder (T : ι → Module.End K V) (U : Submodule K V) : Prop :=
  IsStableUnder T U ∧ U ≠ ⊥ ∧ ∀ W, W ≤ U → IsStableUnder T W → W = ⊥ ∨ W = U

def IsSemisimpleUnder (T : ι → Module.End K V) : Prop :=
  ∀ W, IsStableUnder T W → ∃ W', IsCompl W W' ∧ IsStableUnder T W'

structure Decomposition (T : ι → Module.End K V) where
  length : ℕ
  part : Fin length → Submodule K V
  proj : Fin length → Module.End K V
  simple : ∀ i, IsSimpleUnder T (part i)
  commute : ∀ i j x, proj i (T j x) = T j (proj i x)
  mem : ∀ i x, proj i x ∈ part i
  proj_self : ∀ i, ∀ x ∈ part i, proj i x = x
  proj_other : ∀ i j, i ≠ j → ∀ x ∈ part j, proj i x = 0
  sum : ∀ x, ∑ i, proj i x = x

theorem projection_commute {A B : Submodule K V} (h : IsCompl A B) (f : Module.End K V)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) (x : V) :
    A.projection B h (f x) = f (A.projection B h x) := by
  have hx : x = A.projection B h x + (x - A.projection B h x) := by abel
  have ha := Submodule.projection_apply_mem h x
  have hb := Submodule.sub_projection_mem h x
  conv_lhs => rw [hx]
  rw [map_add, map_add, Submodule.projection_apply_of_mem_left h (hA _ ha),
    (Submodule.projection_apply_eq_zero_iff h).mpr (hB _ hb), add_zero]

theorem pow_mem_of_stable {W : Submodule K V} {f : Module.End K V} (hf : ∀ x ∈ W, f x ∈ W)
    (k : ℕ) : ∀ x ∈ W, (f ^ k) x ∈ W := by
  induction k with
  | zero => exact fun x hx => hx
  | succ k ih =>
    intro x hx
    rw [pow_succ, mul_apply_eq_comp]
    exact ih _ (hf x hx)

variable [FiniteDimensional K V] (T : ι → Module.End K V)

theorem exists_simple_le (W : Submodule K V) (hW : IsStableUnder T W) (h0 : W ≠ ⊥) :
    ∃ U ≤ W, IsSimpleUnder T U := by
  classical
  have hex : ∃ n, ∃ U : Submodule K V, U ≤ W ∧ IsStableUnder T U ∧ U ≠ ⊥ ∧
      Module.finrank K U = n := ⟨_, W, le_rfl, hW, h0, rfl⟩
  obtain ⟨U, hUW, hU, hU0, hUn⟩ := Nat.find_spec hex
  refine ⟨U, hUW, hU, hU0, fun W' hW'U hW' => ?_⟩
  by_contra hne
  push Not at hne
  have hlt : Module.finrank K W' < Nat.find hex := by
    rw [← hUn]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW'U hne.2)
  exact Nat.find_min hex hlt ⟨W', hW'U.trans hUW, hW', hne.1, rfl⟩

theorem exists_decomposition_on (hss : IsSemisimpleUnder T) :
    ∀ (n : ℕ) (W : Submodule K V), Module.finrank K W = n → IsStableUnder T W →
    ∃ (k : ℕ) (U : Fin k → Submodule K V) (P : Fin k → Module.End K V),
      (∀ i, IsSimpleUnder T (U i)) ∧ (∀ i, U i ≤ W) ∧ (∀ i j x, P i (T j x) = T j (P i x)) ∧
      (∀ i x, P i x ∈ U i) ∧ (∀ i, ∀ x ∈ U i, P i x = x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ U j, P i x = 0) ∧ ∀ x ∈ W, ∑ i, P i x = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  by_cases h0 : W = ⊥
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => ?_⟩
    rw [h0, Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨U0, hU0W, hU0⟩ := exists_simple_le T W hW h0
  obtain ⟨U', hc, hU'⟩ := hss U0 hU0.1
  have hW' : IsStableUnder T (W ⊓ U') := fun i x hx => ⟨hW i x hx.1, hU' i x hx.2⟩
  have hlt : Module.finrank K ↥(W ⊓ U') < n := by
    rw [← hn]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun he => hU0.2.1 ?_)
    have h1 : U0 ≤ U' := hU0W.trans (he ▸ inf_le_right)
    exact eq_bot_iff.mpr fun x hx => hc.disjoint.le_bot ⟨hx, h1 hx⟩
  obtain ⟨k, U, P, hs, hle, hcomm, hmem, hself, hoth, hsum⟩ := ih _ hlt (W ⊓ U') rfl hW'
  have hQ : ∀ j x, U0.projection U' hc (T j x) = T j (U0.projection U' hc x) :=
    fun j x => projection_commute hc (T j) (hU0.1 j) (hU' j) x
  have hQ0 : ∀ i, ∀ x ∈ U i, U0.projection U' hc x = 0 := fun i x hx =>
    (Submodule.projection_apply_eq_zero_iff hc).mpr ((hle i hx).2)
  refine ⟨k + 1, Fin.cons U0 U, Fin.cons (U0.projection U' hc)
    (fun i => P i * (1 - U0.projection U' hc)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hU0
    · simpa using hs i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hU0W
    · simpa using (hle i).trans inf_le_left
  · intro i j x
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact hQ j x
    · simp only [Fin.cons_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
      rw [hQ, ← map_sub, hcomm]
  · intro i x
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.projection_apply_mem hc x
    · simp only [Fin.cons_succ, mul_apply_eq_comp]
      exact hmem i _
  · intro i x hx
    refine Fin.cases (motive := fun i => x ∈ (Fin.cons U0 U : Fin (k + 1) → Submodule K V) i →
      (Fin.cons (U0.projection U' hc) (fun i => P i * (1 - U0.projection U' hc)) :
        Fin (k + 1) → Module.End K V) i x = x) ?_ (fun i hx => ?_) i hx
    · intro hx
      simpa using Submodule.projection_apply_of_mem_left hc hx
    · simp only [Fin.cons_succ, mul_apply_eq_comp, LinearMap.sub_apply,
        one_apply_eq_self] at hx ⊢
      rw [hQ0 i x hx, sub_zero, hself i x hx]
  · intro i j hij x hx
    revert hij hx
    refine Fin.cases (motive := fun i => i ≠ j → x ∈ (Fin.cons U0 U : Fin (k + 1) →
      Submodule K V) j → (Fin.cons (U0.projection U' hc) (fun i => P i *
        (1 - U0.projection U' hc)) : Fin (k + 1) → Module.End K V) i x = 0) ?_ (fun i => ?_) i
    · refine Fin.cases (fun h => absurd rfl h) (fun j _ hx => ?_) j
      simp only [Fin.cons_succ, Fin.cons_zero] at hx ⊢
      exact hQ0 j x hx
    · refine Fin.cases (fun _ hx => ?_) (fun j hij hx => ?_) j
      · simp only [Fin.cons_succ, Fin.cons_zero, mul_apply_eq_comp, LinearMap.sub_apply,
          one_apply_eq_self] at hx ⊢
        rw [Submodule.projection_apply_of_mem_left hc hx, sub_self, map_zero]
      · simp only [Fin.cons_succ, mul_apply_eq_comp, LinearMap.sub_apply,
          one_apply_eq_self] at hx ⊢
        rw [hQ0 j x hx, sub_zero]
        exact hoth i j (fun h => hij (h ▸ rfl)) x hx
  · intro x hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self]
    have hm : x - U0.projection U' hc x ∈ W ⊓ U' :=
      ⟨W.sub_mem hx (hU0W (Submodule.projection_apply_mem hc x)),
        Submodule.sub_projection_mem hc x⟩
    rw [hsum _ hm]
    abel

theorem nonempty_decomposition (hss : IsSemisimpleUnder T) : Nonempty (Decomposition T) := by
  obtain ⟨k, U, P, hs, -, hcomm, hmem, hself, hoth, hsum⟩ :=
    exists_decomposition_on T hss _ ⊤ rfl (fun _ _ _ => Submodule.mem_top)
  exact ⟨⟨k, U, P, hs, hcomm, hmem, hself, hoth, fun x => hsum x Submodule.mem_top⟩⟩

theorem isSemisimpleUnder_of_iSup {κ : Type} (S : κ → Submodule K V)
    (hS : ∀ j, IsSimpleUnder T (S j)) (htop : ⨆ j, S j = ⊤) : IsSemisimpleUnder T := by
  classical
  intro W hW
  have h0 : ∃ C : Submodule K V, IsStableUnder T C ∧ Disjoint W C ∧ Module.finrank K C = 0 :=
    ⟨⊥, fun _ _ hx => by rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact zero_mem _,
      disjoint_bot_right, finrank_bot K V⟩
  let P : ℕ → Prop := fun n =>
    ∃ C : Submodule K V, IsStableUnder T C ∧ Disjoint W C ∧ Module.finrank K C = n
  obtain ⟨C, hC, hWC, hCn⟩ : P (Nat.findGreatest P (Module.finrank K V)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) h0
  refine ⟨C, ⟨hWC, codisjoint_iff.mpr (eq_top_iff.mpr (htop ▸ iSup_le fun j => ?_))⟩, hC⟩
  have hst : IsStableUnder T (S j ⊓ (W ⊔ C)) := by
    intro i x hx
    refine ⟨(hS j).1 i x hx.1, ?_⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx.2
    rw [map_add]
    exact Submodule.add_mem_sup (hW i a ha) (hC i c hc)
  rcases (hS j).2.2 _ inf_le_left hst with hb | he
  · exfalso
    have hdis : Disjoint W (C ⊔ S j) := by
      rw [Submodule.disjoint_def]
      intro x hxW hx
      obtain ⟨c, hc, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
      have hs0 : s = 0 := by
        have hmem : s ∈ S j ⊓ (W ⊔ C) := by
          refine ⟨hs, ?_⟩
          have : s = (c + s) - c := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hc)
        rw [hb, Submodule.mem_bot] at hmem
        exact hmem
      rw [hs0, add_zero] at hxW ⊢
      exact (Submodule.disjoint_def.mp hWC) c hxW hc
    have hCS : C ⊓ S j = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      have : x ∈ S j ⊓ (W ⊔ C) := ⟨hx.2, Submodule.mem_sup_right hx.1⟩
      rw [hb] at this
      exact this
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq C (S j)
    rw [hCS, finrank_bot, add_zero] at hdim
    have hpos : 0 < Module.finrank K (S j) :=
      Nat.pos_of_ne_zero fun h => (hS j).2.1 (Submodule.finrank_eq_zero.mp h)
    have hle : Module.finrank K ↥(C ⊔ S j) ≤ Module.finrank K V := Submodule.finrank_le _
    have hPC : P (Module.finrank K ↥(C ⊔ S j)) := ⟨C ⊔ S j, fun i x hx => by
      obtain ⟨c, hc, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem_sup (hC i c hc) ((hS j).1 i s hs), hdis, rfl⟩
    have hgr := Nat.le_findGreatest hle hPC
    omega
  · rw [← he]
    exact inf_le_right

omit [FiniteDimensional K V] in
theorem isSemisimpleUnder_of_finite_order {Z : Module.End K V} (q : ℕ) (hq : (q : K) ≠ 0)
    (hZq : Z ^ q = 1) (hZT : ∀ i x, Z (T i x) = T i (Z x)) (hss : IsSemisimpleUnder T) :
    IsSemisimpleUnder (fun o : Option ι => o.elim Z T) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by
    have : q ≠ 0 := by rintro rfl; simp at hq
    omega⟩
  intro W hW
  have hWT : IsStableUnder T W := fun i => hW (some i)
  have hWZ : ∀ x ∈ W, Z x ∈ W := hW none
  obtain ⟨W', hc, hW'⟩ := hss W hWT
  set f : ℕ → Module.End K V := fun i => Z ^ i * W.projection W' hc * Z ^ (i * r) with hf
  set S : Module.End K V := ∑ i ∈ Finset.range (r + 1), f i with hS
  set P : Module.End K V := ((r + 1 : ℕ) : K)⁻¹ • S with hP
  have hZpow : ∀ i : ℕ, Z ^ i * Z ^ (i * r) = 1 := by
    intro i
    rw [← pow_add, show i + i * r = (r + 1) * i by ring, pow_mul, hZq, one_pow]
  have hfix : ∀ x ∈ W, P x = x := by
    intro x hx
    have hterm : ∀ i, f i x = x := by
      intro i
      rw [hf]
      simp only [mul_apply_eq_comp]
      rw [Submodule.projection_apply_of_mem_left hc (pow_mem_of_stable hWZ _ x hx),
        ← mul_apply_eq_comp, hZpow, one_apply_eq_self]
    rw [hP, LinearMap.smul_apply, hS, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hq, one_smul]
  have hmem : ∀ x, P x ∈ W := by
    intro x
    rw [hP, LinearMap.smul_apply, hS, LinearMap.sum_apply]
    refine W.smul_mem _ (W.sum_mem fun i _ => ?_)
    rw [hf]
    simp only [mul_apply_eq_comp]
    exact pow_mem_of_stable hWZ _ _ (Submodule.projection_apply_mem hc _)
  have hPT : ∀ j x, P (T j x) = T j (P x) := by
    intro j
    have hZk : ∀ k x, (Z ^ k) (T j x) = T j ((Z ^ k) x) := by
      intro k
      induction k with
      | zero => exact fun x => rfl
      | succ k ih => intro x; rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hZT, ih]
    intro x
    rw [hP, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hS, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf]
    simp only [mul_apply_eq_comp]
    rw [hZk, projection_commute hc (T j) (hWT j) (hW' j), hZk]
  have hPZ : ∀ x, P (Z x) = Z (P x) := by
    have hshift : ∀ i, Z * f i = f (i + 1) * Z := by
      intro i
      rw [hf]
      simp only
      rw [pow_succ', mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← pow_succ,
        show (i + 1) * r + 1 = i * r + (r + 1) by ring, pow_add, hZq, mul_one]
    have hfq : f (r + 1) = f 0 := by
      rw [hf]
      simp only
      rw [hZq, pow_mul, hZq, one_pow, pow_zero, zero_mul, pow_zero]
    have hcyc : ∑ i ∈ Finset.range (r + 1), f (i + 1) = S := by
      rw [hS, Finset.sum_range_succ, Finset.sum_range_succ' f, hfq]
    have hsum : Z * S = S * Z := by
      rw [hS, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hshift]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hcyc, hS]
    intro x
    rw [hP, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp S Z,
      ← hsum, mul_apply_eq_comp]
  refine ⟨LinearMap.ker P, (LinearMap.IsProj.isCompl ⟨hmem, hfix⟩), ?_⟩
  intro o x hx
  rw [LinearMap.mem_ker] at hx ⊢
  cases o with
  | none => simpa [hx] using hPZ x
  | some j => simpa [hx] using hPT j x

end Stable

end B0199.Cyclic
