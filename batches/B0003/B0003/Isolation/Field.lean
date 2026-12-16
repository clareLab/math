import B0003.Isolation.Run

namespace B0003

open Statements Polynomial

variable {K : Type} [Field K]

def hval {n : ℕ} (a : K) (x : Fin n → Bool) : K := ∑ i : Fin n, if x i then a ^ i.val else 0

noncomputable def diffPoly {n : ℕ} (x y : Fin n → Bool) : K[X] :=
  ∑ i : Fin n, C ((if x i then (1 : K) else 0) - (if y i then 1 else 0)) * X ^ i.val

theorem eval_diffPoly {n : ℕ} (x y : Fin n → Bool) (a : K) :
    (diffPoly x y).eval a = hval a x - hval a y := by
  simp only [diffPoly, hval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem natDegree_diffPoly {n : ℕ} (x y : Fin n → Bool) :
    (diffPoly (K := K) x y).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hi := i.isLt
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem diffPoly_ne_zero {n : ℕ} {x y : Fin n → Bool} (h : x ≠ y) : diffPoly (K := K) x y ≠ 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ y i := by
    by_contra hc
    apply h
    funext i
    by_contra hne
    exact hc ⟨i, hne⟩
  intro hz
  have hcoeff := congrArg (fun p => Polynomial.coeff p i0.val) hz
  simp only [diffPoly, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i0] at hcoeff
  · rw [if_pos rfl] at hcoeff
    revert hcoeff hi0
    cases x i0 <;> cases y i0 <;> simp
  · intro b _ hb
    rw [if_neg]
    intro e
    exact hb (Fin.ext e.symm)
  · simp

theorem collide_card {n : ℕ} [Fintype K] [DecidableEq K] {x y : Fin n → Bool} (h : x ≠ y) :
    (Finset.univ.filter (fun a : K => hval a x = hval a y)).card ≤ n - 1 := by
  calc (Finset.univ.filter (fun a : K => hval a x = hval a y)).card
      ≤ (diffPoly (K := K) x y).roots.toFinset.card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, mem_roots (diffPoly_ne_zero h), IsRoot.def, eval_diffPoly, ha,
          sub_self]
    _ ≤ Multiset.card (diffPoly (K := K) x y).roots := Multiset.toFinset_card_le _
    _ ≤ (diffPoly (K := K) x y).natDegree := card_roots' _
    _ ≤ n - 1 := natDegree_diffPoly x y

theorem bad_card {n : ℕ} [Fintype K] [DecidableEq K] (S : Finset (Fin n → Bool)) :
    (Finset.univ.filter (fun a : K => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ hval a x = hval a y)).card ≤
      (n - 1) * S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    have hsub : Finset.univ.filter
        (fun a : K => ∃ x ∈ insert z S, ∃ y ∈ insert z S, x ≠ y ∧ hval a x = hval a y) ⊆
        Finset.univ.filter (fun a : K => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ hval a x = hval a y) ∪
          S.biUnion (fun y => Finset.univ.filter (fun a : K => hval a z = hval a y)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
        Finset.mem_biUnion] at ha ⊢
      obtain ⟨x, hx, y, hy, hxy, he⟩ := ha
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact Or.inr ⟨y, hy, he⟩
      · exact Or.inr ⟨x, hx, he.symm⟩
      · exact Or.inl ⟨x, hx, y, hy, hxy, he⟩
    have hbi : (S.biUnion (fun y => Finset.univ.filter (fun a : K => hval a z = hval a y))).card ≤
        S.card * (n - 1) := by
      calc (S.biUnion (fun y => Finset.univ.filter (fun a : K => hval a z = hval a y))).card
          ≤ ∑ y ∈ S, (Finset.univ.filter (fun a : K => hval a z = hval a y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ S, (n - 1) :=
            Finset.sum_le_sum (fun y hy => collide_card (fun e => hz (e ▸ hy)))
        _ = S.card * (n - 1) := by simp
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (n - 1) * S.card.choose 2 + S.card * (n - 1) := Nat.add_le_add ih hbi
      _ = (n - 1) * (insert z S).card.choose 2 := by
          rw [Finset.card_insert_of_notMem hz, Nat.choose_succ_succ, Nat.choose_one_right]
          ring

theorem field_separates {n : ℕ} [Fintype K] [DecidableEq K] (s : ℕ) (S : Finset (Fin n → Bool))
    (hS : S.card ≤ s) (hK : (n - 1) * s.choose 2 < Fintype.card K) :
    ∃ a : K, ∀ x ∈ S, ∀ y ∈ S, hval a x = hval a y → x = y := by
  have hb := bad_card (K := K) S
  have hmono : (n - 1) * S.card.choose 2 ≤ (n - 1) * s.choose 2 :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 hS)
  have hlt : (Finset.univ.filter
      (fun a : K => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ hval a x = hval a y)).card <
      (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun x hx y hy he => ?_⟩
  by_contra hxy
  exact ha (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, y, hy, hxy, he⟩)

theorem coord_zero {m : ℕ} (coord : K → Fin m → Bool)
    (hadd : ∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k) :
    coord 0 = fun _ => false := by
  have h := hadd 0 0
  rw [add_zero] at h
  funext k
  have := congrFun h k
  revert this
  cases coord 0 k <;> simp

theorem coord_hval {n m : ℕ} (coord : K → Fin m → Bool)
    (hadd : ∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k) (a : K) (x : Fin n → Bool)
    (k : Fin m) : coord (hval a x) k = dot (fun i : Fin n => coord (a ^ i.val) k) x := by
  apply toZ_inj
  let φ : K →+ ZMod 2 :=
    { toFun := fun b => toZ (coord b k)
      map_zero' := by simp only [coord_zero coord hadd]; rfl
      map_add' := fun b c => by simp only [hadd]; exact toZ_xor _ _ }
  have h1 : toZ (coord (hval a x) k) = φ (hval a x) := rfl
  rw [h1, hval, map_sum, toZ_dot]
  apply Finset.sum_congr rfl
  intro i _
  show toZ (coord (if x i then a ^ i.val else 0) k) = toZ (coord (a ^ i.val) k) * toZ (x i)
  cases x i <;> simp [coord_zero coord hadd, toZ]

theorem satisfies_test {n m : ℕ} (coord : K → Fin m → Bool)
    (hadd : ∀ a b, coord (a + b) = fun k => coord a k ^^ coord b k)
    (hinj : Function.Injective coord) (a w : K) (x : Fin n → Bool) :
    Satisfies ((List.finRange m).map
      (fun k => ((fun i : Fin n => coord (a ^ i.val) k), coord w k))) x ↔ hval a x = w := by
  constructor
  · intro h
    apply hinj
    funext k
    rw [coord_hval coord hadd a x k]
    exact h _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  · intro h e he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
    show dot (fun i : Fin n => coord (a ^ i.val) k) x = coord w k
    rw [← coord_hval coord hadd a x k, h]

theorem fieldIsolation : FieldIsolation := by
  intro K _ _ _ n m s elems coord helems hadd hinj hK
  refine ⟨?_, ?_, ?_⟩
  · rw [fieldTests, length_flatMap_const elems (fun a => elems.map (fun w =>
      (List.finRange m).map (fun k => ((fun i : Fin n => coord (a ^ i.val) k), coord w k))))
      elems.length (fun a _ => by rw [List.length_map]), sq]
  · intro eqs heqs
    simp only [fieldTests, List.mem_flatMap, List.mem_map] at heqs
    obtain ⟨a, -, w, -, rfl⟩ := heqs
    simp
  · intro S hS x hx
    obtain ⟨a, ha⟩ := field_separates s S hS hK
    refine ⟨(List.finRange m).map (fun k => ((fun i : Fin n => coord (a ^ i.val) k),
      coord (hval a x) k)), ?_, ?_, ?_⟩
    · simp only [fieldTests, List.mem_flatMap, List.mem_map]
      exact ⟨a, helems a, hval a x, helems _, rfl⟩
    · exact (satisfies_test coord hadd hinj a _ x).mpr rfl
    · intro y hy hsy
      exact ha y hy x hx ((satisfies_test coord hadd hinj a _ y).mp hsy)

theorem binaryField : BinaryField := by
  intro m hm
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 m)
    (GaloisField.finrank 2 (show m ≠ 0 by omega))
  refine ⟨GaloisField 2 m, inferInstance, inferInstance, Classical.decEq _,
    fun a k => decide (b.repr a k = 1), ?_, ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card, GaloisField.card 2 m (by omega)]
  · intro a c
    funext k
    simp only [map_add, Finsupp.add_apply]
    generalize b.repr a k = u
    generalize b.repr c k = v
    revert u v
    decide
  · intro a c h
    apply b.repr.injective
    ext k
    have hk := congrFun h k
    simp only at hk
    revert hk
    generalize b.repr a k = u
    generalize b.repr c k = v
    revert u v
    decide

end B0003
