module

public import B0128.Statements.Main
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

namespace Network

theorem isSimple_of_girth (N : Network)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → 3 ≤ m + 1) : N.IsSimple := by
  have hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2 := by
    intro e he
    have := hcyc 0 (fun _ => .inl e) (fun _ => (N.ends e).1)
      ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun i => by
        left
        show N.ends e = ((N.ends e).1, (N.ends e).1)
        rw [Prod.ext_iff]
        exact ⟨rfl, he.symm⟩⟩
    omega
  refine ⟨hloop, fun e f hef => ?_⟩
  by_contra hne
  have := hcyc 1 ![.inl e, .inl f] ![(N.ends e).1, (N.ends e).2]
    ⟨fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [Sum.inl.injEq],
     fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [hloop e, (hloop e).symm],
     fun i => by
      fin_cases i
      · left
        rfl
      · rcases hef with h1 | h1
        · right
          show N.ends f = ((N.ends e).1, (N.ends e).2)
          rw [← h1]
        · left
          show N.ends f = ((N.ends e).2, (N.ends e).1)
          rw [h1]
          rfl⟩
  omega

end Network

variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ}

theorem cayleyNetwork_degree (h : Fin s → Q) (g : Q) (hh : ∀ i, h i ≠ 1) (v : Q) :
    (cayleyNetwork Q h g).degree v = 2 * s := by
  classical
  unfold Network.degree
  have e1 : (Finset.univ.filter fun e : Q × Fin s => e.1 = v ∨ e.1 * h e.2 = v) =
      (Finset.univ.filter fun e : Q × Fin s => e.1 = v) ∪
        (Finset.univ.filter fun e : Q × Fin s => e.1 * h e.2 = v) := by
    ext e
    simp
  have hdis : Disjoint (Finset.univ.filter fun e : Q × Fin s => e.1 = v)
      (Finset.univ.filter fun e : Q × Fin s => e.1 * h e.2 = v) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have a1 := (Finset.mem_filter.1 he1).2
    have a2 := (Finset.mem_filter.1 he2).2
    rw [a1] at a2
    exact hh e.2 (mul_eq_left.1 a2)
  have c1 : (Finset.univ.filter fun e : Q × Fin s => e.1 = v).card = s := by
    have hb : (Finset.univ.filter fun e : Q × Fin s => e.1 = v).card =
        (Finset.univ : Finset (Fin s)).card :=
      Finset.card_bij (fun e _ => e.2) (fun _ _ => Finset.mem_univ _)
        (fun e he e' he' hee => Prod.ext
          ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm) hee)
        (fun i _ => ⟨(v, i), by simp, rfl⟩)
    rw [hb, Finset.card_univ, Fintype.card_fin]
  have c2 : (Finset.univ.filter fun e : Q × Fin s => e.1 * h e.2 = v).card = s := by
    have hb : (Finset.univ.filter fun e : Q × Fin s => e.1 * h e.2 = v).card =
        (Finset.univ : Finset (Fin s)).card :=
      Finset.card_bij (fun e _ => e.2) (fun _ _ => Finset.mem_univ _)
        (fun e he e' he' hee => by
          have a1 := (Finset.mem_filter.1 he).2
          have a2 := (Finset.mem_filter.1 he').2
          refine Prod.ext ?_ hee
          rw [show e.2 = e'.2 from hee] at a1
          exact mul_right_cancel (a1.trans a2.symm))
        (fun i _ => ⟨(v * (h i)⁻¹, i), by simp, rfl⟩)
    rw [hb, Finset.card_univ, Fintype.card_fin]
  show (Finset.univ.filter fun e : Q × Fin s => e.1 = v ∨ e.1 * h e.2 = v).card = 2 * s
  rw [e1, Finset.card_union_of_disjoint hdis, c1, c2]
  ring

def cayleyAdjGraph (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ} (h : Fin s → Q)
    (g : Q) : SimpleGraph Q :=
  (cayleyNetwork Q h g).underlyingGraph

theorem cayleyNetwork_adj (h : Fin s → Q) (g : Q) (hh : ∀ i, h i ≠ 1) (x : Q) (i : Fin s) :
    (cayleyAdjGraph Q h g).Adj x (x * h i) :=
  ⟨fun he => hh i (mul_eq_left.1 he.symm), Or.inl ⟨(x, i), rfl⟩⟩

theorem cayleyNetwork_adj_mul (h : Fin s → Q) (g : Q) (y : Q) {u w : Q}
    (huw : (cayleyAdjGraph Q h g).Adj u w) : (cayleyAdjGraph Q h g).Adj (y * u) (y * w) := by
  obtain ⟨hne, hrel⟩ := huw
  refine ⟨fun he => hne (show (u : Q) = w from
    mul_left_cancel (show (y * u : Q) = y * w from he)), ?_⟩
  rcases hrel with ⟨e, he⟩ | ⟨e, he⟩
  · refine Or.inl ⟨(y * e.1, e.2), ?_⟩
    have h1 : e.1 = u := congrArg Prod.fst he
    have h2 : e.1 * h e.2 = w := congrArg Prod.snd he
    show ((y * e.1, y * e.1 * h e.2) : Q × Q) = ((y * u, y * w) : Q × Q)
    rw [← h2, h1, mul_assoc]
  · refine Or.inr ⟨(y * e.1, e.2), ?_⟩
    have h1 : e.1 = w := congrArg Prod.fst he
    have h2 : e.1 * h e.2 = u := congrArg Prod.snd he
    show ((y * e.1, y * e.1 * h e.2) : Q × Q) = ((y * w, y * u) : Q × Q)
    rw [← h2, h1, mul_assoc]

theorem cayleyNetwork_connected (h : Fin s → Q) (g : Q) (hh : ∀ i, h i ≠ 1)
    (hgen : Subgroup.closure (Set.range h) = ⊤) :
    (cayleyNetwork Q h g).underlyingGraph.Connected := by
  let G := cayleyAdjGraph Q h g
  let L : Q → G →g G := fun y => ⟨fun u => y * u, fun huw => cayleyNetwork_adj_mul h g y huw⟩
  have key : ∀ x : Q, G.Reachable 1 x := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range h) := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := cayleyNetwork_adj h g hh 1 i
      rw [one_mul] at this
      exact this.reachable
    | one => exact SimpleGraph.Reachable.refl _
    | mul x y _ _ hx hy =>
      refine hx.trans ?_
      have h2 := hy.map (L x)
      have e1 : (L x) 1 = x := mul_one x
      have e2 : (L x) y = x * y := rfl
      rw [e1, e2] at h2
      exact h2
    | inv x _ hx =>
      have h2 := hx.map (L x⁻¹)
      have e1 : (L x⁻¹) 1 = x⁻¹ := mul_one _
      have e2 : (L x⁻¹) x = 1 := inv_mul_cancel x
      rw [e1, e2] at h2
      exact h2.symm
  have hc : G.Connected := ⟨fun u w => ((key u).symm).trans (key w)⟩
  exact hc

section Cycle

variable (φ : FreeGroup (Fin (s + 1)) →* Q)

def edgeLetter : (translationNetwork φ).E ⊕ (translationNetwork φ).S → Fin (s + 1)
  | .inl e => e.2.succ
  | .inr _ => 0

theorem augmentedEnds_snd (a : (translationNetwork φ).E ⊕ (translationNetwork φ).S) :
    (show Q from ((translationNetwork φ).augmentedEnds a).2) =
      (show Q from ((translationNetwork φ).augmentedEnds a).1) *
        φ (FreeGroup.of (edgeLetter φ a)) := by
  rcases a with e | x <;> rfl

theorem eq_of_augmentedEnds_eq {a b : (translationNetwork φ).E ⊕ (translationNetwork φ).S}
    (hab : (translationNetwork φ).augmentedEnds a = (translationNetwork φ).augmentedEnds b)
    (hl : edgeLetter φ a = edgeLetter φ b) : a = b := by
  rcases a with ⟨x, i⟩ | x <;> rcases b with ⟨y, j⟩ | y
  · have h1 := congrArg Prod.fst hab
    have h2 : i.succ = j.succ := hl
    exact congrArg Sum.inl (Prod.ext h1 (Fin.succ_injective _ h2))
  · exact absurd hl (Fin.succ_ne_zero i)
  · exact absurd hl.symm (Fin.succ_ne_zero j)
  · exact congrArg Sum.inr (congrArg Prod.fst hab)

omit [Fintype Q] [DecidableEq Q] in
theorem prod_ofFn_eq_one {n : ℕ} (f v : Fin (n + 1) → Q) (hv : ∀ k, v (k + 1) = v k * f k) :
    (List.ofFn f).prod = 1 := by
  have key : ∀ j, j ≤ n + 1 → ((List.ofFn f).take j).prod =
      (v 0)⁻¹ * v ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      rw [List.prod_take_succ _ _ (by rw [List.length_ofFn]; omega), ih (by omega),
        List.getElem_ofFn, mul_assoc]
      congr 1
      have e1 : (⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = ⟨j, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [e1, ← hv]
      congr 1
      apply Fin.ext
      rw [Fin.val_add]
      simp [Nat.add_mod_mod]
  have := key (n + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at this
  rw [this]
  simp

theorem exists_word_of_isCycle {n : ℕ} {c : Fin (n + 1) → (translationNetwork φ).E ⊕
    (translationNetwork φ).S} {v : Fin (n + 1) → Q}
    (hc : IsCycle (translationNetwork φ).augmentedEnds c v) :
    ∃ W : List (Fin (s + 1) × Bool), W.length = n + 1 ∧ FreeGroup.IsReduced W ∧
      φ (FreeGroup.mk W) = 1 := by
  classical
  obtain ⟨hcinj, hvinj, hends⟩ := hc
  set A := (translationNetwork φ).augmentedEnds with hA
  let ε : Fin (n + 1) → Bool := fun k => decide (A (c k) = (v k, v (k + 1)))
  let gen : Fin (n + 1) → Q := fun k => φ (FreeGroup.of (edgeLetter φ (c k)))
  let t : Fin (n + 1) → Q := fun k => cond (ε k) (gen k) (gen k)⁻¹
  have hstep : ∀ k, v (k + 1) = v k * t k := by
    intro k
    have hs := augmentedEnds_snd φ (c k)
    by_cases he : A (c k) = (v k, v (k + 1))
    · have hεk : ε k = true := decide_eq_true he
      show v (k + 1) = v k * cond (ε k) (gen k) (gen k)⁻¹
      rw [hεk]
      rw [← hA, he] at hs
      exact hs
    · have hεk : ε k = false := decide_eq_false he
      have he' : A (c k) = (v (k + 1), v k) := (hends k).resolve_left he
      show v (k + 1) = v k * cond (ε k) (gen k) (gen k)⁻¹
      rw [hεk, Bool.cond_false]
      rw [← hA, he'] at hs
      simp only at hs
      rw [hs, mul_inv_cancel_right]
  refine ⟨List.ofFn fun k => (edgeLetter φ (c k), ε k), by simp, ?_, ?_⟩
  · unfold FreeGroup.IsReduced
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    intro hl
    by_contra hεne
    set K : Fin (n + 1) := ⟨i, by omega⟩ with hK
    set K1 : Fin (n + 1) := ⟨i + 1, hi⟩ with hK1
    have hKK : K + 1 = K1 := by
      apply Fin.ext
      simp [Fin.val_add, hK, hK1, Nat.add_mod_mod, Nat.mod_eq_of_lt hi]
    have hgen : gen K = gen K1 := by
      show φ (FreeGroup.of (edgeLetter φ (c K))) = φ (FreeGroup.of (edgeLetter φ (c K1)))
      rw [show edgeLetter φ (c K) = edgeLetter φ (c K1) from hl]
    have htt : t K * t K1 = 1 := by
      show cond (ε K) (gen K) (gen K)⁻¹ * cond (ε K1) (gen K1) (gen K1)⁻¹ = 1
      rw [hgen]
      cases h1 : ε K <;> cases h2 : ε K1
      · exact absurd (h1.trans h2.symm) hεne
      · simp
      · simp
      · exact absurd (h1.trans h2.symm) hεne
    have hback : v (K1 + 1) = v K := by
      rw [hstep K1, ← hKK, hstep K, mul_assoc, hKK, htt, mul_one]
    by_cases hn : 2 ≤ n
    · have hne : K1 + 1 ≠ K := by
        intro heq
        have h3 : (i + 1 + 1) % (n + 1) = i := by
          have := congrArg Fin.val heq
          simpa [Fin.val_add, hK, hK1, Nat.add_mod_mod] using this
        rcases Nat.lt_or_ge (i + 1 + 1) (n + 1) with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at h3
          omega
        · have h5 : i + 1 + 1 = n + 1 := by omega
          rw [h5, Nat.mod_self] at h3
          omega
      exact hne (hvinj hback)
    · have hn1 : n = 1 := by omega
      subst hn1
      have hi0 : i = 0 := by omega
      have hK1K : K1 + 1 = K := by
        subst hi0
        rfl
      have hAeq : A (c K) = A (c K1) := by
        have e0 := hends K
        have e1 := hends K1
        rw [hKK] at e0
        rw [hK1K] at e1
        cases h1 : ε K <;> cases h2 : ε K1
        · exact absurd (h1.trans h2.symm) hεne
        · have a1 : ¬ A (c K) = (v K, v (K + 1)) := of_decide_eq_false h1
          have a2 : A (c K1) = (v K1, v (K1 + 1)) := of_decide_eq_true h2
          rw [hKK] at a1
          rw [hK1K] at a2
          exact (e0.resolve_left a1).trans a2.symm
        · have a1 : A (c K) = (v K, v (K + 1)) := of_decide_eq_true h1
          have a2 : ¬ A (c K1) = (v K1, v (K1 + 1)) := of_decide_eq_false h2
          rw [hKK] at a1
          rw [hK1K] at a2
          exact a1.trans (e1.resolve_left a2).symm
        · exact absurd (h1.trans h2.symm) hεne
      have hcc := eq_of_augmentedEnds_eq φ hAeq hl
      have := congrArg Fin.val (hcinj hcc)
      simp [hK, hK1] at this
  · have hφ : φ = FreeGroup.lift fun i => φ (FreeGroup.of i) :=
      FreeGroup.ext_hom _ _ fun i => by rw [FreeGroup.lift_apply_of]
    rw [DFunLike.congr_fun hφ (FreeGroup.mk _), FreeGroup.lift_mk, List.map_ofFn]
    exact prod_ofFn_eq_one t v hstep

end Cycle

end B0128
