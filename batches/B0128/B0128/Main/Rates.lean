module

public import B0128.Certificate.Routing
public import B0128.Cut.Gap
public import Mathlib.Data.List.GetD

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open scoped ENNReal

theorem sum_map_ite_eq_count {β : Type*} [DecidableEq β] (e : β) :
    ∀ L : List (β × Bool),
      (L.map fun a => if a.1 = e then (1 : ℕ) else 0).sum = (L.map Prod.fst).count e := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    split_ifs <;> omega

theorem sum_fin_get_eq_count {β : Type*} [DecidableEq β] (e : β) (L : List (β × Bool)) :
    ∑ p : Fin L.length, (if (L.get p).1 = e then 1 else 0) = (L.map Prod.fst).count e := by
  rw [← sum_map_ite_eq_count e L, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp

theorem sum_map_flatMap_replicate {α : Type*} (D : List (α × ℝ)) (c : α × ℝ → ℕ) (g : α → ℝ) :
    ((D.flatMap fun x => List.replicate (c x) x.1).map g).sum =
      (D.map fun x => (c x : ℝ) * g x.1).sum := by
  induction D with
  | nil => simp
  | cons x D ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons]

theorem count_map_fst {β : Type*} [DecidableEq β] (e : β) :
    ∀ L : List (β × Bool), (L.map Prod.fst).count e = L.count (e, true) + L.count (e, false) := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨b, c⟩ := a
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Prod.mk.injEq]
    by_cases hb : b = e
    · subst hb
      cases c <;> simp <;> omega
    · simp [hb]

namespace Network

variable {N : Network} {K : Type*} [Field K]

theorem card_routeUnit_fiber {k : ℕ} (W : N.S × Fin k → List (N.E × Bool)) (e : N.E) :
    Fintype.card {u : RouteUnit W // unitEdge W u = e} =
      ∑ j, ((W j).map Prod.fst).count e := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => sum_fin_get_eq_count e (W j)

theorem arcNetOut_flow {f : N.E → Bool → ℝ} (v : N.V) :
    arcNetOut N.arcTail N.arcHead (fun a => f a.1 a.2) v = N.netOutflow f v := by
  unfold arcNetOut netOutflow
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [arcTail, arcHead, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem flow_le_certificate_of_flow {r : ℝ} (hr : 0 < r) {f : N.S → N.E → Bool → ℝ}
    (hf : N.IsMulticommodityFlow r f) : ENNReal.ofReal r ≤ N.linearCertificateRate K := by
  classical
  obtain ⟨hf0, hcap, hcons⟩ := hf
  have hdec : ∀ i, ∃ D : List (List (N.E × Bool) × ℝ),
      (N.src i ≠ N.snk i → ∀ x ∈ D, IsArcWalk N.arcTail N.arcHead (N.src i) (N.snk i) x.1 ∧
        0 < x.2) ∧ (N.src i ≠ N.snk i → (D.map Prod.snd).sum = r) ∧
      (∀ a, (D.map fun x => x.2 * (x.1.count a : ℝ)).sum ≤ f i a.1 a.2) := by
    intro i
    by_cases hst : N.src i = N.snk i
    · exact ⟨[], fun h => absurd hst h, fun h => absurd hst h, fun a => by simp [hf0]⟩
    · obtain ⟨D, h1, h2, h3⟩ := exists_walk_decomposition (tail := N.arcTail)
        (head := N.arcHead) hst _ (fun a => f i a.1 a.2) r le_rfl (fun a => hf0 _ _ _) hr.le
        (fun v => by rw [arcNetOut_flow, hcons i v])
      exact ⟨D, fun _ => h1, fun _ => h2, h3⟩
  choose D hD1 hD2 hD3 using hdec
  set P := ∑ i, (D i).length with hP
  have bound : ∀ M : ℕ, 0 < M →
      ENNReal.ofReal (r - (P + 1) / M) ≤ N.linearCertificateRate K := by
    intro M hM
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    let E : N.S → List (List (N.E × Bool)) := fun i =>
      (D i).flatMap fun x => List.replicate ⌊(M : ℝ) * x.2⌋₊ x.1
    set k := ⌊(M : ℝ) * r⌋₊ - P with hk
    have hlenE : ∀ i, N.src i ≠ N.snk i → (M : ℝ) * r - (D i).length ≤ (E i).length := by
      intro i hst
      have e1 : ((E i).length : ℝ) = ((D i).map fun x => (⌊(M : ℝ) * x.2⌋₊ : ℝ)).sum := by
        simp only [E, List.length_flatMap, List.length_replicate]
        rw [Nat.cast_list_sum, List.map_map]
        rfl
      have e2 : (M : ℝ) * r = ((D i).map fun x => (M : ℝ) * x.2).sum := by
        rw [← hD2 i hst, List.sum_map_mul_left]
      rw [e1, e2]
      have : ∀ L : List (List (N.E × Bool) × ℝ), (∀ x ∈ L, 0 < x.2) →
          (L.map fun x => (M : ℝ) * x.2).sum - L.length ≤
            (L.map fun x => (⌊(M : ℝ) * x.2⌋₊ : ℝ)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons x L ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
          have h2 := Nat.lt_floor_add_one ((M : ℝ) * x.2)
          push_cast
          linarith
      exact this _ fun x hx => (hD1 i hst x hx).2
    have hkE : ∀ i, N.src i ≠ N.snk i → k ≤ (E i).length := by
      intro i hst
      have h1 := hlenE i hst
      have h2 : (D i).length ≤ P := Finset.single_le_sum (f := fun i => (D i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      by_cases hle : P ≤ ⌊(M : ℝ) * r⌋₊
      · have h3 : ((k : ℕ) : ℝ) = ⌊(M : ℝ) * r⌋₊ - P := by
          rw [hk, Nat.cast_sub hle]
        have h4 := Nat.floor_le (mul_nonneg hMr.le hr.le)
        have h5 : ((D i).length : ℝ) ≤ P := by exact_mod_cast h2
        have : (k : ℝ) ≤ (E i).length := by rw [h3]; linarith
        exact_mod_cast this
      · rw [hk, Nat.sub_eq_zero_of_le (by omega)]
        exact Nat.zero_le _
    let W : N.S × Fin k → List (N.E × Bool) := fun j =>
      if N.src j.1 = N.snk j.1 then [] else (E j.1).getD j.2 []
    have hWmem : ∀ j, N.src j.1 ≠ N.snk j.1 → ∃ x ∈ D j.1, W j = x.1 := by
      intro j hst
      have hlt : (j.2 : ℕ) < (E j.1).length := lt_of_lt_of_le j.2.2 (hkE j.1 hst)
      have hm : (E j.1).getD j.2 [] ∈ E j.1 := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      simp only [E, List.mem_flatMap, List.mem_replicate] at hm
      obtain ⟨x, hx, -, hxe⟩ := hm
      refine ⟨x, hx, ?_⟩
      simp only [W, ite_eq_right hst]
      exact hxe
    have hWwalk : ∀ j, N.src j.1 ≠ N.snk j.1 →
        IsArcWalk N.arcTail N.arcHead (N.src j.1) (N.snk j.1) (W j) := by
      intro j hst
      obtain ⟨x, hx, hxe⟩ := hWmem j hst
      rw [hxe]
      exact (hD1 j.1 hst x hx).1
    have hload : ∀ e, Fintype.card {u : RouteUnit W // unitEdge W u = e} ≤ N.cap e * M := by
      intro e
      rw [card_routeUnit_fiber, Fintype.sum_prod_type]
      have hsess : ∀ i, (∑ l : Fin k, ((W (i, l)).map Prod.fst).count e : ℝ) ≤
          M * (f i e true + f i e false) := by
        intro i
        by_cases hst : N.src i = N.snk i
        · have h0 : ∀ l : Fin k, W (i, l) = [] := fun l => ite_eq_left hst
          simp only [h0, List.map_nil, List.count_nil, Nat.cast_zero, Finset.sum_const_zero]
          exact mul_nonneg hMr.le (add_nonneg (hf0 _ _ _) (hf0 _ _ _))
        · have hW' : ∀ l : Fin k, W (i, l) = (E i).getD l [] := fun l => ite_eq_right hst
          simp only [hW']
          have hof : (List.ofFn fun l : Fin k => (E i).getD l []) = (E i).take k := by
            apply List.ext_getElem
            · simp [Nat.min_eq_left (hkE i hst)]
            · intro p h1 h2
              have hp : p < (E i).length :=
                lt_of_lt_of_le (by simpa using h1) (hkE i hst)
              simp only [List.getElem_ofFn, List.getElem_take]
              rw [List.getD_eq_getElem _ _ hp]
          let g : List (N.E × Bool) → ℝ := fun L => ((L.count (e, true) : ℕ) : ℝ) +
            ((L.count (e, false) : ℕ) : ℝ)
          have hcnt : ∀ L : List (N.E × Bool), ((L.map Prod.fst).count e : ℝ) = g L := fun L => by
            simp only [g]
            rw [count_map_fst]
            push_cast
            ring
          have s1 : (∑ l : Fin k, (((E i).getD l []).map Prod.fst).count e : ℝ) =
              (((E i).take k).map g).sum := by
            simp only [hcnt]
            rw [← hof, List.map_ofFn, List.sum_ofFn]
            rfl
          have s2 : (((E i).take k).map g).sum ≤ ((E i).map g).sum :=
            ((List.take_sublist k (E i)).map _).sum_le_sum fun a ha => by
              obtain ⟨L, _, rfl⟩ := List.mem_map.1 ha
              simp only [g]
              positivity
          have s3 : ((E i).map g).sum =
              ((D i).map fun x => (⌊(M : ℝ) * x.2⌋₊ : ℝ) * g x.1).sum :=
            sum_map_flatMap_replicate (D i) _ g
          have s4 : ((D i).map fun x => (⌊(M : ℝ) * x.2⌋₊ : ℝ) * g x.1).sum ≤
              (M : ℝ) * (((D i).map fun x => x.2 * (x.1.count (e, true) : ℝ)).sum +
                ((D i).map fun x => x.2 * (x.1.count (e, false) : ℝ)).sum) := by
            rw [← List.sum_map_add, ← List.sum_map_mul_left]
            refine List.sum_le_sum fun x hx => ?_
            have hx2 := (hD1 i hst x hx).2
            have hfl := Nat.floor_le (mul_nonneg hMr.le hx2.le)
            have hc : (0 : ℝ) ≤ g x.1 := by
              simp only [g]
              positivity
            simp only [g] at hc ⊢
            nlinarith
          have s5 := hD3 i (e, true)
          have s6 := hD3 i (e, false)
          simp only at s5 s6
          rw [s1]
          nlinarith
      have hsum : (∑ i, ∑ l : Fin k, ((W (i, l)).map Prod.fst).count e : ℝ) ≤
          M * (N.cap e : ℝ) := by
        calc (∑ i, ∑ l : Fin k, ((W (i, l)).map Prod.fst).count e : ℝ)
            ≤ ∑ i, M * (f i e true + f i e false) := Finset.sum_le_sum fun i _ => hsess i
          _ = M * ∑ i, (f i e true + f i e false) := by rw [Finset.mul_sum]
          _ ≤ M * (N.cap e : ℝ) := mul_le_mul_of_nonneg_left (hcap e) hMr.le
      have : ((∑ i, ∑ l : Fin k, ((W (i, l)).map Prod.fst).count e : ℕ) : ℝ) ≤
          ((N.cap e * M : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hcert : N.CertifiesRate K k M := certifiesRate_of_routes hWwalk hload
    have hrate : (k : ℝ≥0∞) / M ≤ N.linearCertificateRate K :=
      le_iSup_of_le k (le_iSup_of_le M (le_iSup_of_le hM (le_iSup_of_le hcert le_rfl)))
    refine le_trans ?_ hrate
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hMr]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hMr]
    have h1 := Nat.lt_floor_add_one ((M : ℝ) * r)
    by_cases hle : P ≤ ⌊(M : ℝ) * r⌋₊
    · have h3 : ((k : ℕ) : ℝ) = ⌊(M : ℝ) * r⌋₊ - P := by rw [hk, Nat.cast_sub hle]
      rw [h3, sub_mul, div_mul_cancel₀ _ hMr.ne']
      linarith
    · have h4 : (⌊(M : ℝ) * r⌋₊ : ℝ) < P := by exact_mod_cast not_le.1 hle
      rw [sub_mul, div_mul_cancel₀ _ hMr.ne']
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
  by_contra hlt
  push Not at hlt
  have hfin : N.linearCertificateRate K ≠ ⊤ := ne_top_of_lt hlt
  set L := (N.linearCertificateRate K).toReal with hL
  have hLeq : N.linearCertificateRate K = ENNReal.ofReal L := (ENNReal.ofReal_toReal hfin).symm
  rw [hLeq, ENNReal.ofReal_lt_ofReal_iff hr] at hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((P + 1) / (r - L))
  have hrL : 0 < r - L := by linarith
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg (by positivity) hrL.le) hM
  have hb := bound M (by exact_mod_cast hM0)
  rw [hLeq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hb
  rw [div_lt_iff₀ hrL] at hM
  have : (P + 1) / (M : ℝ) < r - L := by
    rw [div_lt_iff₀ hM0]
    linarith
  linarith

end Network

theorem fractionalFlowRate_le_linearCertificateRate (N : Network) (K : Type*) [Field K] :
    N.fractionalFlowRate ≤ N.linearCertificateRate K := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun ⟨f, hf⟩ => ?_
  rcases hr.lt_or_eq with hr | hr
  · exact N.flow_le_certificate_of_flow hr hf
  · rw [← hr, ENNReal.ofReal_zero]
    exact bot_le

theorem certificate_rate_bounds : ∀ (N : Network) (K K' : Type u) [Field K] [Field K'],
    N.fractionalFlowRate ≤ N.linearCertificateRate K ∧
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.fractionalFlowRate ∧
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.linearCertificateRate K' := by
  intro N K K' _ _
  refine ⟨fractionalFlowRate_le_linearCertificateRate N K, N.linearCertificateRate_le_flow K,
    (N.linearCertificateRate_le_flow K).trans (mul_le_mul' le_rfl ?_)⟩
  exact fractionalFlowRate_le_linearCertificateRate N K'

end B0128
