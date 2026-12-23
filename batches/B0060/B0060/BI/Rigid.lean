module

public import B0060.BI.Construction

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

section Sums

variable {R : Type*} [Ring R] {S : Type*} [Fintype S]

theorem eq_mul_of_forall_ne {Q x : R} {q : S → R} (hq : ∑ b, q b = Q) (hx : x * Q = x)
    {b₀ : S} (h : ∀ b, b ≠ b₀ → x * q b = 0) : x = x * q b₀ := by
  calc x = x * ∑ b, q b := by rw [hq, hx]
    _ = x * q b₀ := by
      rw [Finset.mul_sum, Finset.sum_eq_single b₀ (fun b _ hb => h b hb)
        (fun h' => absurd (Finset.mem_univ b₀) h')]

theorem eq_mul_of_forall_ne' {Q y : R} {p : S → R} (hp : ∑ a, p a = Q) (hy : Q * y = y)
    {a₀ : S} (h : ∀ a, a ≠ a₀ → p a * y = 0) : y = p a₀ * y := by
  calc y = (∑ a, p a) * y := by rw [hp, hy]
    _ = p a₀ * y := by
      rw [Finset.sum_mul, Finset.sum_eq_single a₀ (fun a _ ha => h a ha)
        (fun h' => absurd (Finset.mem_univ a₀) h')]

theorem eq_zero_of_forall_mul {Q x : R} {q : S → R} (hq : ∑ b, q b = Q) (hx : x * Q = x)
    (h : ∀ b, x * q b = 0) : x = 0 := by
  calc x = x * ∑ b, q b := by rw [hq, hx]
    _ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ => h b

theorem eq_zero_of_forall_mul' {Q y : R} {p : S → R} (hp : ∑ a, p a = Q) (hy : Q * y = y)
    (h : ∀ a, p a * y = 0) : y = 0 := by
  calc y = (∑ a, p a) * y := by rw [hp, hy]
    _ = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun a _ => h a

theorem list_ofFn_prod_two_of_eq {M : Type*} [Monoid M] {n : ℕ} (hn : n = 2) (f : Fin n → M) :
    (List.ofFn f).prod = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
  subst hn
  exact (by simp [List.ofFn_succ] : (List.ofFn f).prod = f 0 * f 1)

theorem list_ofFn_prod_three_of_eq {M : Type*} [Monoid M] {n : ℕ} (hn : n = 3) (f : Fin n → M) :
    (List.ofFn f).prod = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ := by
  subst hn
  exact (by simp [List.ofFn_succ, mul_assoc] : (List.ofFn f).prod = f 0 * f 1 * f 2)

end Sums

section Support

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {S : Type*} [Fintype S]

theorem eq_zero_of_sum_filter {p : S → 𝒜} (hp : ∀ a, IsStarProjection (p a))
    (hs : ∑ a, p a = 1) {U : Finset S} (hU : ∑ a ∈ U, p a = 1) {a : S} (ha : a ∉ U) :
    p a = 0 := by
  calc p a = p a * ∑ b ∈ U, p b := by rw [hU, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b hb => mul_eq_zero_of_sum_eq_one hp hs ?_
      rintro rfl
      exact ha hb

end Support

variable {I : ConstraintSystem} (e : Const I ≃ Fin (Nat.card (Const I)))

def constTuple (J : Type) (w : Base I) : J → Elt I := fun _ => .base w

theorem mem_B_rel {R : Fin 5} {t : Fin 2 → Elt I} :
    t ∈ (B I e).rel R ↔ (t 0, t 1) ∈ (if R.val = 0 then chainRel I e
      else graphRel I ⟨R.val - 1, by have := R.isLt; omega⟩) :=
  Iff.rfl

theorem mem_pow_B_rel {J : Type} [Fintype J] [DecidableEq J] {R : Fin 5}
    {t : Fin 2 → J → Elt I} :
    t ∈ ((B I e).pow J).rel R ↔ ∀ ι, ![t 0 ι, t 1 ι] ∈ (B I e).rel R := by
  have key : ∀ ι, (fun i => t i ι) ∈ (B I e).rel R ↔ ![t 0 ι, t 1 ι] ∈ (B I e).rel R := by
    intro ι
    rw [mem_B_rel, mem_B_rel]
    exact Iff.rfl
  exact forall_congr' key

theorem pair_zero {X : Struct σ₀} {orac : Bool} {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜]
    {p : X.Dom → Elt I → 𝒜} (hp : IsQHom orac X (B I e) p) {R : Fin 5} {t : Fin 2 → X.Dom}
    (ht : t ∈ X.rel R) {s : Fin 2 → Elt I} (hs : s ∉ (B I e).rel R) :
    p (t 0) (s 0) * p (t 1) (s 1) = 0 := by
  have h := hp.forbid ht hs
  rwa [list_ofFn_prod_two_of_eq rfl] at h

theorem chain_mem_const_iff (c c' : Const I) :
    (Elt.base (.const c), Elt.base (.const c')) ∈ chainRel I e ↔ (e c').val = (e c).val + 1 := by
  constructor
  · rintro ⟨k, hk, hq⟩
    simp only [Prod.mk.injEq, Elt.base.injEq, Base.const.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    simp
  · intro hcc
    have hk : (e c).val + 1 < Nat.card (Const I) := hcc ▸ (e c').isLt
    refine ⟨(e c).val, hk, ?_⟩
    have h1 : e.symm ⟨(e c).val, Nat.lt_of_succ_lt hk⟩ = c := by
      rw [Equiv.symm_apply_eq]
    have h2 : e.symm ⟨(e c).val + 1, hk⟩ = c' := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext hcc.symm
    rw [h1, h2]

theorem chain_mem_cases {b b' : Elt I} (hq : (b, b') ∈ chainRel I e) :
    ∃ c c', b = .base (.const c) ∧ b' = .base (.const c') ∧ (e c').val = (e c).val + 1 := by
  obtain ⟨k, hk, hq⟩ := hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨_, _, rfl, rfl, by simp⟩

section Rigid

variable {J : Type} [Fintype J] [DecidableEq J] {𝒜 : Type*} [CStarAlgebra 𝒜]
  {h : (J → Elt I) → Elt I → 𝒜}

theorem chain_zero (hh : IsQHom false ((B I e).pow J) (B I e) h) {c c' : Const I}
    (hcc : (e c').val = (e c).val + 1) {b b' : Elt I} (hb : (b, b') ∉ chainRel I e) :
    h (constTuple J (.const c)) b * h (constTuple J (.const c')) b' = 0 := by
  have ht : (![constTuple J (.const c), constTuple J (.const c')] : Fin 2 → J → Elt I) ∈
      ((B I e).pow J).rel 0 := by
    refine (mem_pow_B_rel e).mpr fun ι => ?_
    show ![Elt.base (.const c), Elt.base (.const c')] ∈ (B I e).rel 0
    exact (chain_mem_iff e _ _).mpr ((chain_mem_const_iff e c c').mpr hcc)
  exact pair_zero e hh ht (s := ![b, b']) fun hm => hb ((chain_mem_iff e b b').mp hm)

theorem chain_rigid (hh : IsQHom false ((B I e).pow J) (B I e) h) (κ : Const I) :
    h (constTuple J (.const κ)) (.base (.const κ)) = 1 := by
  classical
  have hm3 := card_const_ge_three (I := I)
  let K : ℕ → Const I := fun n => if hn : n < Nat.card (Const I) then e.symm ⟨n, hn⟩ else κ
  have heK : ∀ n, n < Nat.card (Const I) → (e (K n)).val = n := by
    intro n hn
    simp only [K, hn, ↓reduceDIte, Equiv.apply_symm_apply]
  have hKe : ∀ c, K (e c).val = c := by
    intro c
    simp only [K, (e c).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have hKeq : ∀ c n, (e c).val = n → c = K n := by
    intro c n hcn
    rw [← hcn, hKe]
  have hsum : ∀ k, ∑ b, h (constTuple J (.const (K k))) b = 1 := fun k => hh.sum_eq_one _
  have hedge : ∀ k, k + 1 < Nat.card (Const I) → ∀ {b b' : Elt I}, (b, b') ∉ chainRel I e →
      h (constTuple J (.const (K k))) b * h (constTuple J (.const (K (k + 1)))) b' = 0 := by
    intro k hk b b' hb
    refine chain_zero e hh ?_ hb
    rw [heK k (by omega), heK (k + 1) hk]
  have hstep : ∀ k n, k + 1 < Nat.card (Const I) → n + 1 < Nat.card (Const I) →
      h (constTuple J (.const (K k))) (.base (.const (K n))) =
        h (constTuple J (.const (K (k + 1)))) (.base (.const (K (n + 1)))) := by
    intro k n hk hn
    have h1 := eq_mul_of_forall_ne (hsum (k + 1)) (mul_one _)
      (x := h (constTuple J (.const (K k))) (.base (.const (K n))))
      (b₀ := .base (.const (K (n + 1)))) fun b' hb' => hedge k hk fun hm => by
        obtain ⟨c, c', hc, hc', hcc⟩ := chain_mem_cases e hm
        simp only [Elt.base.injEq, Base.const.injEq] at hc
        subst hc
        rw [heK n (by omega)] at hcc
        exact hb' (by rw [hc', hKeq c' (n + 1) hcc])
    have h2 := eq_mul_of_forall_ne' (hsum k) (one_mul _)
      (y := h (constTuple J (.const (K (k + 1)))) (.base (.const (K (n + 1)))))
      (a₀ := .base (.const (K n))) fun b hb => hedge k hk fun hm => by
        obtain ⟨c, c', hc, hc', hcc⟩ := chain_mem_cases e hm
        simp only [Elt.base.injEq, Base.const.injEq] at hc'
        subst hc'
        rw [heK (n + 1) hn] at hcc
        exact hb (by rw [hc, hKeq c n (by omega)])
    exact h1.trans h2.symm
  have htop : ∀ k, k + 1 < Nat.card (Const I) →
      h (constTuple J (.const (K k))) (.base (.const (K (Nat.card (Const I) - 1)))) = 0 := by
    intro k hk
    refine eq_zero_of_forall_mul (hsum (k + 1)) (mul_one _) fun b' => hedge k hk fun hm => ?_
    obtain ⟨c, c', hc, -, hcc⟩ := chain_mem_cases e hm
    simp only [Elt.base.injEq, Base.const.injEq] at hc
    subst hc
    rw [heK _ (by omega)] at hcc
    have := (e c').isLt
    omega
  have hbot : ∀ k, k + 1 < Nat.card (Const I) →
      h (constTuple J (.const (K (k + 1)))) (.base (.const (K 0))) = 0 := by
    intro k hk
    refine eq_zero_of_forall_mul' (hsum k) (one_mul _) fun b => hedge k hk fun hm => ?_
    obtain ⟨c, c', -, hc', hcc⟩ := chain_mem_cases e hm
    simp only [Elt.base.injEq, Base.const.injEq] at hc'
    subst hc'
    rw [heK 0 (by omega)] at hcc
    omega
  have hnonconst : ∀ k, k < Nat.card (Const I) → ∀ b : Elt I, (∀ c, b ≠ .base (.const c)) →
      h (constTuple J (.const (K k))) b = 0 := by
    intro k hk b hb
    by_cases hk1 : k + 1 < Nat.card (Const I)
    · refine eq_zero_of_forall_mul (hsum (k + 1)) (mul_one _) fun b' => hedge k hk1 fun hm => ?_
      obtain ⟨c, -, hc, -⟩ := chain_mem_cases e hm
      exact hb c hc
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine eq_zero_of_forall_mul' (hsum k') (one_mul _) fun b' =>
        hedge k' (by omega) fun hm => ?_
      obtain ⟨-, c', -, hc', -⟩ := chain_mem_cases e hm
      exact hb c' hc'
  have hiter : ∀ d k n, k + d < Nat.card (Const I) → n + d < Nat.card (Const I) →
      h (constTuple J (.const (K k))) (.base (.const (K n))) =
        h (constTuple J (.const (K (k + d)))) (.base (.const (K (n + d)))) := by
    intro d
    induction d with
    | zero => intro k n _ _; rfl
    | succ d ih =>
      intro k n hk hn
      rw [ih k n (by omega) (by omega)]
      exact hstep (k + d) (n + d) (by omega) (by omega)
  have hne : ∀ k n, k < Nat.card (Const I) → n < Nat.card (Const I) → n ≠ k →
      h (constTuple J (.const (K k))) (.base (.const (K n))) = 0 := by
    intro k n hk hn hnk
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have h1 := hiter n (k - n) 0 (by omega) (by omega)
      rw [show k - n + n = k by omega, show 0 + n = n by omega] at h1
      rw [← h1]
      obtain ⟨k', hk'⟩ : ∃ k', k - n = k' + 1 := ⟨k - n - 1, by omega⟩
      rw [hk']
      exact hbot k' (by omega)
    · rw [hiter (Nat.card (Const I) - 1 - n) k n (by omega) (by omega),
        show n + (Nat.card (Const I) - 1 - n) = Nat.card (Const I) - 1 by omega]
      exact htop _ (by omega)
  have hdiag : ∀ k, k < Nat.card (Const I) →
      h (constTuple J (.const (K k))) (.base (.const (K k))) = 1 := by
    intro k hk
    have hs := hsum k
    rw [Finset.sum_eq_single (Elt.base (.const (K k)))] at hs
    · exact hs
    · intro b _ hb
      by_cases hbc : ∃ c, b = .base (.const c)
      · obtain ⟨c, rfl⟩ := hbc
        rw [hKeq c (e c).val rfl]
        refine hne k _ hk (e c).isLt fun hck => hb ?_
        rw [hKeq c k hck]
      · push Not at hbc
        exact hnonconst k hk b hbc
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  have := hdiag (e κ).val (e κ).isLt
  rwa [hKe] at this

open scoped Classical in
theorem coord_sum (hh : IsQHom false ((B I e).pow J) (B I e) h) (w : J → Elt I) (j : Fin 4)
    (b : Elt I) :
    h (fun ι => .base (coord I j (w ι))) b = ∑ w' with .base (coord I j w') = b, h w w' := by
  refine coarse_eq (h w) (h fun ι => .base (coord I j (w ι))) (hh.sum_eq_one _)
    (hh.sum_eq_one _) (fun w' => .base (coord I j w')) (fun w' b hb => ?_) b
  have ht : (![w, fun ι => .base (coord I j (w ι))] : Fin 2 → J → Elt I) ∈
      ((B I e).pow J).rel j.succ := by
    refine (mem_pow_B_rel e).mpr fun ι => ?_
    show ![w ι, Elt.base (coord I j (w ι))] ∈ (B I e).rel j.succ
    exact (graph_mem_iff e j _ _).mpr rfl
  exact pair_zero e hh ht (s := ![w', b]) fun hm => hb ((graph_mem_iff e j w' b).mp hm)

open scoped Classical in
theorem coord_prod (hh : IsQHom false ((B I e).pow J) (B I e) h) (w : J → Elt I)
    (w' : Elt I) :
    h w w' = (List.ofFn fun j : Fin 4 =>
      h (fun ι => .base (coord I j (w ι))) (.base (coord I j w'))).prod := by
  have hrw : (fun j : Fin 4 => h (fun ι => .base (coord I j (w ι))) (.base (coord I j w'))) =
      fun j => ∑ a ∈ Finset.univ.filter
        (fun a => Elt.base (coord I j a) = .base (coord I j w')), h w a := by
    funext j
    exact coord_sum e hh w j _
  rw [hrw, prod_ofFn_sum_filter (h w) (hh.idem w) (fun a b hab => hh.orth w hab)
    (hh.sum_eq_one w)]
  rw [Finset.sum_eq_single w']
  · intro b hb hbw
    exfalso
    apply hbw
    have hb' := (Finset.mem_filter.mp hb).2
    exact coord_injective (funext fun i => Elt.base.inj (Finset.mem_filter.mp (hb' i)).2)
  · intro hw
    exfalso
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

theorem support_base (hh : IsQHom false ((B I e).pow J) (B I e) h) (a : J → Base I) (T : Table I)
    (t : Fin T.arity → Base I) (ht : t ∈ T.tuples I) :
    h (fun ι => .base (a ι)) (.row T t ht) = 0 := by
  classical
  have h3 := coord_sum e hh (fun ι => .base (a ι)) 3 (.base (.const .zero))
  have h1 : h (fun ι => .base (coord I 3 (.base (a ι)))) (.base (.const .zero)) = 1 :=
    chain_rigid e hh .zero
  rw [h1] at h3
  refine eq_zero_of_sum_filter (hh.proj _) (hh.sum_eq_one _) h3.symm ?_
  intro hm
  have hm2 := (Finset.mem_filter.mp hm).2
  rw [coord_three_row] at hm2
  cases hm2

theorem support_row (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (w' : Elt I) (hw' : ∀ t' h', w' ≠ .row T t' h') :
    h (fun ι => .row T (t ι).1 (t ι).2) w' = 0 := by
  classical
  have h3 := coord_sum e hh (fun ι => .row T (t ι).1 (t ι).2) 3 (.base (.const (.table T)))
  have hc : (fun ι => Elt.base (coord I 3 (.row T (t ι).1 (t ι).2))) =
      constTuple J (.const (.table T)) := by
    funext ι
    rw [coord_three_row]
    rfl
  rw [hc, chain_rigid e hh] at h3
  refine eq_zero_of_sum_filter (hh.proj _) (hh.sum_eq_one _) h3.symm ?_
  intro hw
  have hw2 := (Finset.mem_filter.mp hw).2
  cases w' with
  | base o =>
    rw [coord_three_base] at hw2
    cases hw2
  | row T' t' h' =>
    rw [coord_three_row] at hw2
    cases hw2
    exact hw' t' h' rfl

theorem sum_base_eq_one (hh : IsQHom false ((B I e).pow J) (B I e) h) (a : J → Base I) :
    ∑ c : Base I, h (fun ι => .base (a ι)) (.base c) = 1 := by
  classical
  let emb : Base I ↪ Elt I := ⟨Elt.base, fun _ _ hc => Elt.base.inj hc⟩
  calc ∑ c : Base I, h (fun ι => .base (a ι)) (.base c) =
        ∑ b ∈ Finset.univ.map emb, h (fun ι => .base (a ι)) b :=
          (Finset.sum_map Finset.univ emb (h fun ι => .base (a ι))).symm
    _ = ∑ b, h (fun ι => .base (a ι)) b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        cases b with
        | base c => exact absurd (Finset.mem_map_of_mem emb (Finset.mem_univ c)) hb
        | row T t ht => exact support_base e hh a T t ht
    _ = 1 := hh.sum_eq_one _

noncomputable instance (T : Table I) : Fintype {s // s ∈ T.tuples I} := Fintype.ofFinite _

def rowFam (h : (J → Elt I) → Elt I → 𝒜) (T : Table I) (t : J → {s // s ∈ T.tuples I})
    (s : {s // s ∈ T.tuples I}) : 𝒜 :=
  h (fun ι => .row T (t ι).1 (t ι).2) (.row T s.1 s.2)

def colIdx (T : Table I) (k : Fin T.arity) : Fin 4 :=
  ⟨k.val, lt_of_lt_of_le k.isLt (by have := table_arity_le T; omega)⟩

theorem coord_colIdx (T : Table I) (t : Fin T.arity → Base I) (ht : t ∈ T.tuples I)
    (k : Fin T.arity) : coord I (colIdx T k) (.row T t ht) = t k :=
  coord_row_lt _ T t ht k.isLt

open scoped Classical in
theorem sum_rows_filter (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (P : Elt I → Prop) :
    ∑ w with P w, h (fun ι => .row T (t ι).1 (t ι).2) w =
      ∑ s : {s // s ∈ T.tuples I} with P (.row T s.1 s.2), rowFam h T t s := by
  let emb : {s // s ∈ T.tuples I} ↪ Elt I :=
    ⟨fun s => .row T s.1 s.2, fun s s' hs => Subtype.ext (eq_of_heq (Elt.row.inj hs).2)⟩
  calc ∑ w with P w, h (fun ι => .row T (t ι).1 (t ι).2) w =
        ∑ w ∈ (Finset.univ.filter fun s : {s // s ∈ T.tuples I} => P (.row T s.1 s.2)).map emb,
          h (fun ι => .row T (t ι).1 (t ι).2) w := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro w hw
          rw [Finset.mem_map] at hw
          obtain ⟨s, hs, rfl⟩ := hw
          rw [Finset.mem_filter] at hs ⊢
          exact ⟨Finset.mem_univ _, hs.2⟩
        · intro w hw hw'
          rw [Finset.mem_filter] at hw
          cases w with
          | base o => exact support_row e hh T t _ fun t' h' => by simp
          | row T' s' hs' =>
            by_cases hT : T' = T
            · subst hT
              exfalso
              apply hw'
              rw [Finset.mem_map]
              exact ⟨⟨s', hs'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, rfl⟩
            · exact support_row e hh T t _ fun t' h' heq => hT (Elt.row.inj heq).1
    _ = _ := Finset.sum_map _ _ _

theorem rows_sum (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) : ∑ s, rowFam h T t s = 1 := by
  let emb : {s // s ∈ T.tuples I} ↪ Elt I :=
    ⟨fun s => .row T s.1 s.2, fun s s' hs => Subtype.ext (eq_of_heq (Elt.row.inj hs).2)⟩
  calc ∑ s, rowFam h T t s =
        ∑ w ∈ Finset.univ.map emb, h (fun ι => .row T (t ι).1 (t ι).2) w :=
          (Finset.sum_map Finset.univ emb (h fun ι => .row T (t ι).1 (t ι).2)).symm
    _ = ∑ w, h (fun ι => .row T (t ι).1 (t ι).2) w := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        refine support_row e hh T t w fun t' h' hw' => hw ?_
        rw [hw']
        exact Finset.mem_map_of_mem emb (Finset.mem_univ ⟨t', h'⟩)
    _ = 1 := hh.sum_eq_one _

theorem rows_idem (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (s : {s // s ∈ T.tuples I}) :
    rowFam h T t s * rowFam h T t s = rowFam h T t s :=
  hh.idem _ _

theorem rows_orth (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) {s s' : {s // s ∈ T.tuples I}} (hs : s ≠ s') :
    rowFam h T t s * rowFam h T t s' = 0 :=
  hh.orth _ fun heq => hs (Subtype.ext (eq_of_heq (Elt.row.inj heq).2))

open scoped Classical in
theorem col_eq_sum (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k : Fin T.arity) (c : Base I) :
    h (fun ι => .base ((t ι).1 k)) (.base c) = ∑ s with s.1 k = c, rowFam h T t s := by
  have hcol : (fun ι => Elt.base ((t ι).1 k)) =
      fun ι => Elt.base (coord I (colIdx T k) (.row T (t ι).1 (t ι).2)) := by
    funext ι
    rw [coord_colIdx]
  rw [hcol, coord_sum e hh (fun ι => .row T (t ι).1 (t ι).2) (colIdx T k) (.base c),
    sum_rows_filter e hh T t]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
  rw [coord_colIdx, Elt.base.injEq]

theorem base_forbidden (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (b : Fin T.arity → Base I) (hb : b ∉ T.tuples I) :
    (List.ofFn fun k => h (fun ι => .base ((t ι).1 k)) (.base (b k))).prod = 0 := by
  classical
  have hfun : (fun k => h (fun ι => .base ((t ι).1 k)) (.base (b k))) = fun k =>
      ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ T.tuples I} => s.1 k = b k), rowFam h T t s :=
    funext fun k => col_eq_sum e hh T t k (b k)
  rw [hfun, prod_ofFn_sum_filter (rowFam h T t) (rows_idem e hh T t)
    (fun s s' hs => rows_orth e hh T t hs) (rows_sum e hh T t)]
  refine Finset.sum_eq_zero fun s hs => ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hsb : s.1 = b := funext hs
  exact hb (hsb ▸ s.2)

theorem base_commute (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k k' : Fin T.arity) (c c' : Base I) :
    Commute (h (fun ι => .base ((t ι).1 k)) (.base c))
      (h (fun ι => .base ((t ι).1 k')) (.base c')) := by
  classical
  rw [col_eq_sum e hh T t k c, col_eq_sum e hh T t k' c']
  unfold Commute SemiconjBy
  rw [sum_mul_sum_of_orth (rowFam h T t) (rows_idem e hh T t)
      (fun s s' hs => rows_orth e hh T t hs),
    sum_mul_sum_of_orth (rowFam h T t) (rows_idem e hh T t)
      (fun s s' hs => rows_orth e hh T t hs),
    Finset.inter_comm]

end Rigid

end B0060.BI
