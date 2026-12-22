module

public import B0038.Blocks.FinAlg

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V Q : Type*} [AddCommGroup V] [Module k V] [AddCommGroup Q]
  [Module k Q]

theorem finrank_le_iInf_ker_add_univ [FiniteDimensional k V] {ι : Type*} [Fintype ι]
    (f : ι → Module.End k V) :
    finrank k V ≤ finrank k ↥(⨅ i, LinearMap.ker (f i)) + ∑ i, rk (f i) := by
  have := finrank_le_iInf_ker_add Finset.univ f
  have e : (⨅ i ∈ (Finset.univ : Finset ι), LinearMap.ker (f i)) = ⨅ i, LinearMap.ker (f i) :=
    iInf_congr fun i => iInf_pos (Finset.mem_univ i)
  rw [e] at this
  exact this

theorem finrank_le_inf_iInf_ker_add [FiniteDimensional k V] {ι : Type*} [Fintype ι]
    (K : Submodule k V) (f : ι → Module.End k V) :
    finrank k K ≤ finrank k ↥(K ⊓ ⨅ i, LinearMap.ker (f i)) + ∑ i, rk (f i) := by
  have h1 := finrank_le_iInf_ker_add_univ f
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq K (⨅ i, LinearMap.ker (f i))
  have h3 := Submodule.finrank_le (K ⊔ ⨅ i, LinearMap.ker (f i))
  omega

theorem finrank_map_le_map_add [FiniteDimensional k V] (f : Module.End k V)
    {S K : Submodule k V} (h : S ≤ K) :
    finrank k ↥(K.map f) ≤ finrank k ↥(S.map f) + (finrank k K - finrank k S) := by
  have h1 := finrank_map_add_le (f ∘ₗ K.subtype) (S.comap K.subtype)
  have h2 : rk (f ∘ₗ K.subtype) = finrank k ↥(K.map f) := by
    unfold rk
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h3 : (S.comap K.subtype).map (f ∘ₗ K.subtype) = S.map f := by
    rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.2 h]
  have h4 : finrank k ↥(S.comap K.subtype) = finrank k S :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [h2, h3, h4] at h1
  exact h1

theorem linearIndependent_of_castSucc {s : ℕ} {ι : Type*} [Fintype ι] (F : Fin (s + 1) × ι → Q)
    (hv : LinearIndependent k fun x : Fin s × ι => F (x.1.castSucc, x.2))
    (hu : LinearIndependent k fun i =>
      (Submodule.span k (Set.range fun x : Fin s × ι => F (x.1.castSucc, x.2))).mkQ
        (F (Fin.last s, i))) :
    LinearIndependent k F := by
  classical
  rw [Fintype.linearIndependent_iff] at hv hu ⊢
  intro c hc
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hc
  have hmem : ∑ l : Fin s, ∑ i, c (l.castSucc, i) • F (l.castSucc, i) ∈
      Submodule.span k (Set.range fun x : Fin s × ι => F (x.1.castSucc, x.2)) :=
    Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  have hlast : ∀ i, c (Fin.last s, i) = 0 := by
    have h1 : (Submodule.span k (Set.range fun x : Fin s × ι => F (x.1.castSucc, x.2))).mkQ
        (∑ l : Fin s, ∑ i, c (l.castSucc, i) • F (l.castSucc, i)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    have h2 := congrArg
      (Submodule.span k (Set.range fun x : Fin s × ι => F (x.1.castSucc, x.2))).mkQ hc
    rw [map_add, h1, zero_add, map_zero, map_sum] at h2
    simp only [map_smul] at h2
    exact hu _ h2
  have hrest : ∀ l : Fin s, ∀ i, c (l.castSucc, i) = 0 := by
    have h0 : ∑ l : Fin s, ∑ i, c (l.castSucc, i) • F (l.castSucc, i) = 0 := by
      simpa [hlast] using hc
    have := hv (fun x => c (x.1.castSucc, x.2)) (by rw [Fintype.sum_prod_type]; exact h0)
    exact fun l i => this (l, i)
  intro x
  obtain ⟨l, i⟩ := x
  induction l using Fin.lastCases with
  | last => exact hlast i
  | cast l => exact hrest l i

def genOp1 (T U : Module.End k V) (P : k[X][X]) (e a b c : ℕ) : Module.End k V :=
  ev2 T U P ^ e * T ^ a * U ^ b * ev2 T U P ^ c - T ^ a * U ^ b * ev2 T U P ^ (c + e)

def genOp2 (T U : Module.End k V) (P : k[X][X]) (a b c : ℕ) : Module.End k V :=
  U * T ^ a * U ^ b * ev2 T U P ^ c - T ^ a * U ^ (b + 1) * ev2 T U P ^ c

def genOp (T U : Module.End k V) (P : k[X][X]) (J L : ℕ) :
    (Fin J × Fin L × Fin P.natDegree × Fin J) ⊕ (Fin L × Fin P.natDegree × Fin J) →
      Module.End k V :=
  Sum.elim (fun x => genOp1 T U P x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun y => genOp2 T U P y.1 y.2.1 y.2.2)

def genSubspace (T U : Module.End k V) (P : k[X][X]) (J L j : ℕ) : Submodule k V :=
  LinearMap.ker (ev2 T U P ^ j) ⊓ ⨅ i, LinearMap.ker (genOp T U P J L i)

variable {T U : Module.End k V} {P : k[X][X]} {J L j : ℕ}

theorem genSubspace_le_ker : genSubspace T U P J L j ≤ LinearMap.ker (ev2 T U P ^ j) :=
  inf_le_left

theorem genSubspace_le_iInf : genSubspace T U P J L j ≤ ⨅ i, LinearMap.ker (genOp T U P J L i) :=
  inf_le_right

theorem gen_ev2_pow_eq_zero {v : V} (hv : v ∈ genSubspace T U P J L j) {c : ℕ} (hc : j ≤ c) :
    (ev2 T U P ^ c) v = 0 := by
  have h := LinearMap.mem_ker.1 (genSubspace_le_ker hv)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [add_comm, pow_add, mul_apply_eq_comp, h, map_zero]

theorem gen_ev2_pow_shift {v : V} (hv : v ∈ genSubspace T U P J L j) {e a b c : ℕ} (he : e < J)
    (ha : a < L) (hb : b < P.natDegree) (hc : c < J) :
    (ev2 T U P ^ e) ((T ^ a) ((U ^ b) ((ev2 T U P ^ c) v))) =
      (T ^ a) ((U ^ b) ((ev2 T U P ^ (c + e)) v)) := by
  have h := (Submodule.mem_iInf _).1 (genSubspace_le_iInf hv)
    (Sum.inl (⟨e, he⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩))
  rw [LinearMap.mem_ker] at h
  simp only [genOp, Sum.elim_inl, genOp1, LinearMap.sub_apply, mul_apply_eq_comp,
    sub_eq_zero] at h
  exact h

theorem gen_u_shift {v : V} (hv : v ∈ genSubspace T U P J L j) {a b c : ℕ} (ha : a < L)
    (hb : b < P.natDegree) (hc : c < J) :
    U ((T ^ a) ((U ^ b) ((ev2 T U P ^ c) v))) = (T ^ a) ((U ^ (b + 1)) ((ev2 T U P ^ c) v)) := by
  have h := (Submodule.mem_iInf _).1 (genSubspace_le_iInf hv)
    (Sum.inr (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩))
  rw [LinearMap.mem_ker] at h
  simp only [genOp, Sum.elim_inr, genOp2, LinearMap.sub_apply, mul_apply_eq_comp,
    sub_eq_zero] at h
  exact h

variable (T U P)

theorem rk_genOp1_le [FiniteDimensional k V] (e a b c : ℕ) :
    rk (genOp1 T U P e a b c) ≤
      e * (a * rk (comm (ev2 T U P) T) + b * rk (comm (ev2 T U P) U)) := by
  have heq : genOp1 T U P e a b c = comm (ev2 T U P ^ e) (T ^ a * U ^ b) * ev2 T U P ^ c := by
    simp only [genOp1, comm, sub_mul, mul_assoc, ← pow_add, add_comm c e]
  rw [heq]
  refine (rk_mul_le_left _ _).trans ((rk_comm_pow_left_le _ _ e).trans (Nat.mul_le_mul_left _ ?_))
  exact (rk_comm_mul_le _ _ _).trans (Nat.add_le_add (rk_comm_pow_le _ _ a) (rk_comm_pow_le _ _ b))

theorem rk_genOp2_le [FiniteDimensional k V] (a b c : ℕ) :
    rk (genOp2 T U P a b c) ≤ a * rk (comm T U) := by
  have heq : genOp2 T U P a b c = comm U (T ^ a) * (U ^ b * ev2 T U P ^ c) := by
    simp only [genOp2, comm, sub_mul, mul_assoc, pow_succ']
  rw [heq]
  refine (rk_mul_le_left _ _).trans ?_
  rw [rk_comm_symm]
  exact rk_comm_pow_left_le T U a

def genBound (J L d N : ℕ) : ℕ :=
  J * (L * (d * J)) * (J * (L * ((N + 1) * N) + d * ((N + 1) * ((N + 1) * (N + 1))))) +
    L * (d * J) * L

theorem finrank_genSubspace_ge [FiniteDimensional k V] {N : ℕ} (hN : BoxLE N P) (J L j : ℕ) :
    finrank k (LinearMap.ker (ev2 T U P ^ j)) ≤
      finrank k (genSubspace T U P J L j) + genBound J L P.natDegree N * rk (comm T U) := by
  have h := finrank_le_inf_iInf_ker_add (LinearMap.ker (ev2 T U P ^ j)) (genOp T U P J L)
  have hP1 := rk_comm_ev2_left_le T U hN
  have hP2 := rk_comm_ev2_right_le T U hN
  have t1 : ∀ x : Fin J × Fin L × Fin P.natDegree × Fin J, rk (genOp T U P J L (Sum.inl x)) ≤
      J * (L * ((N + 1) * N) + P.natDegree * ((N + 1) * ((N + 1) * (N + 1)))) *
        rk (comm T U) := by
    intro x
    refine (rk_genOp1_le T U P x.1 x.2.1 x.2.2.1 x.2.2.2).trans ?_
    calc (x.1 : ℕ) * ((x.2.1 : ℕ) * rk (comm (ev2 T U P) T) +
          (x.2.2.1 : ℕ) * rk (comm (ev2 T U P) U)) ≤
        J * (L * ((N + 1) * (N * rk (comm T U))) +
          P.natDegree * ((N + 1) * ((N + 1) * ((N + 1) * rk (comm T U))))) :=
          Nat.mul_le_mul x.1.isLt.le (Nat.add_le_add (Nat.mul_le_mul x.2.1.isLt.le hP1)
            (Nat.mul_le_mul x.2.2.1.isLt.le hP2))
      _ = _ := by ring
  have t2 : ∀ y : Fin L × Fin P.natDegree × Fin J, rk (genOp T U P J L (Sum.inr y)) ≤
      L * rk (comm T U) := fun y =>
    (rk_genOp2_le T U P y.1 y.2.1 y.2.2).trans (Nat.mul_le_mul_right _ y.1.isLt.le)
  have s1 := sum_le_of_le Finset.univ (fun x => rk (genOp T U P J L (Sum.inl x))) _
    fun x _ => t1 x
  have s2 := sum_le_of_le Finset.univ (fun y => rk (genOp T U P J L (Sum.inr y))) _
    fun y _ => t2 y
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at s1 s2
  have hsum : ∑ i, rk (genOp T U P J L i) ≤ genBound J L P.natDegree N * rk (comm T U) := by
    rw [Fintype.sum_sum_type]
    calc _ ≤ J * (L * (P.natDegree * J)) * (J * (L * ((N + 1) * N) + P.natDegree *
          ((N + 1) * ((N + 1) * (N + 1)))) * rk (comm T U)) +
          L * (P.natDegree * J) * (L * rk (comm T U)) := Nat.add_le_add s1 s2
      _ = _ := by unfold genBound; ring
  exact h.trans (Nat.add_le_add_left hsum _)

variable {T U P}

theorem rank_bound_layer [FiniteDimensional k V] {N : ℕ} (hN : BoxLE N P) (J L j : ℕ)
    (hj : 1 ≤ j) (κ : ℕ) (hd : 0 < P.natDegree) (hL : 0 < L)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree → (∀ b, (f.coeff b).natDegree < L) →
      finrank k ↥(LinearMap.ker (ev2 T U f) ⊓ LinearMap.ker (ev2 T U P)) ≤ κ)
    (c : Fin L × Fin P.natDegree → k) (hc : c ≠ 0) :
    finrank k (layer (ev2 T U P) j) - genBound J L P.natDegree N * rk (comm T U) - κ ≤
      rk (∑ x, c x • ((T ^ (x.1 : ℕ) * U ^ (x.2 : ℕ) * ev2 T U P ^ (j - 1)) ∘ₗ
        (genSubspace T U P J L j).subtype)) := by
  have e0 : ev2 T U (boxPoly c) * ev2 T U P ^ (j - 1) =
      ∑ x, c x • (T ^ (x.1 : ℕ) * U ^ (x.2 : ℕ) * ev2 T U P ^ (j - 1)) := by
    rw [ev2_boxPoly, Finset.sum_mul]
    simp only [smul_mul_assoc]
  have e1 : ∑ x, c x • ((T ^ (x.1 : ℕ) * U ^ (x.2 : ℕ) * ev2 T U P ^ (j - 1)) ∘ₗ
      (genSubspace T U P J L j).subtype) =
      (ev2 T U (boxPoly c) * ev2 T U P ^ (j - 1)) ∘ₗ (genSubspace T U P J L j).subtype := by
    rw [e0]
    exact LinearMap.ext fun w => by simp
  rw [e1]
  have h2 : rk ((ev2 T U (boxPoly c) * ev2 T U P ^ (j - 1)) ∘ₗ (genSubspace T U P J L j).subtype) =
      finrank k ↥(((genSubspace T U P J L j).map (ev2 T U P ^ (j - 1))).map
        (ev2 T U (boxPoly c))) := by
    unfold rk
    rw [LinearMap.range_comp, Submodule.range_subtype, Module.End.mul_eq_comp,
      Submodule.map_comp]
  rw [h2]
  have h3 := finrank_map_add_finrank_inf_ker (ev2 T U (boxPoly c))
    ((genSubspace T U P J L j).map (ev2 T U P ^ (j - 1)))
  have hlay : (genSubspace T U P J L j).map (ev2 T U P ^ (j - 1)) ≤ LinearMap.ker (ev2 T U P) :=
    (Submodule.map_mono genSubspace_le_ker).trans (layer_le_ker _ hj)
  have h4 : finrank k ↥(LinearMap.ker (ev2 T U (boxPoly c)) ⊓
      (genSubspace T U P J L j).map (ev2 T U P ^ (j - 1))) ≤ κ :=
    (Submodule.finrank_mono (inf_le_inf_left _ hlay)).trans
      (hK _ (boxPoly_ne_zero hc) ((natDegree_boxPoly_le c).trans_lt (by omega))
        fun b => (natDegree_coeff_boxPoly_le c b).trans_lt (by omega))
  have h5 := finrank_map_le_map_add (ev2 T U P ^ (j - 1))
    (genSubspace_le_ker : genSubspace T U P J L j ≤ LinearMap.ker (ev2 T U P ^ j))
  have h6 := finrank_genSubspace_ge T U P hN J L j
  have h7 : layer (ev2 T U P) j = (LinearMap.ker (ev2 T U P ^ j)).map (ev2 T U P ^ (j - 1)) :=
    rfl
  rw [← h7] at h5
  omega

def TopIndep (T U : Module.End k V) (P : k[X][X]) (L s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ) : Prop :=
  LinearIndependent k fun x : Fin s × (Fin L × Fin P.natDegree) =>
    (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) * ev2 T U P ^ (lay x.1 - 1)) (v x.1)

theorem topIndep_extend (s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ) (htop : TopIndep T U P L s v lay)
    (j : ℕ) (u : V)
    (hu : LinearIndependent k fun i : Fin L × Fin P.natDegree =>
      (Submodule.span k (Set.range fun x : Fin s × (Fin L × Fin P.natDegree) =>
        (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) * ev2 T U P ^ (lay x.1 - 1)) (v x.1))).mkQ
        ((T ^ (i.1 : ℕ) * U ^ (i.2 : ℕ) * ev2 T U P ^ (j - 1)) u)) :
    TopIndep T U P L (s + 1) (Function.update v s u) (Function.update lay s j) := by
  have e1 : (fun x : Fin s × (Fin L × Fin P.natDegree) =>
      (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) *
        ev2 T U P ^ (Function.update lay s j (x.1.castSucc : ℕ) - 1))
          (Function.update v s u (x.1.castSucc : ℕ))) =
      fun x => (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) * ev2 T U P ^ (lay x.1 - 1)) (v x.1) := by
    funext x
    have hx : ((x.1.castSucc : Fin (s + 1)) : ℕ) ≠ s := by
      simp only [Fin.val_castSucc]; exact x.1.isLt.ne
    rw [Function.update_of_ne hx, Function.update_of_ne hx, Fin.val_castSucc]
  refine linearIndependent_of_castSucc _ ?_ ?_
  · show LinearIndependent k fun x : Fin s × (Fin L × Fin P.natDegree) =>
      (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) *
        ev2 T U P ^ (Function.update lay s j (x.1.castSucc : ℕ) - 1))
          (Function.update v s u (x.1.castSucc : ℕ))
    rw [e1]
    exact htop
  · show LinearIndependent k fun i : Fin L × Fin P.natDegree =>
      (Submodule.span k (Set.range fun x : Fin s × (Fin L × Fin P.natDegree) =>
        (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) *
          ev2 T U P ^ (Function.update lay s j (x.1.castSucc : ℕ) - 1))
            (Function.update v s u (x.1.castSucc : ℕ)))).mkQ
        ((T ^ (i.1 : ℕ) * U ^ (i.2 : ℕ) *
          ev2 T U P ^ (Function.update lay s j (Fin.last s : ℕ) - 1))
            (Function.update v s u (Fin.last s : ℕ)))
    rw [e1, Fin.val_last, Function.update_self, Function.update_self]
    exact hu

def GenExt (T U : Module.End k V) (P : k[X][X]) (J L j s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ)
    (t : ℕ) : Prop :=
  ∃ (v' : ℕ → V) (lay' : ℕ → ℕ), (∀ l < s, v' l = v l ∧ lay' l = lay l) ∧
    (∀ l, s ≤ l → l < s + t → lay' l = j ∧ v' l ∈ genSubspace T U P J L j) ∧
    TopIndep T U P L (s + t) v' lay'

theorem exists_gen_extension [FiniteDimensional k V] (J L j : ℕ) (hLd : 0 < L * P.natDegree)
    (s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ) (htop : TopIndep T U P L s v lay) (R : ℕ)
    (hR : ∀ c : Fin L × Fin P.natDegree → k, c ≠ 0 → R ≤
      rk (∑ x, c x • ((T ^ (x.1 : ℕ) * U ^ (x.2 : ℕ) * ev2 T U P ^ (j - 1)) ∘ₗ
        (genSubspace T U P J L j).subtype))) :
    ∃ (s' : ℕ) (v' : ℕ → V) (lay' : ℕ → ℕ), s ≤ s' ∧ (∀ l < s, v' l = v l ∧ lay' l = lay l) ∧
      (∀ l, s ≤ l → l < s' → lay' l = j ∧ v' l ∈ genSubspace T U P J L j) ∧
      TopIndep T U P L s' v' lay' ∧ R < s' * (L * P.natDegree) + L * P.natDegree := by
  classical
  have hP0 : GenExt T U P J L j s v lay 0 :=
    ⟨v, lay, fun l _ => ⟨rfl, rfl⟩, fun l h1 h2 => absurd h2 (by omega), htop⟩
  have hbound : ∀ t, GenExt T U P J L j s v lay t → t ≤ finrank k V := by
    rintro t ⟨v', lay', -, -, hind⟩
    have := LinearIndependent.fintype_card_le_finrank hind
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    have := Nat.le_mul_of_pos_right (s + t) hLd
    omega
  set t₀ := Nat.findGreatest (GenExt T U P J L j s v lay) (finrank k V) with ht₀
  obtain ⟨v', lay', hagree, hnew, hind⟩ : GenExt T U P J L j s v lay t₀ :=
    Nat.findGreatest_spec (Nat.zero_le (finrank k V)) hP0
  refine ⟨s + t₀, v', lay', Nat.le_add_right _ _, hagree, hnew, hind, ?_⟩
  by_contra hlt
  have hlt' := not_lt.1 hlt
  have hW := finrank_span_eq_card hind
  simp only [Fintype.card_prod, Fintype.card_fin] at hW
  let e := Fintype.equivFin (Fin L × Fin P.natDegree)
  obtain ⟨u, hu⟩ := exists_gen (fun i => (T ^ ((e.symm i).1 : ℕ) * U ^ ((e.symm i).2 : ℕ) *
      ev2 T U P ^ (j - 1)) ∘ₗ (genSubspace T U P J L j).subtype)
    (Submodule.span k (Set.range fun x : Fin (s + t₀) × (Fin L × Fin P.natDegree) =>
        (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) * ev2 T U P ^ (lay' x.1 - 1)) (v' x.1))) fun c hc => by
      have hc' : (fun i => c (e i)) ≠ 0 := by
        intro h0
        apply hc
        funext i
        simpa using congrFun h0 (e.symm i)
      have h1 := hR _ hc'
      have h2 : ∑ i, c (e i) • ((T ^ (i.1 : ℕ) * U ^ (i.2 : ℕ) * ev2 T U P ^ (j - 1)) ∘ₗ
          (genSubspace T U P J L j).subtype) = ∑ i, c i • ((T ^ ((e.symm i).1 : ℕ) *
            U ^ ((e.symm i).2 : ℕ) * ev2 T U P ^ (j - 1)) ∘ₗ
              (genSubspace T U P J L j).subtype) := by
        rw [← e.sum_comp (fun i => c i • ((T ^ ((e.symm i).1 : ℕ) * U ^ ((e.symm i).2 : ℕ) *
          ev2 T U P ^ (j - 1)) ∘ₗ (genSubspace T U P J L j).subtype))]
        simp
      rw [h2] at h1
      rw [hW]
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
  have hu' : LinearIndependent k fun i : Fin L × Fin P.natDegree =>
      (Submodule.span k (Set.range fun x : Fin (s + t₀) × (Fin L × Fin P.natDegree) =>
          (T ^ (x.2.1 : ℕ) * U ^ (x.2.2 : ℕ) * ev2 T U P ^ (lay' x.1 - 1)) (v' x.1))).mkQ
        ((T ^ (i.1 : ℕ) * U ^ (i.2 : ℕ) * ev2 T U P ^ (j - 1)) (u : V)) := by
    have := hu.comp e e.injective
    simpa [Function.comp_def] using this
  have hP1 : GenExt T U P J L j s v lay (t₀ + 1) := by
    refine ⟨Function.update v' (s + t₀) (u : V), Function.update lay' (s + t₀) j, ?_, ?_,
      topIndep_extend (s + t₀) v' lay' hind j (u : V) hu'⟩
    · intro l hl
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hagree l hl
    · intro l hl1 hl2
      by_cases hls : l = s + t₀
      · subst hls
        rw [Function.update_self, Function.update_self]
        exact ⟨rfl, u.2⟩
      · rw [Function.update_of_ne hls, Function.update_of_ne hls]
        exact hnew l hl1 (by omega)
  have := Nat.le_findGreatest (hbound _ hP1) hP1
  omega

theorem exists_genFamily [FiniteDimensional k V] {N : ℕ} (hN : BoxLE N P) (J L : ℕ)
    (hd : 0 < P.natDegree) (hL : 0 < L) (κ : ℕ)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree → (∀ b, (f.coeff b).natDegree < L) →
      finrank k ↥(LinearMap.ker (ev2 T U f) ⊓ LinearMap.ker (ev2 T U P)) ≤ κ) :
    ∃ (s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ), (∀ l < s, 1 ≤ lay l ∧ lay l ≤ J) ∧
      (∀ l < s, v l ∈ genSubspace T U P J L (lay l)) ∧ TopIndep T U P L s v lay ∧
      ∀ j, 1 ≤ j → j ≤ J → finrank k (layer (ev2 T U P) j) ≤
        L * P.natDegree * ((Finset.range s).filter fun l => j ≤ lay l).card +
          genBound J L P.natDegree N * rk (comm T U) + κ + L * P.natDegree := by
  classical
  have hLd : 0 < L * P.natDegree := Nat.mul_pos hL hd
  have hgens : ∀ t, t ≤ J → ∃ (s : ℕ) (v : ℕ → V) (lay : ℕ → ℕ),
      (∀ l < s, J - t < lay l ∧ lay l ≤ J) ∧ (∀ l < s, v l ∈ genSubspace T U P J L (lay l)) ∧
      TopIndep T U P L s v lay ∧ ∀ j, J - t < j → j ≤ J → finrank k (layer (ev2 T U P) j) ≤
        L * P.natDegree * ((Finset.range s).filter fun l => j ≤ lay l).card +
          genBound J L P.natDegree N * rk (comm T U) + κ + L * P.natDegree := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, fun _ => 0, fun _ => 0, fun l hl => absurd hl (Nat.not_lt_zero _),
        fun l hl => absurd hl (Nat.not_lt_zero _), linearIndependent_empty_type,
        fun j hj1 hj2 => absurd hj2 (by omega)⟩
    | succ t ih =>
      intro ht
      obtain ⟨s, v, lay, hlay, hgood, htop, hcount⟩ := ih (by omega)
      obtain ⟨s', v', lay', hss, hagree, hnew, htop', hR⟩ :=
        exists_gen_extension J L (J - t) hLd s v lay htop _
          (rank_bound_layer hN J L (J - t) (by omega) κ hd hL hK)
      refine ⟨s', v', lay', fun l hl => ?_, fun l hl => ?_, htop', fun j hj1 hj2 => ?_⟩
      · by_cases hls : l < s
        · rw [(hagree l hls).2]
          have := hlay l hls
          omega
        · rw [(hnew l (by omega) hl).1]
          omega
      · by_cases hls : l < s
        · rw [(hagree l hls).1, (hagree l hls).2]
          exact hgood l hls
        · rw [(hnew l (by omega) hl).1]
          exact (hnew l (by omega) hl).2
      · by_cases hjt : J - t < j
        · refine (hcount j hjt hj2).trans ?_
          have hsub : (Finset.range s).filter (fun l => j ≤ lay l) ⊆
              (Finset.range s').filter (fun l => j ≤ lay' l) := by
            intro l hl
            rw [Finset.mem_filter, Finset.mem_range] at hl ⊢
            rw [(hagree l hl.1).2]
            exact ⟨by omega, hl.2⟩
          have := Nat.mul_le_mul_left (L * P.natDegree) (Finset.card_le_card hsub)
          omega
        · have hjeq : j = J - t := by omega
          subst hjeq
          have hall : (Finset.range s').filter (fun l => J - t ≤ lay' l) = Finset.range s' := by
            refine Finset.filter_true_of_mem fun l hl => ?_
            rw [Finset.mem_range] at hl
            by_cases hls : l < s
            · rw [(hagree l hls).2]
              have := hlay l hls
              omega
            · rw [(hnew l (by omega) hl).1]
          rw [hall, Finset.card_range]
          have := mul_comm s' (L * P.natDegree)
          omega
  obtain ⟨s, v, lay, hlay, hgood, htop, hcount⟩ := hgens J le_rfl
  refine ⟨s, v, lay, fun l hl => ⟨by have := (hlay l hl).1; omega, (hlay l hl).2⟩, hgood, htop,
    fun j hj1 hj2 => hcount j (by omega) hj2⟩

end Finite

end

end B0038
