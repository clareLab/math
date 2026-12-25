module

public import B0038.Algebra.AdjoinRootPow
public import B0038.Linear.Fitting
public import B0038.Linear.Generators
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

section General

variable {A : Type*} [CommRing A]

theorem eval₂_mul_eq_sum (ψ : A →+* Module.End k V) (G : Module.End k V) {f g : A[X]} {n : ℕ}
    (hf : f.natDegree < n) (hg : g.natDegree < n) :
    (f * g).eval₂ ψ G = ∑ b ∈ Finset.range n, ∑ b' ∈ Finset.range n,
      ψ (f.coeff b) * ψ (g.coeff b') * G ^ (b + b') := by
  conv_lhs => rw [f.as_sum_range' n hf, g.as_sum_range' n hg]
  rw [Finset.sum_mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [monomial_mul_monomial, eval₂_monomial, map_mul]

theorem eval₂_mul_sub_eq (ψ : A →+* Module.End k V) (G : Module.End k V) {f g : A[X]} {n : ℕ}
    (hf : f.natDegree < n) (hg : g.natDegree < n) :
    f.eval₂ ψ G * g.eval₂ ψ G - (f * g).eval₂ ψ G = ∑ b ∈ Finset.range n,
      ∑ b' ∈ Finset.range n, ψ (f.coeff b) * comm (G ^ b) (ψ (g.coeff b')) * G ^ b' := by
  rw [eval₂_mul_eq_sum ψ G hf hg, eval₂_eq_sum_range' ψ hf, eval₂_eq_sum_range' ψ hg,
    Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [comm, pow_add, mul_sub, sub_mul]
  simp only [mul_assoc]

theorem rk_eval₂_mul_sub_le [FiniteDimensional k V] (ψ : A →+* Module.End k V)
    (G : Module.End k V) {f g : A[X]} {n B : ℕ} (hf : f.natDegree < n) (hg : g.natDegree < n)
    (hB : ∀ s, rk (comm (ψ s) G) ≤ B) :
    rk (f.eval₂ ψ G * g.eval₂ ψ G - (f * g).eval₂ ψ G) ≤ n * (n * (n * B)) := by
  rw [eval₂_mul_sub_eq ψ G hf hg]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (n * (n * B)) fun b hb => ?_).trans
    (by simp))
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (n * B) fun b' _ => ?_).trans (by simp))
  refine (rk_mul_le_left _ _).trans ((rk_mul_le_right _ _).trans ?_)
  rw [rk_comm_symm]
  refine (rk_comm_pow_le _ _ _).trans (Nat.mul_le_mul (Finset.mem_range.1 hb).le (hB _))

theorem rk_eval₂_pow_sub_le [FiniteDimensional k V] (ψ : A →+* Module.End k V)
    (G : Module.End k V) {f : A[X]} {m B : ℕ} (hf : f.natDegree ≤ m)
    (hB : ∀ s, rk (comm (ψ s) G) ≤ B) (J : ℕ) :
    rk ((f ^ J).eval₂ ψ G - (f.eval₂ ψ G) ^ J) ≤ J * ((J * m + 1) ^ 3 * B) := by
  induction J with
  | zero => simp
  | succ J ih =>
    set n := (J + 1) * m + 1
    have h1 : (f ^ J).natDegree < n := by
      have := natDegree_pow_le (p := f) (n := J)
      have : J * f.natDegree ≤ J * m := Nat.mul_le_mul_left _ hf
      have : J * m ≤ (J + 1) * m := Nat.mul_le_mul_right _ (Nat.le_succ J)
      omega
    have h2 : f.natDegree < n := by
      have : m ≤ (J + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos J)
      omega
    have e : (f ^ (J + 1)).eval₂ ψ G - (f.eval₂ ψ G) ^ (J + 1) =
        -((f ^ J).eval₂ ψ G * f.eval₂ ψ G - (f ^ J * f).eval₂ ψ G) +
          ((f ^ J).eval₂ ψ G - (f.eval₂ ψ G) ^ J) * f.eval₂ ψ G := by
      rw [pow_succ, pow_succ, sub_mul]
      abel
    rw [e]
    have hmono : (J * m + 1) ^ 3 ≤ n ^ 3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ J)) 1) 3
    calc _ ≤ rk ((f ^ J).eval₂ ψ G * f.eval₂ ψ G - (f ^ J * f).eval₂ ψ G) +
          rk (((f ^ J).eval₂ ψ G - (f.eval₂ ψ G) ^ J) * f.eval₂ ψ G) :=
          (rk_add_le _ _).trans (le_of_eq (by rw [rk_neg]))
      _ ≤ n * (n * (n * B)) + J * ((J * m + 1) ^ 3 * B) :=
          add_le_add (rk_eval₂_mul_sub_le ψ G h1 h2 hB) ((rk_mul_le_left _ _).trans ih)
      _ ≤ (J + 1) * (n ^ 3 * B) := by
          have : J * ((J * m + 1) ^ 3 * B) ≤ J * (n ^ 3 * B) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmono)
          nlinarith

end General

section Lift

def aevalLift (T : Module.End k V) (q : k[X]) (hT : aeval T q = 0) :
    AdjoinRoot q →ₐ[k] Module.End k V :=
  Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval T) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hT, mul_zero]

theorem aevalLift_mk (T : Module.End k V) (q : k[X]) (hT : aeval T q = 0) (p : k[X]) :
    aevalLift T q hT (AdjoinRoot.mk q p) = aeval T p := rfl

theorem aevalLift_root (T : Module.End k V) (q : k[X]) (hT : aeval T q = 0) :
    aevalLift T q hT (AdjoinRoot.root q) = T := by
  rw [← AdjoinRoot.mk_X, aevalLift_mk, aeval_X]

theorem rk_comm_aevalLift_le [FiniteDimensional k V] (T U : Module.End k V) (q : k[X])
    (hq : q.Monic) (hq0 : 0 < q.natDegree) (hT : aeval T q = 0) (s : AdjoinRoot q) :
    rk (comm (aevalLift T q hT s) U) ≤ q.natDegree * (q.natDegree * rk (comm T U)) := by
  have hq1 : q ≠ 1 := by
    rintro rfl
    simp at hq0
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have h1 : AdjoinRoot.mk q (p %ₘ q) = AdjoinRoot.mk q p := by
    rw [← AdjoinRoot.modByMonicHom_mk hq]
    exact AdjoinRoot.mk_leftInverse hq _
  rw [← h1, aevalLift_mk]
  exact rk_comm_aeval_le T U _ (natDegree_modByMonic_lt _ hq hq1)

end Lift

theorem finrank_le_iInf_ker_add [FiniteDimensional k V] {ι : Type*} (s : Finset ι)
    (f : ι → Module.End k V) :
    finrank k V ≤ finrank k ↥(⨅ i ∈ s, LinearMap.ker (f i)) + ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (f i)) = ⊤ by simp, finrank_top,
      Finset.sum_empty, add_zero]
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    have h1 := finrank_le_inf_add (⨅ i ∈ s, LinearMap.ker (f i)) (LinearMap.ker (f a))
    rw [inf_comm] at h1
    have h2 := rk_add_finrank_ker (f a)
    have h3 := Submodule.finrank_le (LinearMap.ker (f a))
    omega

abbrev FinAlg (g : k[X]) (h : ℕ) (P : k[X][X]) (J : ℕ) : Type u :=
  AdjoinRoot ((P.map (AdjoinRoot.mk (g ^ h))) ^ J)

theorem finite_finAlg (g : k[X]) (hg : g.Monic) (h : ℕ) (P : k[X][X]) (hP : P.Monic) (J : ℕ) :
    Module.Finite k (FinAlg g h P J) := by
  have : Module.Finite k (AdjoinRoot (g ^ h)) := (hg.pow h).finite_adjoinRoot
  have : Module.Finite (AdjoinRoot (g ^ h)) (FinAlg g h P J) :=
    ((hP.map (AdjoinRoot.mk (g ^ h))).pow J).finite_adjoinRoot
  exact Module.Finite.trans (AdjoinRoot (g ^ h)) _

theorem finrank_finAlg (g : k[X]) (hg : g.Monic) (hg1 : 0 < g.natDegree) (h : ℕ) (hh : 1 ≤ h)
    (P : k[X][X]) (hP : P.Monic) (J : ℕ) :
    finrank k (FinAlg g h P J) = g.natDegree * h * (P.natDegree * J) := by
  have hgh : (g ^ h).Monic := hg.pow h
  have hdeg : (g ^ h).natDegree = g.natDegree * h := by rw [hg.natDegree_pow, mul_comm]
  have := nontrivial_adjoinRoot (g ^ h) hgh (by rw [hdeg]; positivity)
  have hPm : (P.map (AdjoinRoot.mk (g ^ h))).Monic := hP.map _
  have hQ : ((P.map (AdjoinRoot.mk (g ^ h))) ^ J).Monic := hPm.pow J
  have hQdeg : ((P.map (AdjoinRoot.mk (g ^ h))) ^ J).natDegree = P.natDegree * J := by
    rw [hPm.natDegree_pow, hP.natDegree_map, mul_comm]
  have : Module.Free (AdjoinRoot (g ^ h)) (FinAlg g h P J) := hQ.free_adjoinRoot
  rw [← Module.finrank_mul_finrank k (AdjoinRoot (g ^ h)) (FinAlg g h P J),
    (AdjoinRoot.powerBasis' hgh).finrank, (AdjoinRoot.powerBasis' hQ).finrank,
    AdjoinRoot.powerBasis'_dim, AdjoinRoot.powerBasis'_dim, hdeg, hQdeg]

def finAlgBound (Nt Nu J : ℕ) : ℕ := (2 * (2 * Nu) ^ 3 + J * (Nu + 1) ^ 3) * (Nt * Nt)

theorem exists_invariant_rep [FiniteDimensional k V] (T U : Module.End k V) (g : k[X])
    (hg : g.Monic) (hg1 : 0 < g.natDegree) (h J : ℕ) (hh : 1 ≤ h) (P : k[X][X]) (hP : P.Monic)
    (hJ : 2 ≤ P.natDegree * J) (hT : aeval T (g ^ h) = 0) :
    ∃ (W : Submodule k V) (ρ : FinAlg g h P J →ₐ[k] Module.End k W),
      finrank k V ≤ finrank k W + finrank k (FinAlg g h P J) ^ 2 *
        (finAlgBound (g.natDegree * h) (P.natDegree * J) J * rk (comm T U) + rk (ev2 T U P ^ J)) ∧
      (∀ w : W, (ρ (algebraMap _ _ (AdjoinRoot.root (g ^ h))) w : V) = T w) ∧
      (∀ w : W, (ρ (AdjoinRoot.root _) w : V) = U w) := by
  classical
  set S := AdjoinRoot (g ^ h)
  have hgh : (g ^ h).Monic := hg.pow h
  have hNt : (g ^ h).natDegree = g.natDegree * h := by rw [hg.natDegree_pow, mul_comm]
  have hNt0 : 0 < (g ^ h).natDegree := by rw [hNt]; positivity
  have : Nontrivial S := nontrivial_adjoinRoot (g ^ h) hgh hNt0
  set ψ : S →ₐ[k] Module.End k V := aevalLift T (g ^ h) hT
  set Pm := P.map (AdjoinRoot.mk (g ^ h)) with hPmeq
  have hPm : Pm.Monic := hP.map _
  have hPmdeg : Pm.natDegree = P.natDegree := hP.natDegree_map _
  have hQ : (Pm ^ J).Monic := hPm.pow J
  have hQdeg : (Pm ^ J).natDegree = P.natDegree * J := by
    rw [hPm.natDegree_pow, hPmdeg, mul_comm]
  set R := FinAlg g h P J
  have : Module.Finite k R := finite_finAlg g hg h P hP J
  set Nt := g.natDegree * h
  set Nu := P.natDegree * J
  set r := rk (comm T U)
  have hB : ∀ s : S, rk (comm ((ψ : S →+* Module.End k V) s) U) ≤ Nt * (Nt * r) := by
    intro s
    have := rk_comm_aevalLift_le T U (g ^ h) hgh hNt0 hT s
    rw [hNt] at this
    exact this
  let evL : S[X] →ₗ[k] Module.End k V :=
    { toFun := fun f => f.eval₂ (ψ : S →+* Module.End k V) U
      map_add' := fun f f' => eval₂_add _ _
      map_smul' := fun c f => by
        have hn : (c • f).natDegree < f.natDegree + 1 := Nat.lt_succ_of_le (natDegree_smul_le c f)
        rw [RingHom.id_apply, eval₂_eq_sum_range' _ hn, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (c • f).coeff i = c • f.coeff i from rfl, ← smul_mul_assoc]
        congr 1
        exact map_smul ψ c (f.coeff i) }
  have hevL : ∀ f, evL f = f.eval₂ (ψ : S →+* Module.End k V) U := fun f => rfl
  let Ψ : R →ₗ[k] Module.End k V := evL ∘ₗ (AdjoinRoot.modByMonicHom hQ).restrictScalars k
  have hΨ : ∀ x, Ψ x = (AdjoinRoot.modByMonicHom hQ x).eval₂ (ψ : S →+* Module.End k V) U :=
    fun x => rfl
  have hmodlt : ∀ x : R, (AdjoinRoot.modByMonicHom hQ x).natDegree < Nu := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk, ← hQdeg]
    exact natDegree_modByMonic_lt _ hQ (by
      intro h1
      have := congrArg natDegree h1
      rw [hQdeg, natDegree_one] at this
      omega)
  have hevP : Pm.eval₂ (ψ : S →+* Module.End k V) U = ev2 T U P := by
    rw [hPmeq, eval₂_map]
    rfl
  have hδ : ∀ x y : R, rk (Ψ x * Ψ y - Ψ (x * y)) ≤
      finAlgBound Nt Nu J * r + rk (ev2 T U P ^ J) := by
    intro x y
    have hfx := hmodlt x
    have hfy := hmodlt y
    set f := AdjoinRoot.modByMonicHom hQ x
    set f' := AdjoinRoot.modByMonicHom hQ y
    have hx : AdjoinRoot.mk _ f = x := AdjoinRoot.mk_leftInverse hQ x
    have hy : AdjoinRoot.mk _ f' = y := AdjoinRoot.mk_leftInverse hQ y
    have hxy : Ψ (x * y) = ((f * f') %ₘ (Pm ^ J)).eval₂ (ψ : S →+* Module.End k V) U := by
      rw [hΨ, ← hx, ← hy, ← map_mul, AdjoinRoot.modByMonicHom_mk]
    set q := (f * f') /ₘ (Pm ^ J)
    have hsplit : (f * f') %ₘ (Pm ^ J) + Pm ^ J * q = f * f' := modByMonic_add_div _ _
    have hn : 2 * Nu ≥ 1 := by omega
    have hf : f.natDegree < 2 * Nu := by omega
    have hf' : f'.natDegree < 2 * Nu := by omega
    have hQn : (Pm ^ J).natDegree < 2 * Nu := by rw [hQdeg]; omega
    have hqn : q.natDegree < 2 * Nu := by
      have h1 : q.natDegree = (f * f').natDegree - (Pm ^ J).natDegree :=
        natDegree_divByMonic _ hQ
      have h2 : (f * f').natDegree ≤ f.natDegree + f'.natDegree := natDegree_mul_le
      omega
    set ψ' : S →+* Module.End k V := (ψ : S →+* Module.End k V)
    have e0 : (f * f').eval₂ ψ' U =
        ((f * f') %ₘ (Pm ^ J)).eval₂ ψ' U + (Pm ^ J * q).eval₂ ψ' U := by
      rw [← eval₂_add, hsplit]
    have e1 : Ψ x * Ψ y - Ψ (x * y) =
        (f.eval₂ ψ' U * f'.eval₂ ψ' U - (f * f').eval₂ ψ' U) +
          (-((Pm ^ J).eval₂ ψ' U * q.eval₂ ψ' U - (Pm ^ J * q).eval₂ ψ' U) +
            ((Pm ^ J).eval₂ ψ' U - ev2 T U P ^ J) * q.eval₂ ψ' U +
            ev2 T U P ^ J * q.eval₂ ψ' U) := by
      rw [hΨ x, hΨ y, hxy, e0, sub_mul]
      abel
    rw [e1]
    have t1 := rk_eval₂_mul_sub_le ψ' U hf hf' hB
    have t2 := rk_eval₂_mul_sub_le ψ' U hQn hqn hB
    have t3 := rk_eval₂_pow_sub_le ψ' U (le_of_eq hPmdeg) hB J
    rw [hevP] at t3
    have t4 := rk_mul_le_left ((Pm ^ J).eval₂ ψ' U - ev2 T U P ^ J) (q.eval₂ ψ' U)
    have t5 := rk_mul_le_left (ev2 T U P ^ J) (q.eval₂ ψ' U)
    have t6 := rk_add_le (f.eval₂ ψ' U * f'.eval₂ ψ' U - (f * f').eval₂ ψ' U)
      (-((Pm ^ J).eval₂ ψ' U * q.eval₂ ψ' U - (Pm ^ J * q).eval₂ ψ' U) +
        ((Pm ^ J).eval₂ ψ' U - ev2 T U P ^ J) * q.eval₂ ψ' U + ev2 T U P ^ J * q.eval₂ ψ' U)
    have t7 := rk_add_le (-((Pm ^ J).eval₂ ψ' U * q.eval₂ ψ' U - (Pm ^ J * q).eval₂ ψ' U) +
        ((Pm ^ J).eval₂ ψ' U - ev2 T U P ^ J) * q.eval₂ ψ' U) (ev2 T U P ^ J * q.eval₂ ψ' U)
    have t8 := rk_add_le (-((Pm ^ J).eval₂ ψ' U * q.eval₂ ψ' U - (Pm ^ J * q).eval₂ ψ' U))
        (((Pm ^ J).eval₂ ψ' U - ev2 T U P ^ J) * q.eval₂ ψ' U)
    rw [rk_neg] at t8
    have hK : finAlgBound Nt Nu J * r = 2 * (2 * Nu * (2 * Nu * (2 * Nu * (Nt * (Nt * r))))) +
        J * ((J * P.natDegree + 1) ^ 3 * (Nt * (Nt * r))) := by
      have hJd : J * P.natDegree = Nu := by rw [mul_comm]
      rw [hJd, finAlgBound]
      ring
    rw [hK]
    omega
  set N := finrank k R
  let b := Module.finBasis k R
  let δ : Fin N × Fin N → Module.End k V := fun p => Ψ (b p.1) * Ψ (b p.2) - Ψ (b p.1 * b p.2)
  set W : Submodule k V := ⨅ p ∈ (Finset.univ : Finset (Fin N × Fin N)), LinearMap.ker (δ p)
    with hW
  have hcodim :
      finrank k V ≤ finrank k W + N ^ 2 * (finAlgBound Nt Nu J * r + rk (ev2 T U P ^ J)) := by
    have h1 := finrank_le_iInf_ker_add (Finset.univ : Finset (Fin N × Fin N)) δ
    have h2 := sum_le_of_le (Finset.univ : Finset (Fin N × Fin N)) (fun p => rk (δ p))
      (finAlgBound Nt Nu J * r + rk (ev2 T U P ^ J)) fun p _ => hδ _ _
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2
    rw [← hW] at h1
    rw [sq]
    omega
  have hall : ∀ w ∈ W, ∀ x y : R, Ψ x (Ψ y w) = Ψ (x * y) w := by
    intro w hw
    have hbasis : ∀ i j, Ψ (b i) (Ψ (b j) w) = Ψ (b i * b j) w := by
      intro i j
      simp only [hW, Submodule.mem_iInf, LinearMap.mem_ker] at hw
      have h1 := hw (i, j) (Finset.mem_univ _)
      simp only [δ, LinearMap.sub_apply, mul_apply_eq_comp, sub_eq_zero] at h1
      exact h1
    let D : R →ₗ[k] R →ₗ[k] V := LinearMap.mk₂ k (fun x y => Ψ x (Ψ y w) - Ψ (x * y) w)
      (fun x₁ x₂ y => by simp only [map_add, add_mul, LinearMap.add_apply]; abel)
      (fun c x y => by simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, smul_sub])
      (fun x y₁ y₂ => by simp only [map_add, mul_add, LinearMap.add_apply]; abel)
      (fun c x y => by simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, smul_sub])
    have hD : D = 0 := LinearMap.ext_basis b b fun i j => by
      simp only [D, LinearMap.mk₂_apply, LinearMap.zero_apply, hbasis, sub_self]
    intro x y
    have h1 := congrArg (fun F : R →ₗ[k] R →ₗ[k] V => F x y) hD
    simp only [D, LinearMap.mk₂_apply, LinearMap.zero_apply] at h1
    exact sub_eq_zero.1 h1
  have hinv : ∀ z : R, ∀ w ∈ W, Ψ z w ∈ W := by
    intro z w hw
    simp only [hW, Submodule.mem_iInf, LinearMap.mem_ker]
    intro p _
    simp only [δ, LinearMap.sub_apply, mul_apply_eq_comp, hall w hw, mul_assoc, sub_self]
  have hΨ1 : Ψ 1 = 1 := by
    rw [hΨ, ← map_one (AdjoinRoot.mk (Pm ^ J)), AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hQ).2 (by
        rw [degree_one, degree_eq_natDegree hQ.ne_zero, hQdeg]
        exact_mod_cast (show 0 < Nu by omega)), eval₂_one]
  let ρlin : R →ₗ[k] Module.End k W :=
    { toFun := fun x => (Ψ x).restrict (hinv x)
      map_add' := fun x y => by
        refine LinearMap.ext fun w => Subtype.ext ?_
        simp [LinearMap.restrict_apply]
      map_smul' := fun c x => by
        refine LinearMap.ext fun w => Subtype.ext ?_
        simp [LinearMap.restrict_apply] }
  have hρlin : ∀ x (w : W), (ρlin x w : V) = Ψ x w := fun x w => rfl
  let ρ : R →ₐ[k] Module.End k W := AlgHom.ofLinearMap ρlin
    (LinearMap.ext fun w => Subtype.ext (by rw [hρlin, hΨ1]; rfl))
    (fun x y => LinearMap.ext fun w => Subtype.ext (by
      rw [hρlin, mul_apply_eq_comp, hρlin, hρlin, hall w w.2]))
  have hρ : ∀ x (w : W), (ρ x w : V) = Ψ x w := fun x w => rfl
  refine ⟨W, ρ, hcodim, fun w => ?_, fun w => ?_⟩
  · rw [hρ, hΨ, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hQ).2 (by
        rw [degree_eq_natDegree hQ.ne_zero, hQdeg]
        exact (degree_C_le).trans_lt (by exact_mod_cast (show 0 < Nu by omega))),
      eval₂_C]
    show aevalLift T (g ^ h) hT (AdjoinRoot.root (g ^ h)) w = T w
    rw [aevalLift_root]
  · rw [hρ, hΨ, ← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hQ).2 (by
        rw [degree_X, degree_eq_natDegree hQ.ne_zero, hQdeg]
        exact_mod_cast (show 1 < Nu by omega)), eval₂_X]

section Invertible

variable {W : Type*} [AddCommGroup W] [Module k W]

theorem exists_invertible_part [FiniteDimensional k V] [FiniteDimensional k W] {R : Type*}
    [CommRing R] [Algebra k R] [FiniteDimensional k R] (ι : W →ₗ[k] V)
    (hι : Function.Injective ι) (ρ : R →ₐ[k] Module.End k W) (x : R) (Xt : Module.End k V) :
    ∃ W' : Submodule k W, (∀ r : R, ∀ w ∈ W', ρ r w ∈ W') ∧
      Set.BijOn (ρ x) (W' : Set W) (W' : Set W) ∧
      finrank k W ≤ finrank k W' + finrank k R *
        (finrank k (LinearMap.ker Xt) + rk (Xt ∘ₗ ι - ι ∘ₗ ρ x)) := by
  classical
  set μ := minpoly k x
  have hμ : μ ≠ 0 := minpoly.ne_zero_of_finite k x
  obtain ⟨μ₁, hμeq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd μ hμ 0
  set m := μ.rootMultiplicity 0
  rw [map_zero, sub_zero] at hμeq hndvd
  set φ := ρ x
  have hφμ : aeval φ μ = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set W' := LinearMap.ker (aeval φ μ₁)
  have hinv : ∀ r : R, ∀ w ∈ W', ρ r w ∈ W' := by
    intro r w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have e : aeval φ μ₁ = ρ (aeval x μ₁) := Polynomial.aeval_algHom_apply ρ x μ₁
    rw [e] at hw ⊢
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hw, map_zero]
  have hμ0 : μ₁.eval 0 ≠ 0 := by
    intro h0
    apply hndvd
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact h0
  have hinj : ∀ w ∈ W', φ w = 0 → w = 0 := by
    intro w hw hφw
    have h1 := aeval_apply_of_eigen φ 0 w (by rw [hφw, zero_smul]) μ₁
    rw [LinearMap.mem_ker] at hw
    rw [hw] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact absurd h hμ0
    · exact h
  refine ⟨W', hinv, ⟨fun w hw => hinv x w hw, fun w hw w' hw' he => ?_, ?_⟩, ?_⟩
  · have h1 : φ (w - w') = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ hw hw') h1)
  · let φ' : W' →ₗ[k] W' := φ.restrict (fun w hw => hinv x w hw)
    have hφ'inj : Function.Injective φ' := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have h1 : φ w = 0 := congrArg Subtype.val hw
      exact Subtype.ext (hinj w w.2 h1)
    have hφ'surj := LinearMap.injective_iff_surjective.1 hφ'inj
    intro y hy
    obtain ⟨w, hw⟩ := hφ'surj ⟨y, hy⟩
    exact ⟨w, w.2, congrArg Subtype.val hw⟩
  · have hcop : IsCoprime ((X : k[X]) ^ m) μ₁ :=
      ((Polynomial.irreducible_X).coprime_iff_not_dvd.2 hndvd).pow_left
    have hsup := Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime φ hcop
    rw [← hμeq, hφμ, LinearMap.ker_zero] at hsup
    have h1 : finrank k W ≤ finrank k (LinearMap.ker (aeval φ ((X : k[X]) ^ m))) +
        finrank k W' := by
      have := Submodule.finrank_add_le_finrank_add_finrank
        (LinearMap.ker (aeval φ ((X : k[X]) ^ m))) W'
      rw [hsup, finrank_top] at this
      exact this
    have h2 : finrank k (LinearMap.ker (aeval φ ((X : k[X]) ^ m))) ≤
        m * finrank k (LinearMap.ker φ) := by
      rw [map_pow, aeval_X]
      exact finrank_ker_pow_le φ m
    have h3 : m ≤ finrank k R := by
      have hm : m ≤ μ.natDegree := by
        have := natDegree_mul_le (p := (X : k[X]) ^ m) (q := μ₁)
        rw [← hμeq] at this
        have hμ₁ : μ₁ ≠ 0 := by
          rintro rfl
          exact hμ (by rw [hμeq, mul_zero])
        rw [hμeq, natDegree_mul (pow_ne_zero _ X_ne_zero) hμ₁, natDegree_X_pow]
        omega
      exact hm.trans (minpoly.natDegree_le x)
    have h4 : finrank k (LinearMap.ker φ) ≤
        finrank k (LinearMap.ker Xt) + rk (Xt ∘ₗ ι - ι ∘ₗ φ) := by
      have h5 := finrank_le_inf_add (LinearMap.ker φ) (LinearMap.ker (Xt ∘ₗ ι - ι ∘ₗ φ))
      have h6 := rk_add_finrank_ker (Xt ∘ₗ ι - ι ∘ₗ φ)
      have h7 : LinearMap.ker φ ⊓ LinearMap.ker (Xt ∘ₗ ι - ι ∘ₗ φ) ≤
          LinearMap.ker (Xt ∘ₗ ι) := by
        intro w hw
        rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
          sub_eq_zero] at hw
        rw [LinearMap.mem_ker, hw.2, LinearMap.comp_apply, hw.1, map_zero]
      have h8 := Submodule.finrank_mono h7
      have h9 := finrank_ker_comp_le ι Xt
      rw [LinearMap.ker_eq_bot.2 hι, finrank_bot, add_zero] at h9
      omega
    calc finrank k W ≤ finrank k W' + m * finrank k (LinearMap.ker φ) := by omega
      _ ≤ finrank k W' + finrank k R *
          (finrank k (LinearMap.ker Xt) + rk (Xt ∘ₗ ι - ι ∘ₗ φ)) :=
          Nat.add_le_add_left (Nat.mul_le_mul h3 h4) _

def restrictRep {R : Type*} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] Module.End k W)
    (W' : Submodule k W) (hW' : ∀ r : R, ∀ w ∈ W', ρ r w ∈ W') : R →ₐ[k] Module.End k W' :=
  AlgHom.ofLinearMap
    { toFun := fun r => (ρ r).restrict (hW' r)
      map_add' := fun r s => LinearMap.ext fun w => Subtype.ext (by simp)
      map_smul' := fun c r => LinearMap.ext fun w => Subtype.ext (by simp) }
    (LinearMap.ext fun w => Subtype.ext (by simp))
    (fun r s => LinearMap.ext fun w => Subtype.ext (by simp))

theorem restrictRep_apply {R : Type*} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] Module.End k W)
    (W' : Submodule k W) (hW' : ∀ r : R, ∀ w ∈ W', ρ r w ∈ W') (r : R) (w : W') :
    (restrictRep ρ W' hW' r w : W) = ρ r w := rfl

end Invertible

end

end B0038
