module

public import B0038.Linear.Defect

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

def ev2 (F G : Module.End k V) (f : k[X][X]) : Module.End k V :=
  f.eval₂ (Polynomial.aeval F).toRingHom G

def BoxLE (N : ℕ) (f : k[X][X]) : Prop :=
  f.natDegree ≤ N ∧ ∀ b, (f.coeff b).natDegree ≤ N

theorem sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B : ℕ) (h : ∀ i ∈ s, f i ≤ B) :
    ∑ i ∈ s, f i ≤ s.card * B := by
  simpa using Finset.sum_le_card_nsmul s f B h

section BoxLE

theorem BoxLE.mono {N M : ℕ} {f : k[X][X]} (h : BoxLE N f) (hNM : N ≤ M) : BoxLE M f :=
  ⟨h.1.trans hNM, fun b => (h.2 b).trans hNM⟩

theorem BoxLE.natDegree_lt {N : ℕ} {f : k[X][X]} (h : BoxLE N f) : f.natDegree < N + 1 :=
  Nat.lt_succ_of_le h.1

theorem BoxLE.coeff_lt {N : ℕ} {f : k[X][X]} (h : BoxLE N f) (b : ℕ) :
    (f.coeff b).natDegree < N + 1 :=
  Nat.lt_succ_of_le (h.2 b)

theorem natDegree_coeff_mul_le {f g : k[X][X]} {N M : ℕ} (hf : ∀ b, (f.coeff b).natDegree ≤ N)
    (hg : ∀ b, (g.coeff b).natDegree ≤ M) (n : ℕ) : ((f * g).coeff n).natDegree ≤ N + M := by
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact natDegree_mul_le.trans (add_le_add (hf _) (hg _))

theorem BoxLE.mul {N M : ℕ} {f g : k[X][X]} (hf : BoxLE N f) (hg : BoxLE M g) :
    BoxLE (N + M) (f * g) :=
  ⟨natDegree_mul_le.trans (add_le_add hf.1 hg.1), natDegree_coeff_mul_le hf.2 hg.2⟩

theorem BoxLE.pow {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) (J : ℕ) : BoxLE (J * N) (f ^ J) := by
  induction J with
  | zero =>
    refine ⟨by simp, fun b => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hf

theorem BoxLE.one (N : ℕ) : BoxLE N (1 : k[X][X]) :=
  ⟨by simp, fun b => by rw [coeff_one]; split_ifs <;> simp⟩

end BoxLE

section Basic

variable (F G : Module.End k V)

@[simp] theorem ev2_add [FiniteDimensional k V] (f g : k[X][X]) : ev2 F G
    (f + g) = ev2 F G f + ev2 F G g := by
  simp only [ev2, eval₂_add]

@[simp] theorem ev2_zero [FiniteDimensional k V] : ev2 F G 0 = 0 := by simp [ev2]

@[simp] theorem ev2_one [FiniteDimensional k V] : ev2 F G 1 = 1 := by simp [ev2]

@[simp] theorem ev2_C [FiniteDimensional k V] (p : k[X]) : ev2 F G (C p) = aeval F p := by simp
    [ev2]

@[simp] theorem ev2_X [FiniteDimensional k V] : ev2 F G X = G := by simp [ev2]

theorem ev2_monomial [FiniteDimensional k V] (b : ℕ) (p : k[X]) : ev2 F G
    (monomial b p) = aeval F p * G ^ b := by
  simp [ev2, eval₂_monomial]

theorem ev2_sum [FiniteDimensional k V] {ι : Type*} (s : Finset ι) (f : ι → k[X][X]) :
    ev2 F G (∑ i ∈ s, f i) = ∑ i ∈ s, ev2 F G (f i) := by
  simp only [ev2, eval₂_finsetSum]

theorem ev2_eq_sum [FiniteDimensional k V] {f : k[X][X]} {n : ℕ} (hn : f.natDegree < n) :
    ev2 F G f = ∑ b ∈ Finset.range n, aeval F (f.coeff b) * G ^ b := by
  conv_lhs => rw [f.as_sum_range' n hn]
  rw [ev2_sum]
  exact Finset.sum_congr rfl fun b _ => ev2_monomial F G b _

theorem ev2_mul_eq [FiniteDimensional k V] {f g : k[X][X]} {n : ℕ} (hf : f.natDegree < n)
    (hg : g.natDegree < n) :
    ev2 F G (f * g) = ∑ b ∈ Finset.range n, ∑ b' ∈ Finset.range n,
      aeval F (f.coeff b) * aeval F (g.coeff b') * G ^ (b + b') := by
  conv_lhs => rw [f.as_sum_range' n hf, g.as_sum_range' n hg]
  rw [Finset.sum_mul_sum, ev2_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ev2_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [monomial_mul_monomial, ev2_monomial, map_mul]

theorem aeval_mul_self_comm [FiniteDimensional k V] (F : Module.End k V)
    (p : k[X]) : aeval F p * F = F * aeval F p := by
  have h := congrArg (aeval F) (mul_comm p X)
  rwa [map_mul, map_mul, aeval_X] at h

theorem comm_aeval_self [FiniteDimensional k V] (p : k[X]) : comm (aeval F p) F = 0 := by
  rw [comm, aeval_mul_self_comm, sub_self]

theorem comm_pow_self [FiniteDimensional k V] (b : ℕ) : comm (G ^ b) G = 0 := by
  rw [comm, ← pow_succ, ← pow_succ', sub_self]

theorem comm_eq_lin [FiniteDimensional k V] (X Y : Module.End k V) :
    comm X Y = (LinearMap.mulRight k Y - LinearMap.mulLeft k Y) X := rfl

theorem comm_sum_left [FiniteDimensional k V] {ι : Type*} (s : Finset ι) (X : ι → Module.End k V)
    (Y : Module.End k V) :
    comm (∑ i ∈ s, X i) Y = ∑ i ∈ s, comm (X i) Y := by
  simp only [comm_eq_lin, map_sum]

theorem comm_smul_left [FiniteDimensional k V] (c : k) (X Y : Module.End k V) : comm
    (c • X) Y = c • comm X Y := by
  simp only [comm_eq_lin, map_smul]

theorem comm_sub_left [FiniteDimensional k V] (X X' Y : Module.End k V) : comm
    (X - X') Y = comm X Y - comm X' Y := by
  simp only [comm_eq_lin, map_sub]

theorem rk_comm_pow_left_le [FiniteDimensional k V] (F G : Module.End k V) (m : ℕ) :
    rk (comm (F ^ m) G) ≤ m * rk (comm F G) := by
  rw [rk_comm_symm, rk_comm_symm F G]
  exact rk_comm_pow_le _ _ _

end Basic

section Bounds

variable (F G : Module.End k V)

theorem rk_comm_aeval_le [FiniteDimensional k V] (p : k[X]) {n : ℕ} (hp : p.natDegree < n) :
    rk (comm (aeval F p) G) ≤ n * (n * rk (comm F G)) := by
  rw [aeval_eq_sum_range' hp, comm_sum_left]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (n * rk (comm F G)) fun a ha => ?_).trans
    (by simp))
  rw [comm_smul_left]
  refine (rk_smul_le _ _).trans ((rk_comm_pow_left_le _ _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Finset.mem_range.1 ha).le

theorem ev2_mul_sub_eq [FiniteDimensional k V] {f g : k[X][X]} {n : ℕ} (hf : f.natDegree < n)
    (hg : g.natDegree < n) :
    ev2 F G f * ev2 F G g - ev2 F G (f * g) = ∑ b ∈ Finset.range n, ∑ b' ∈ Finset.range n,
      aeval F (f.coeff b) * comm (G ^ b) (aeval F (g.coeff b')) * G ^ b' := by
  rw [ev2_mul_eq F G hf hg, ev2_eq_sum F G hf, ev2_eq_sum F G hg, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [comm, pow_add, mul_sub, sub_mul]
  simp only [mul_assoc]

theorem rk_ev2_mul_sub_le [FiniteDimensional k V] {N : ℕ} {f g : k[X][X]} (hf : BoxLE N f)
    (hg : BoxLE N g) :
    rk (ev2 F G f * ev2 F G g - ev2 F G (f * g)) ≤ N * (N + 1) ^ 4 * rk (comm F G) := by
  rw [ev2_mul_sub_eq F G hf.natDegree_lt hg.natDegree_lt]
  have key : ∀ b ∈ Finset.range (N + 1), ∀ b' ∈ Finset.range (N + 1),
      rk (aeval F (f.coeff b) * comm (G ^ b) (aeval F (g.coeff b')) * G ^ b') ≤
        N * ((N + 1) * ((N + 1) * rk (comm F G))) := by
    intro b hb b' _
    calc rk (aeval F (f.coeff b) * comm (G ^ b) (aeval F (g.coeff b')) * G ^ b')
        ≤ rk (comm (G ^ b) (aeval F (g.coeff b'))) :=
          (rk_mul_le_left _ _).trans (rk_mul_le_right _ _)
      _ ≤ b * rk (comm G (aeval F (g.coeff b'))) := rk_comm_pow_left_le _ _ _
      _ ≤ N * ((N + 1) * ((N + 1) * rk (comm F G))) := by
          refine Nat.mul_le_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) ?_
          rw [rk_comm_symm]
          exact rk_comm_aeval_le F G _ (hg.coeff_lt b')
  calc _ ≤ ∑ b ∈ Finset.range (N + 1), ∑ b' ∈ Finset.range (N + 1),
        rk (aeval F (f.coeff b) * comm (G ^ b) (aeval F (g.coeff b')) * G ^ b') :=
        (rk_sum_le _ _).trans (Finset.sum_le_sum fun b _ => rk_sum_le _ _)
    _ ≤ ∑ b ∈ Finset.range (N + 1), (N + 1) * (N * ((N + 1) * ((N + 1) * rk (comm F G)))) :=
        Finset.sum_le_sum fun b hb =>
          (sum_le_of_le _ _ _ (key b hb)).trans (by simp)
    _ = N * (N + 1) ^ 4 * rk (comm F G) := by simp; ring

theorem rk_ev2_mul_sub_le_swap [FiniteDimensional k V] {N : ℕ} {f g : k[X][X]} (hf : BoxLE N f)
    (hg : BoxLE N g) :
    rk (ev2 F G g * ev2 F G f - ev2 F G (f * g)) ≤ N * (N + 1) ^ 4 * rk (comm F G) := by
  rw [mul_comm f g]
  exact rk_ev2_mul_sub_le F G hg hf

theorem rk_comm_ev2_left_le [FiniteDimensional k V] {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) :
    rk (comm (ev2 F G f) F) ≤ (N + 1) * (N * rk (comm F G)) := by
  rw [ev2_eq_sum F G hf.natDegree_lt, comm_sum_left]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (N * rk (comm F G)) fun b hb => ?_).trans
  (by simp))
  rw [comm_mul_left, comm_aeval_self, zero_mul, add_zero]
  refine (rk_mul_le_right _ _).trans ((rk_comm_pow_left_le _ _ _).trans ?_)
  rw [rk_comm_symm G F]
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))

theorem rk_comm_ev2_right_le [FiniteDimensional k V] {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) :
    rk (comm (ev2 F G f) G) ≤ (N + 1) * ((N + 1) * ((N + 1) * rk (comm F G))) := by
  rw [ev2_eq_sum F G hf.natDegree_lt, comm_sum_left]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ ((N + 1) * ((N + 1) * rk
  (comm F G))) fun b _ => ?_).trans (by simp))
  rw [comm_mul_left, comm_pow_self, mul_zero, zero_add]
  exact (rk_mul_le_left _ _).trans (rk_comm_aeval_le F G _ (hf.coeff_lt b))

theorem rk_comm_ev2_pow_le [FiniteDimensional k V] {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) (j : ℕ) :
    rk (comm (ev2 F G f) (G ^ j)) ≤ j * ((N + 1) * ((N + 1) * ((N + 1) * rk (comm F G)))) :=
  (rk_comm_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (rk_comm_ev2_right_le F G hf))

theorem rk_ev2_sub_ev2_le [FiniteDimensional k V] (T T' U : Module.End k V) {N : ℕ} {f : k[X][X]}
    (hf : BoxLE N f) :
    rk (ev2 T U f - ev2 T' U f) ≤ (N + 1) * ((N + 1) * (N * rk (T - T'))) := by
  rw [ev2_eq_sum T U hf.natDegree_lt, ev2_eq_sum T' U hf.natDegree_lt, ← Finset.sum_sub_distrib]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ ((N + 1) * (N * rk
  (T - T'))) fun b _ => ?_).trans (by simp))
  rw [← sub_mul]
  refine (rk_mul_le_left _ _).trans ?_
  rw [aeval_eq_sum_range' (hf.coeff_lt b), aeval_eq_sum_range' (hf.coeff_lt b),
    ← Finset.sum_sub_distrib]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (N * rk (T - T')) fun a ha => ?_).trans (by simp))
  rw [← smul_sub]
  refine (rk_smul_le _ _).trans ((rk_pow_sub_pow_le _ _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))

theorem rk_ev2_pow_sub_le [FiniteDimensional k V] {N : ℕ} {f : k[X][X]} (hf : BoxLE N f) (J : ℕ) :
    rk (ev2 F G (f ^ J) - ev2 F G f ^ J) ≤
      J * ((J * N) * (J * N + 1) ^ 4 * rk (comm F G)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    set M := (J + 1) * N
    have hJM : J * N ≤ M := Nat.mul_le_mul_right _ (Nat.le_succ J)
    have hb1 : BoxLE M (f ^ J) := (hf.pow J).mono hJM
    have hb2 : BoxLE M f := hf.mono (Nat.le_mul_of_pos_left N (Nat.succ_pos J))
    have e : ev2 F G (f ^ (J + 1)) - ev2 F G f ^ (J + 1) =
        -(ev2 F G (f ^ J) * ev2 F G f - ev2 F G (f ^ J * f)) +
          (ev2 F G (f ^ J) - ev2 F G f ^ J) * ev2 F G f := by
      rw [pow_succ, pow_succ, sub_mul]
      abel
    rw [e]
    have hmono : J * N * (J * N + 1) ^ 4 ≤ M * (M + 1) ^ 4 :=
      Nat.mul_le_mul hJM (Nat.pow_le_pow_left (Nat.add_le_add_right hJM 1) 4)
    calc _ ≤ rk (ev2 F G (f ^ J) * ev2 F G f - ev2 F G (f ^ J * f)) +
          rk ((ev2 F G (f ^ J) - ev2 F G f ^ J) * ev2 F G f) := by
          refine (rk_add_le _ _).trans ?_
          rw [rk_neg]
      _ ≤ M * (M + 1) ^ 4 * rk (comm F G) + J * (J * N * (J * N + 1) ^ 4 * rk (comm F G)) :=
          add_le_add (rk_ev2_mul_sub_le F G hb1 hb2) ((rk_mul_le_left _ _).trans ih)
      _ ≤ M * (M + 1) ^ 4 * rk (comm F G) + J * (M * (M + 1) ^ 4 * rk (comm F G)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmono)) _
      _ = (J + 1) * (M * (M + 1) ^ 4 * rk (comm F G)) := by ring

end Bounds

section Compress

variable {Z C : Submodule k V} (h : IsCompl Z C)

theorem defect_aeval_le [FiniteDimensional k V] (T : Module.End k V) (p : k[X]) {n : ℕ}
    (hp : p.natDegree < n) :
    defect (aeval T p) Z ≤ n * (n * defect T Z) := by
  rw [aeval_eq_sum_range' hp]
  refine (defect_sum_le _ _ _).trans ((sum_le_of_le _ _ (n * defect T Z) fun a ha => ?_).trans
  (by simp))
  refine (defect_smul_le _ _ _).trans ((defect_pow_le _ _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Finset.mem_range.1 ha).le

theorem defect_ev2_le [FiniteDimensional k V] (A B : Module.End k V) {N : ℕ} {f : k[X][X]}
    (hf : BoxLE N f) :
    defect (ev2 A B f) Z ≤ (N + 1) * ((N + 1) * ((N + 1) * defect A Z) + N * defect B Z) := by
  rw [ev2_eq_sum A B hf.natDegree_lt]
  refine (defect_sum_le _ _ _).trans ((sum_le_of_le _ _ ((N + 1) *
  ((N + 1) * defect A Z) + N * defect B Z) fun b hb => ?_).trans (by simp))
  refine (defect_mul_le _ _ _).trans (add_le_add (defect_aeval_le _ _ (hf.coeff_lt b))
    ((defect_pow_le _ _ _).trans ?_))
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))

theorem rk_compress_aeval_sub_le [FiniteDimensional k V] (T : Module.End k V) (p : k[X]) {n : ℕ}
    (hp : p.natDegree < n) :
    rk (compress h (aeval T p) - aeval (compress h T) p) ≤ n * (n * defect T Z) := by
  rw [aeval_eq_sum_range' hp, aeval_eq_sum_range' hp, compress_sum, ← Finset.sum_sub_distrib]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (n * defect T Z) fun a ha => ?_).trans (by simp))
  rw [compress_smul]
  refine (le_of_eq (congrArg rk
    (smul_sub (p.coeff a) (compress h (T ^ a)) (compress h T ^ a)).symm)).trans ?_
  refine (rk_smul_le _ _).trans ((rk_compress_pow_sub_le h _ _).trans ?_)
  exact Nat.mul_le_mul_right _ (Finset.mem_range.1 ha).le

theorem rk_compress_ev2_sub_le [FiniteDimensional k V] (A B : Module.End k V) {N : ℕ} {f : k[X][X]}
    (hf : BoxLE N f) :
    rk (compress h (ev2 A B f) - ev2 (compress h A) (compress h B) f) ≤
      (N + 1) * (2 * N * defect B Z + (N + 1) * ((N + 1) * defect A Z)) := by
  rw [ev2_eq_sum A B hf.natDegree_lt, ev2_eq_sum _ _ hf.natDegree_lt, compress_sum,
    ← Finset.sum_sub_distrib]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _ (2 * N * defect B Z + (N + 1) *
  ((N + 1) * defect A Z)) fun b hb => ?_).trans (by simp))
  have hb' : b ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  have e : compress h (aeval A (f.coeff b) * B ^ b) -
      aeval (compress h A) (f.coeff b) * compress h B ^ b =
      (compress h (aeval A (f.coeff b) * B ^ b) -
          compress h (aeval A (f.coeff b)) * compress h (B ^ b)) +
        (compress h (aeval A (f.coeff b)) - aeval (compress h A) (f.coeff b)) *
          compress h (B ^ b) +
        aeval (compress h A) (f.coeff b) * (compress h (B ^ b) - compress h B ^ b) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  refine (rk_add_le _ _).trans ?_
  refine (Nat.add_le_add_right (rk_add_le _ _) _).trans ?_
  have t1 := (rk_compress_mul_sub_le h (aeval A (f.coeff b)) (B ^ b)).trans
    ((defect_pow_le B Z b).trans (Nat.mul_le_mul_right _ hb'))
  have t2 := (rk_mul_le_left (compress h (aeval A (f.coeff b)) -
    aeval (compress h A) (f.coeff b)) (compress h (B ^ b))).trans
    (rk_compress_aeval_sub_le h A (f.coeff b) (hf.coeff_lt b))
  have t3 := (rk_mul_le_right (aeval (compress h A) (f.coeff b))
    (compress h (B ^ b) - compress h B ^ b)).trans
    ((rk_compress_pow_sub_le h B b).trans (Nat.mul_le_mul_right _ hb'))
  nlinarith

theorem finrank_ker_ev2_compress_le [FiniteDimensional k V] (A B : Module.End k V) {N : ℕ}
    {f : k[X][X]}
    (hf : BoxLE N f) :
    finrank k (LinearMap.ker (ev2 (compress h A) (compress h B) f)) ≤
      finrank k ↥(LinearMap.ker (ev2 A B f) ⊓ Z) +
        (N + 1) * ((N + 1) * ((N + 1) * defect A Z) + N * defect B Z) +
        (N + 1) * (2 * N * defect B Z + (N + 1) * ((N + 1) * defect A Z)) := by
  have h1 := finrank_ker_le_add_rk_sub (ev2 (compress h A) (compress h B) f)
    (compress h (ev2 A B f))
  rw [rk_sub_comm] at h1
  have h2 := finrank_ker_compress_le h (ev2 A B f)
  have h3 := defect_ev2_le (Z := Z) A B hf
  have h4 := rk_compress_ev2_sub_le h A B hf
  omega

theorem finrank_ker_aeval_compress_le [FiniteDimensional k V] (T : Module.End k V) (p : k[X])
    {n : ℕ}
    (hp : p.natDegree < n) :
    finrank k (LinearMap.ker (aeval (compress h T) p)) ≤
      finrank k ↥(LinearMap.ker (aeval T p) ⊓ Z) + 2 * (n * (n * defect T Z)) := by
  have h1 := finrank_ker_le_add_rk_sub (aeval (compress h T) p) (compress h (aeval T p))
  rw [rk_sub_comm] at h1
  have h2 := finrank_ker_compress_le h (aeval T p)
  have h3 := defect_aeval_le (Z := Z) T p hp
  have h4 := rk_compress_aeval_sub_le h T p hp
  omega

end Compress

end

end B0038
