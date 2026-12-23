module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Finiteness.Lattice
public import B0078.Modules.Matrices

@[expose] public section

open Module
open scoped Matrix

namespace B0078

noncomputable section

namespace OrbitClosure

open KMod

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

section Trunc

variable (f : R) (d : ℕ)

def pw (i : ℕ) : Submodule ℂ (Fin d → R) where
  carrier := {v | ∀ k, f ^ i ∣ v k}
  add_mem' ha hb k := dvd_add (ha k) (hb k)
  zero_mem' _ := dvd_zero _
  smul_mem' c v hv k := by
    rw [Pi.smul_apply, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hv k) _

def expandMap (i : ℕ) : (Fin d → Fin i → ℂ) →ₗ[ℂ] (Fin d → R) where
  toFun c k := ∑ l, c k l • f ^ (l : ℕ)
  map_add' c c' := by ext k; simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by ext k; simp [Finset.smul_sum, smul_smul]

variable {f d}

omit [IsDomain R] in
lemma mem_pw {i : ℕ} {v : Fin d → R} : v ∈ pw f d i ↔ ∀ k, f ^ i ∣ v k := Iff.rfl

omit [IsDomain R] in
lemma pw_anti {i i' : ℕ} (h : i ≤ i') : pw f d i' ≤ pw f d i :=
  fun _ hv k => (pow_dvd_pow f h).trans (hv k)

def mulL (r : R) : (Fin d → R) →ₗ[ℂ] (Fin d → R) where
  toFun v := r • v
  map_add' := smul_add r
  map_smul' c v := smul_comm r c v

omit [IsDomain R] in
@[simp] lemma mulL_apply (r : R) (v : Fin d → R) : mulL (d := d) r v = r • v := rfl

omit [IsDomain R] in
lemma exists_eq_smul_of_mem_pw {i : ℕ} {v : Fin d → R} (hv : v ∈ pw f d i) :
    ∃ u : Fin d → R, v = f ^ i • u := by
  choose u hu using hv
  exact ⟨u, funext fun k => by simp [hu k]⟩

omit [IsDomain R] in
lemma smul_mem_pw {i : ℕ} (u : Fin d → R) : f ^ i • u ∈ pw f d i :=
  fun k => ⟨u k, by simp⟩

lemma mem_pw_of_smul (hf : f ≠ 0) {i j : ℕ} {u : Fin d → R} (h : f ^ i • u ∈ pw f d (i + j)) :
    u ∈ pw f d j := fun k => by
  have := h k
  rw [Pi.smul_apply, smul_eq_mul, pow_add] at this
  exact (mul_dvd_mul_iff_left (pow_ne_zero i hf)).mp this

section Res

variable (res : R →+* ℂ) (hres : ∀ c, res (algebraMap ℂ R c) = c)
  (hker : ∀ r, res r = 0 → f ∣ r)
include hres hker

omit [IsDomain R] in
lemma expand (r : R) (i : ℕ) : ∃ c : Fin i → ℂ, f ^ i ∣ r - ∑ l, c l • f ^ (l : ℕ) := by
  induction i with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ i ih =>
    obtain ⟨c, s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := hker (s - algebraMap ℂ R (res s)) (by simp [hres])
    refine ⟨Fin.snoc c (res s), s', ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      Algebra.smul_def] at hs ⊢
    linear_combination hs + f ^ i * hs'

omit [IsDomain R] in
lemma expandMap_surj (i : ℕ) :
    Function.Surjective ((pw f d i).mkQ ∘ₗ expandMap f d i) := by
  intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  choose c hc using fun k => expand res hres hker (v k) i
  refine ⟨c, ?_⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  intro k
  have h := (hc k).neg_right
  rw [neg_sub] at h
  simpa [expandMap] using h

omit [IsDomain R] in
lemma fd_quot (i : ℕ) : FiniteDimensional ℂ ((Fin d → R) ⧸ pw f d i) :=
  Module.Finite.of_surjective _ (expandMap_surj res hres hker i)

end Res

end Trunc

section Family

variable {f : R} (res : R →+* ℂ) (hres : ∀ c, res (algebraMap ℂ R c) = c)
  (hker : ∀ r, res r = 0 → f ∣ r) {d₀ d₁ : ℕ} (y : Rep R d₀ d₁)

def yL (j : Fin 3) : (Fin d₀ → R) →ₗ[ℂ] (Fin d₁ → R) := (Matrix.toLin' (y j)).restrictScalars ℂ

omit [IsDomain R] in
lemma yL_apply (j : Fin 3) (v : Fin d₀ → R) : yL y j v = y j *ᵥ v := rfl

omit [IsDomain R] in
lemma yL_smul (j : Fin 3) (r : R) (v : Fin d₀ → R) : yL y j (r • v) = r • yL y j v := by
  simp [yL_apply, Matrix.mulVec_smul]

omit [IsDomain R] in
lemma yL_pw (j : Fin 3) (i : ℕ) : pw f d₀ i ≤ (pw f d₁ i).comap (yL y j) := by
  intro v hv k
  show f ^ i ∣ (y j *ᵥ v) k
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun c _ => dvd_mul_of_dvd_right (hv c) _

abbrev Nq (i : ℕ) : KMod where
  V₀ := (Fin d₀ → R) ⧸ pw f d₀ i
  V₁ := (Fin d₁ → R) ⧸ pw f d₁ i
  fin₀ := fd_quot res hres hker i
  fin₁ := fd_quot res hres hker i
  arr j := (pw f d₀ i).mapQ (pw f d₁ i) (yL y j) (yL_pw y j i)

omit [IsDomain R] in
lemma Nq_arr_mk (i : ℕ) (j : Fin 3) (v : Fin d₀ → R) :
    (Nq res hres hker y i).arr j (Submodule.Quotient.mk v) = Submodule.Quotient.mk (yL y j v) :=
  rfl

omit [IsDomain R] in
lemma mulL_pw (d i : ℕ) : pw f d 1 ≤ (pw f d (i + 1)).comap (mulL (f ^ i)) := by
  intro v hv k
  obtain ⟨u, hu⟩ := hv k
  refine ⟨u, ?_⟩
  show f ^ i * v k = f ^ (i + 1) * u
  rw [hu]; ring

def inclQ (d i : ℕ) : ((Fin d → R) ⧸ pw f d 1) →ₗ[ℂ] ((Fin d → R) ⧸ pw f d (i + 1)) :=
  (pw f d 1).mapQ (pw f d (i + 1)) (mulL (f ^ i)) (mulL_pw d i)

def projQ (d i : ℕ) : ((Fin d → R) ⧸ pw f d (i + 1)) →ₗ[ℂ] ((Fin d → R) ⧸ pw f d i) :=
  (pw f d (i + 1)).mapQ (pw f d i) LinearMap.id (pw_anti (Nat.le_succ i))

lemma inclQ_injective (hf : f ≠ 0) (d i : ℕ) : Function.Injective (inclQ (f := f) d i) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [inclQ, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_pw_of_smul hf (j := 1) hq

omit [IsDomain R] in
lemma projQ_surjective (d i : ℕ) : Function.Surjective (projQ (f := f) d i) := by
  intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk v, rfl⟩

omit [IsDomain R] in
lemma inclQ_projQ_exact (d i : ℕ) : Function.Exact (inclQ (f := f) d i) (projQ (f := f) d i) := by
  intro q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [projQ, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := exists_eq_smul_of_mem_pw hw
    exact ⟨Submodule.Quotient.mk u, rfl⟩
  · rintro ⟨q', hq'⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [inclQ, Submodule.mapQ_apply, Submodule.Quotient.eq] at hq'
    have h1 := pw_anti (Nat.le_succ i) hq'
    have h2 : f ^ i • u ∈ pw f d i := smul_mem_pw u
    have := Submodule.sub_mem _ h2 h1
    simpa using this

def truncSES (hf : f ≠ 0) (i : ℕ) :
    SES (Nq res hres hker y 1) (Nq res hres hker y (i + 1)) (Nq res hres hker y i) where
  i := ⟨inclQ d₀ i, inclQ d₁ i, fun j => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Nq_arr_mk, inclQ, inclQ, Submodule.mapQ_apply, Submodule.mapQ_apply, Nq_arr_mk]
    simp [yL_smul])⟩
  p := ⟨projQ d₀ i, projQ d₁ i, fun j => Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl)⟩
  inj₀ := inclQ_injective hf d₀ i
  inj₁ := inclQ_injective hf d₁ i
  surj₀ := projQ_surjective d₀ i
  surj₁ := projQ_surjective d₁ i
  exact₀ := inclQ_projQ_exact d₀ i
  exact₁ := inclQ_projQ_exact d₁ i

include hres in

def resL (d : ℕ) : (Fin d → R) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v := res ∘ v
  map_add' u v := by ext k; simp
  map_smul' c v := by ext k; simp [Algebra.smul_def, hres]

omit [IsDomain R] in
lemma resL_apply (d : ℕ) (v : Fin d → R) (k : Fin d) : resL res hres d v k = res (v k) := rfl

include hker in
omit [IsDomain R] in
lemma ker_resL (hresf : res f = 0) (d : ℕ) : LinearMap.ker (resL res hres d) = pw f d 1 := by
  ext v
  simp only [LinearMap.mem_ker, mem_pw, pow_one]
  constructor
  · intro h k
    exact hker _ (congrFun h k)
  · intro h
    funext k
    obtain ⟨u, hu⟩ := h k
    simp [resL_apply, hu, hresf]

omit [IsDomain R] in
lemma resL_surjective (d : ℕ) : Function.Surjective (resL res hres d) :=
  fun c => ⟨fun k => algebraMap ℂ R (c k), funext fun k => by simp [resL_apply, hres]⟩

def resEquiv (hresf : res f = 0) (d : ℕ) : ((Fin d → R) ⧸ pw f d 1) ≃ₗ[ℂ] (Fin d → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (ker_resL res hres hker hresf d).symm).trans
    ((resL res hres d).quotKerEquivOfSurjective (resL_surjective res hres d))

omit [IsDomain R] in
lemma resEquiv_mk (hresf : res f = 0) (d : ℕ) (v : Fin d → R) :
    resEquiv res hres hker hresf d (Submodule.Quotient.mk v) = res ∘ v := rfl

def isoN₁ (hresf : res f = 0) {n : Rep ℂ d₀ d₁} (hy : y.map res = n) :
    Iso (Nq res hres hker y 1) (Rep.toKMod n) where
  e₀ := resEquiv res hres hker hresf d₀
  e₁ := resEquiv res hres hker hresf d₁
  comm j := Submodule.linearMap_qext _ (LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe]
    rw [Nq_arr_mk, resEquiv_mk, resEquiv_mk, ← hy]
    funext k
    simp only [Function.comp_apply, yL_apply, Matrix.toLin'_apply]
    rw [RingHom.map_mulVec]
    rfl)

end Family

section Lattice

def fR (f : R) (s : ℕ) : Submodule ℂ R := (Ideal.span {f ^ s}).restrictScalars ℂ

variable {f : R}

omit [IsDomain R] in
lemma mem_fR {s : ℕ} {r : R} : r ∈ fR f s ↔ f ^ s ∣ r := by
  simp [fR, Ideal.mem_span_singleton]

omit [IsDomain R] in
lemma fR_anti {s s' : ℕ} (h : s ≤ s') : fR f s' ≤ fR f s :=
  fun _ hr => mem_fR.mpr ((pow_dvd_pow f h).trans (mem_fR.mp hr))

omit [IsDomain R] in
lemma fR_zero : fR f 0 = ⊤ := by
  ext r; simp [mem_fR]

omit [IsDomain R] in
lemma exists_inf_fR_eq_bot (hint : ∀ r : R, (∀ s, f ^ s ∣ r) → r = 0) (U : Submodule ℂ R)
    [FiniteDimensional ℂ U] : ∃ s, U ⊓ fR f s = ⊥ := by
  classical
  let r : ℕ → ℕ := fun s => finrank ℂ (U ⊓ fR f s : Submodule ℂ R)
  have hP : ∃ v, ∃ s, r s = v := ⟨_, 0, rfl⟩
  obtain ⟨s₀, hs₀⟩ := Nat.find_spec hP
  have hmin : ∀ s, r s₀ ≤ r s := fun s => by rw [hs₀]; exact Nat.find_min' hP ⟨s, rfl⟩
  refine ⟨s₀, eq_bot_iff.mpr fun x hx => ?_⟩
  rw [Submodule.mem_bot]
  refine hint x fun s => ?_
  have hle : U ⊓ fR f (max s s₀) ≤ U ⊓ fR f s₀ := inf_le_inf_left _ (fR_anti (le_max_right _ _))
  have heq : U ⊓ fR f (max s s₀) = U ⊓ fR f s₀ := Submodule.eq_of_le_of_finrank_le hle (hmin _)
  have hx' : x ∈ U ⊓ fR f (max s s₀) := heq ▸ hx
  exact (pow_dvd_pow f (le_max_left _ _)).trans (mem_fR.mp (Submodule.mem_inf.mp hx').2)

variable {d : ℕ}

variable (d) in

def piSub (U : Submodule ℂ R) : Submodule ℂ (Fin d → R) := Submodule.pi Set.univ fun _ => U

omit [IsDomain R] in
lemma mem_piSub {U : Submodule ℂ R} {w : Fin d → R} : w ∈ piSub d U ↔ ∀ k, w k ∈ U := by
  simp [piSub, Submodule.mem_pi]

omit [IsDomain R] in
lemma piSub_mono {U V : Submodule ℂ R} (h : U ≤ V) : piSub d U ≤ piSub d V :=
  fun _ hw => mem_piSub.mpr fun k => h (mem_piSub.mp hw k)

omit [IsDomain R] in
lemma piSub_sup (U V : Submodule ℂ R) : piSub d (U ⊔ V) = piSub d U ⊔ piSub d V := by
  apply le_antisymm
  · intro w hw
    have : ∀ k, ∃ a ∈ U, ∃ b ∈ V, a + b = w k := fun k => Submodule.mem_sup.mp (mem_piSub.mp hw k)
    choose a ha b hb hab using this
    exact Submodule.mem_sup.mpr ⟨a, mem_piSub.mpr ha, b, mem_piSub.mpr hb, funext hab⟩
  · exact sup_le (piSub_mono le_sup_left) (piSub_mono le_sup_right)

omit [IsDomain R] in
lemma piSub_inf (U V : Submodule ℂ R) : piSub d (U ⊓ V) = piSub d U ⊓ piSub d V := by
  ext w; simp only [mem_piSub, Submodule.mem_inf, forall_and]

omit [IsDomain R] in
lemma piSub_bot : piSub d (⊥ : Submodule ℂ R) = ⊥ := by
  ext w; simp [mem_piSub, funext_iff]

variable (J : Matrix (Fin d) (Fin d) R)

def JL : (Fin d → R) →ₗ[ℂ] (Fin d → R) := (Matrix.toLin' J).restrictScalars ℂ

omit [IsDomain R] in
lemma JL_apply (v : Fin d → R) : JL J v = J *ᵥ v := rfl

omit [IsDomain R] in
lemma JL_smul (r : R) (v : Fin d → R) : JL J (r • v) = r • JL J v := by
  simp [JL_apply, Matrix.mulVec_smul]

lemma JL_injective (hJ : J.det ≠ 0) : Function.Injective (JL J) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h : J.adjugate *ᵥ (J *ᵥ v) = J.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv' : J *ᵥ v = 0 := hv
  rw [hv', Matrix.mulVec_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hJ

def MU (U : Submodule ℂ R) : Submodule ℂ (Fin d → R) := (piSub d U).map (JL J)

variable {J}

omit [IsDomain R] in
lemma MU_mono {U V : Submodule ℂ R} (h : U ≤ V) : MU J U ≤ MU J V :=
  Submodule.map_mono (piSub_mono h)

omit [IsDomain R] in
lemma MU_sup (U V : Submodule ℂ R) : MU J (U ⊔ V) = MU J U ⊔ MU J V := by
  rw [MU, piSub_sup, Submodule.map_sup]; rfl

lemma MU_inf (hJ : J.det ≠ 0) (U V : Submodule ℂ R) : MU J (U ⊓ V) = MU J U ⊓ MU J V := by
  rw [MU, piSub_inf, Submodule.map_inf _ (JL_injective J hJ)]; rfl

omit [IsDomain R] in
lemma MU_bot : MU J (⊥ : Submodule ℂ R) = ⊥ := by
  rw [MU, piSub_bot, Submodule.map_bot]

omit [IsDomain R] in
lemma smul_mem_MU {s : ℕ} {a : Fin d → R} (ha : a ∈ MU J (fR f s)) : f • a ∈ MU J (fR f (s + 1)) :=
    by
  obtain ⟨w, hw, rfl⟩ := ha
  refine ⟨f • w, mem_piSub.mpr fun k => ?_, JL_smul J f w⟩
  obtain ⟨u, hu⟩ := mem_fR.mp (mem_piSub.mp hw k)
  exact mem_fR.mpr ⟨u, by simp [hu, pow_succ]; ring⟩

omit [IsDomain R] in
lemma cpart_mem_MU (s : ℕ) (c : Fin d → R) : JL J (f ^ s • c) ∈ MU J (fR f s) :=
  ⟨f ^ s • c, mem_piSub.mpr fun k => mem_fR.mpr ⟨c k, by simp⟩, rfl⟩

omit [IsDomain R] in
lemma pw_le_MU {t : ℕ} (hdiv : ∃ q,
    f ^ t = J.det * q) (s : ℕ) : pw f d (s + t) ≤ MU J (fR f s) := by
  obtain ⟨q, hq⟩ := hdiv
  intro v hv
  obtain ⟨u, rfl⟩ := exists_eq_smul_of_mem_pw hv
  refine ⟨f ^ s • (q • (J.adjugate *ᵥ u)), mem_piSub.mpr fun k => mem_fR.mpr (Dvd.intro _ rfl), ?_⟩
  rw [JL_smul, JL_smul, JL_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, smul_smul, pow_add, hq]
  congr 1; ring

omit [IsDomain R] in
lemma pw_le_MU_top {t : ℕ} (hdiv : ∃ q, f ^ t = J.det * q) : pw f d t ≤ MU J ⊤ := by
  have := pw_le_MU (f := f) hdiv 0
  rwa [zero_add, fR_zero] at this

lemma isCompl_vertex (hJ : J.det ≠ 0) {s : ℕ} {U U' : Submodule ℂ R}
    {Z₀ : Submodule ℂ (Fin d → R)} (h1 : Z₀ ⊔ MU J ⊤ = ⊤) (h2 : Z₀ ⊓ MU J ⊤ ≤ MU J U)
    (h3 : U ⊓ fR f s = ⊥) (h4 : IsCompl (fR f s ⊔ U) U') :
    IsCompl (MU J (fR f s)) (Z₀ ⊔ MU J (U ⊔ U')) := by
  have hRtop : fR f s ⊔ (U ⊔ U') = ⊤ := by rw [← sup_assoc]; exact h4.sup_eq_top
  have hRbot : fR f s ⊓ (U ⊔ U') = ⊥ := by
    refine eq_bot_iff.mpr fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := Submodule.mem_inf.mp hr
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.mp hr2
    have h5 : u' ∈ (fR f s ⊔ U) ⊓ U' := by
      refine Submodule.mem_inf.mpr ⟨?_, hu'⟩
      have : u' = (u + u') - u := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hr1) (Submodule.mem_sup_right hu)
    rw [h4.inf_eq_bot, Submodule.mem_bot] at h5
    subst h5
    rw [add_zero] at hr1 ⊢
    have : u ∈ U ⊓ fR f s := Submodule.mem_inf.mpr ⟨hu, hr1⟩
    rwa [h3] at this
  have hsplit : MU J ⊤ = MU J (fR f s) ⊔ MU J (U ⊔ U') := by rw [← MU_sup, hRtop]
  refine IsCompl.of_eq ?_ ?_
  · refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨z, hz, b, hb, rfl⟩ := Submodule.mem_sup.mp hx2
    have hzX : z ∈ MU J ⊤ := by
      have : z = (z + b) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (MU_mono le_top hx1) (MU_mono le_top hb)
    have hzU : z ∈ MU J (U ⊔ U') := MU_mono le_sup_left (h2 (Submodule.mem_inf.mpr ⟨hz, hzX⟩))
    have : z + b ∈ MU J (fR f s) ⊓ MU J (U ⊔ U') :=
      Submodule.mem_inf.mpr ⟨hx1, Submodule.add_mem _ hzU hb⟩
    rwa [← MU_inf hJ, hRbot, MU_bot] at this
  · rw [sup_left_comm, ← hsplit, h1]

end Lattice

section Split

lemma sub_projection_mem {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Submodule ℂ E}
    (h : IsCompl A B) (x : E) : x - A.projection B h x ∈ B := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top (x := x))
  rw [map_add, Submodule.projection_apply_of_mem_left h ha,
    Submodule.projection_apply_of_mem_right h hb, add_zero, add_sub_cancel_left]
  exact hb

lemma projection_add {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Submodule ℂ E}
    (h : IsCompl A B) {a b : E} (ha : a ∈ A) (hb : b ∈ B) : A.projection B h (a + b) = a := by
  rw [map_add, Submodule.projection_apply_of_mem_left h ha,
    Submodule.projection_apply_of_mem_right h hb, add_zero]

variable {f : R}

def algL (d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → R) where
  toFun c k := algebraMap ℂ R (c k)
  map_add' c c' := by ext; simp
  map_smul' a c := by ext; simp [Algebra.smul_def]

omit [IsDomain R] in
lemma algL_apply (d : ℕ) (c : Fin d → ℂ) (k : Fin d) : algL d c k = algebraMap ℂ R (c k) := rfl

variable (f) in

def ypart {d : ℕ} {A B : Submodule ℂ (Fin d → R)} (hc : IsCompl A B) :
    (Fin d → R) →ₗ[ℂ] (Fin d → R) :=
  mulL f ∘ₗ A.projection B hc + (LinearMap.id - A.projection B hc)

omit [IsDomain R] in
lemma ypart_apply {d : ℕ} {A B : Submodule ℂ (Fin d → R)} (hc : IsCompl A B) (x : Fin d → R) :
    ypart f hc x = f • A.projection B hc x + (x - A.projection B hc x) := rfl

variable (f) in

def cpart {d : ℕ} (J : Matrix (Fin d) (Fin d) R) (s : ℕ) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → R) :=
  JL J ∘ₗ mulL (f ^ s) ∘ₗ algL d

omit [IsDomain R] in
lemma cpart_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) R) (s : ℕ) (c : Fin d → ℂ) :
    cpart f J s c = JL J (f ^ s • algL d c) := rfl

variable {d : ℕ} {J : Matrix (Fin d) (Fin d) R} {s t : ℕ} {B : Submodule ℂ (Fin d → R)}

omit [IsDomain R] in
lemma ypart_pw (hc : IsCompl (MU J (fR f s)) B) (hdiv : ∃ q, f ^ t = J.det * q) :
    pw f d (s + t) ≤ LinearMap.ker ((pw f d (s + t + 1)).mkQ ∘ₗ ypart f hc) := by
  intro x hx
  have hxA := pw_le_MU hdiv s hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    ypart_apply, Submodule.projection_apply_of_mem_left hc hxA, sub_self, add_zero]
  intro k
  obtain ⟨u, hu⟩ := hx k
  exact ⟨u, by simp [hu, pow_succ]; ring⟩

def Θq (hc : IsCompl (MU J (fR f s)) B) (hdiv : ∃ q, f ^ t = J.det * q) :
    (Fin d → ℂ) × ((Fin d → R) ⧸ pw f d (s + t)) →ₗ[ℂ] (Fin d → R) ⧸ pw f d (s + t + 1) :=
  LinearMap.coprod ((pw f d (s + t + 1)).mkQ ∘ₗ cpart f J s)
    ((pw f d (s + t)).liftQ ((pw f d (s + t + 1)).mkQ ∘ₗ ypart f hc) (ypart_pw hc hdiv))

omit [IsDomain R] in
lemma Θq_mk (hc : IsCompl (MU J (fR f s)) B) (hdiv : ∃ q, f ^ t = J.det * q) (c : Fin d → ℂ)
    (x : Fin d → R) :
    Θq hc hdiv (c,
        Submodule.Quotient.mk x) = Submodule.Quotient.mk (cpart f J s c + ypart f hc x) := by
  simp [Θq, Submodule.Quotient.mk_add]

variable (res : R →+* ℂ) (hres : ∀ c, res (algebraMap ℂ R c) = c)
  (hker : ∀ r, res r = 0 → f ∣ r)

include hres in
lemma Θq_injective (hf : f ≠ 0) (hresf : res f = 0) (hJ : J.det ≠ 0)
    (hc : IsCompl (MU J (fR f s)) B) (hdiv : ∃ q, f ^ t = J.det * q) :
    Function.Injective (Θq hc hdiv) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, q⟩ hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Θq_mk, Submodule.Quotient.mk_eq_zero, ypart_apply] at hq
  set a := (MU J (fR f s)).projection B hc x with ha_def
  have ha : a ∈ MU J (fR f s) := Submodule.projection_apply_mem hc x
  have hb : x - a ∈ B := sub_projection_mem hc x
  have hv : cpart f J s c + (f • a + (x - a)) ∈ MU J (fR f (s + 1)) :=
    pw_le_MU hdiv (s + 1) (by rw [show s + 1 + t = s + t + 1 by omega]; exact hq)
  have hfa : f • a ∈ MU J (fR f (s + 1)) := smul_mem_MU ha
  have hcp : cpart f J s c ∈ MU J (fR f s) := cpart_mem_MU s _
  have hbA : x - a ∈ MU J (fR f s) := by
    have e : x - a = (cpart f J s c + (f • a + (x - a))) - cpart f J s c - f • a := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (MU_mono (fR_anti (Nat.le_succ s)) hv) hcp)
      (MU_mono (fR_anti (Nat.le_succ s)) hfa)
  have hb0 : x - a = 0 := by
    have : x - a ∈ MU J (fR f s) ⊓ B := Submodule.mem_inf.mpr ⟨hbA, hb⟩
    rwa [hc.inf_eq_bot, Submodule.mem_bot] at this
  rw [hb0, add_zero] at hv hq
  have hcp1 : cpart f J s c ∈ MU J (fR f (s + 1)) := by
    have e : cpart f J s c = (cpart f J s c + f • a) - f • a := by abel
    rw [e]; exact Submodule.sub_mem _ hv hfa
  have hc0 : c = 0 := by
    obtain ⟨w, hw, hw'⟩ := hcp1
    have e := JL_injective J hJ hw'
    funext k
    have h1 := mem_fR.mp (mem_piSub.mp hw k)
    rw [e] at h1
    have h2 : f ^ s * f ∣ f ^ s * algebraMap ℂ R (c k) := by
      rw [← pow_succ]; simpa [algL_apply] using h1
    obtain ⟨u, hu⟩ := (mul_dvd_mul_iff_left (pow_ne_zero s hf)).mp h2
    have := congrArg res hu
    rw [hres, map_mul, hresf, zero_mul] at this
    simpa using this
  subst hc0
  have hfa' : f ^ 1 • a ∈ pw f d (1 + (s + t)) := by
    rw [pow_one, add_comm]
    simpa [cpart_apply, show algL d (0 : Fin d → ℂ) = 0 from map_zero _] using hq
  have hapw := mem_pw_of_smul hf hfa'
  have hx : x = a := by rw [← sub_eq_zero]; exact hb0
  rw [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, hx]
  exact ⟨rfl, hapw⟩

include hres hker in
omit [IsDomain R] in
lemma Θq_surjective (hc : IsCompl (MU J (fR f s)) B) (hdiv : ∃ q, f ^ t = J.det * q) :
    Function.Surjective (Θq hc hdiv) := by
  intro q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  set a := (MU J (fR f s)).projection B hc w with ha_def
  have ha : a ∈ MU J (fR f s) := Submodule.projection_apply_mem hc w
  have hb : w - a ∈ B := sub_projection_mem hc w
  obtain ⟨u, hu, hau⟩ := ha
  have h1 : ∀ k, f ^ s ∣ u k := fun k => mem_fR.mp (mem_piSub.mp hu k)
  choose u₁ hu₁ using h1
  have h2 : ∀ k, f ∣ u₁ k - algebraMap ℂ R (res (u₁ k)) := fun k => hker _ (by simp [hres])
  choose u₂ hu₂ using h2
  let c : Fin d → ℂ := fun k => res (u₁ k)
  have hmem : JL J (f ^ s • u₂) ∈ MU J (fR f s) :=
    ⟨f ^ s • u₂, mem_piSub.mpr fun k => mem_fR.mpr (Dvd.intro _ rfl), rfl⟩
  refine ⟨(c, Submodule.Quotient.mk (JL J (f ^ s • u₂) + (w - a))), ?_⟩
  rw [Θq_mk, ypart_apply, projection_add hc hmem hb, add_sub_cancel_left]
  congr 1
  have e : u = f ^ s • (algL d c + f • u₂) := by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, algL_apply]
    rw [hu₁ k]
    linear_combination f ^ s * hu₂ k
  have : a = JL J u := hau.symm
  have e2 : f ^ s • algL d c + f • f ^ s • u₂ = u := by
    rw [e, smul_add, smul_comm f (f ^ s) u₂]
  rw [cpart_apply, ← add_assoc, ← JL_smul J f, ← map_add, e2, ← this]
  abel

def Θe (hf : f ≠ 0) (hresf : res f = 0) (hJ : J.det ≠ 0) (hc : IsCompl (MU J (fR f s)) B)
    (hdiv : ∃ q, f ^ t = J.det * q) :
    ((Fin d → ℂ) × ((Fin d → R) ⧸ pw f d (s + t))) ≃ₗ[ℂ] ((Fin d → R) ⧸ pw f d (s + t + 1)) :=
  LinearEquiv.ofBijective (Θq hc hdiv)
    (And.intro (Θq_injective res hres hf hresf hJ hc hdiv) (Θq_surjective res hres hker hc hdiv))

end Split

section Assemble

variable {f : R} (res : R →+* ℂ) (hres : ∀ c, res (algebraMap ℂ R c) = c)
  (hker : ∀ r, res r = 0 → f ∣ r) {d₀ d₁ : ℕ} (m : Rep ℂ d₀ d₁) (y : Rep R d₀ d₁)
  {J₀ : Matrix (Fin d₀) (Fin d₀) R} {J₁ : Matrix (Fin d₁) (Fin d₁) R}
  (hJ : ∀ j, y j * J₀ = J₁ * (m j).map (algebraMap ℂ R))

omit [IsDomain R] in
lemma mR_mulVec_mem (j : Fin 3) {U : Submodule ℂ R} {w : Fin d₀ → R} (hw : w ∈ piSub d₀ U) :
    (m j).map (algebraMap ℂ R) *ᵥ w ∈ piSub d₁ U := by
  refine mem_piSub.mpr fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (mem_piSub.mp hw c)

include hJ in
omit [IsDomain R] in
lemma MU_rep (U : Submodule ℂ R) (j : Fin 3) : MU J₀ U ≤ (MU J₁ U).comap (yL y j) := by
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.mem_comap.mpr ⟨(m j).map (algebraMap ℂ R) *ᵥ w, mR_mulVec_mem m j hw, ?_⟩
  show J₁ *ᵥ ((m j).map (algebraMap ℂ R) *ᵥ w) = y j *ᵥ (J₀ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ j]

omit [IsDomain R] in
lemma algL_mulVec (j : Fin 3) (c : Fin d₀ → ℂ) :
    (m j).map (algebraMap ℂ R) *ᵥ algL d₀ c = algL d₁ (m j *ᵥ c) := by
  funext k
  rw [algL_apply, RingHom.map_mulVec]
  rfl

include hJ in
omit [IsDomain R] in
lemma yL_cpart (s : ℕ) (j : Fin 3) (c : Fin d₀ → ℂ) :
    yL y j (cpart f J₀ s c) = cpart f J₁ s (m j *ᵥ c) := by
  rw [cpart_apply, cpart_apply, yL_apply, JL_apply, JL_apply, Matrix.mulVec_mulVec, hJ j,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, algL_mulVec]

omit [IsDomain R] in
lemma yL_ypart {A₀ B₀ : Submodule ℂ (Fin d₀ → R)} {A₁ B₁ : Submodule ℂ (Fin d₁ → R)}
    (h₀ : IsCompl A₀ B₀) (h₁ : IsCompl A₁ B₁) (j : Fin 3) (hA : A₀ ≤ A₁.comap (yL y j))
    (hB : B₀ ≤ B₁.comap (yL y j)) (x : Fin d₀ → R) :
    yL y j (ypart f h₀ x) = ypart f h₁ (yL y j x) := by
  have hp : A₁.projection B₁ h₁ (yL y j x) = yL y j (A₀.projection B₀ h₀ x) := by
    have e : x = A₀.projection B₀ h₀ x + (x - A₀.projection B₀ h₀ x) := by abel
    conv_lhs => rw [e]
    rw [map_add]
    exact projection_add h₁ (hA (Submodule.projection_apply_mem h₀ x))
      (hB (sub_projection_mem h₀ x))
  rw [ypart_apply, ypart_apply, hp, map_add, map_sub, yL_smul]

include hJ in
omit [IsDomain R] in
lemma Θq_comm {s t : ℕ} {B₀ : Submodule ℂ (Fin d₀ → R)} {B₁ : Submodule ℂ (Fin d₁ → R)}
    (hc₀ : IsCompl (MU J₀ (fR f s)) B₀) (hc₁ : IsCompl (MU J₁ (fR f s)) B₁)
    (hB : ∀ j, B₀ ≤ B₁.comap (yL y j))
    (hdiv₀ : ∃ q, f ^ t = J₀.det * q) (hdiv₁ : ∃ q, f ^ t = J₁.det * q) (j : Fin 3)
    (p : (Fin d₀ → ℂ) × ((Fin d₀ → R) ⧸ pw f d₀ (s + t))) :
    Θq hc₁ hdiv₁ (Matrix.toLin' (m j) p.1, (pw f d₀ (s + t)).mapQ (pw f d₁ (s + t)) (yL y j)
      (yL_pw y j (s + t)) p.2) =
    (pw f d₀ (s + t + 1)).mapQ (pw f d₁ (s + t + 1)) (yL y j) (yL_pw y j (s + t + 1))
      (Θq hc₀ hdiv₀ p) := by
  obtain ⟨c, q⟩ := p
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [Submodule.mapQ_apply]
  rw [Θq_mk, Θq_mk, Submodule.mapQ_apply, map_add, yL_cpart m y hJ,
    yL_ypart y hc₀ hc₁ j (MU_rep m y hJ _ j) (hB j), Matrix.toLin'_apply]

def isoSplit (hf : f ≠ 0) (hresf : res f = 0) (hJ₀ : J₀.det ≠ 0) (hJ₁ : J₁.det ≠ 0) {s t : ℕ}
    {B₀ : Submodule ℂ (Fin d₀ → R)} {B₁ : Submodule ℂ (Fin d₁ → R)}
    (hc₀ : IsCompl (MU J₀ (fR f s)) B₀) (hc₁ : IsCompl (MU J₁ (fR f s)) B₁)
    (hB : ∀ j, B₀ ≤ B₁.comap (yL y j))
    (hdiv₀ : ∃ q, f ^ t = J₀.det * q) (hdiv₁ : ∃ q, f ^ t = J₁.det * q) :
    Iso (KMod.sum (Rep.toKMod m) (Nq res hres hker y (s + t))) (Nq res hres hker y (s + t + 1))
        where
  e₀ := Θe res hres hker hf hresf hJ₀ hc₀ hdiv₀
  e₁ := Θe res hres hker hf hresf hJ₁ hc₁ hdiv₁
  comm j := LinearMap.ext fun p => Θq_comm m y hJ hc₀ hc₁ hB hdiv₀ hdiv₁ j p

include hres hker hJ in

theorem exists_ses (hf : f ≠ 0) (hresf : res f = 0) (hint : ∀ r : R, (∀ s, f ^ s ∣ r) → r = 0)
    {n : Rep ℂ d₀ d₁} (hy : y.map res = n) (hJ₀ : J₀.det ≠ 0) (hJ₁ : J₁.det ≠ 0)
    (hdiv₀ : ∃ t q, f ^ t = J₀.det * q) (hdiv₁ : ∃ t q, f ^ t = J₁.det * q) :
    ∃ Z : KMod, Nonempty (SES (Rep.toKMod n) (KMod.sum (Rep.toKMod m) Z) Z) := by
  classical
  obtain ⟨t₀, q₀, hq₀⟩ := hdiv₀
  obtain ⟨t₁, q₁, hq₁⟩ := hdiv₁
  set t := max t₀ t₁
  have ht₀ : ∃ q, f ^ t = J₀.det * q :=
    ⟨q₀ * f ^ (t - t₀), by rw [← mul_assoc, ← hq₀, ← pow_add]; congr 1; omega⟩
  have ht₁ : ∃ q, f ^ t = J₁.det * q :=
    ⟨q₁ * f ^ (t - t₁), by rw [← mul_assoc, ← hq₁, ← pow_add]; congr 1; omega⟩
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl (MU J₀ (⊤ : Submodule ℂ R))
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl (MU J₁ (⊤ : Submodule ℂ R))
  have fdW : ∀ {d : ℕ} {J : Matrix (Fin d) (Fin d) R} {W : Submodule ℂ (Fin d → R)},
      (∃ q, f ^ t = J.det * q) → IsCompl (MU J ⊤) W → FiniteDimensional ℂ W := by
    intro d J W hdiv hW
    have := fd_quot res hres hker (f := f) (d := d) t
    have : FiniteDimensional ℂ ((Fin d → R) ⧸ MU J ⊤) := Module.Finite.of_surjective
      ((pw f d t).mapQ (MU J ⊤) LinearMap.id (pw_le_MU_top hdiv)) (by
        intro q
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨Submodule.Quotient.mk v, rfl⟩)
    exact LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hW)
  have := fdW ht₀ hW₀
  have := fdW ht₁ hW₁
  set Z₀₀ := W₀
  set Z₀₁ := W₁ ⊔ ⨆ j, W₀.map (yL y j)
  have hZ₀ : ∀ j, Z₀₀ ≤ Z₀₁.comap (yL y j) := fun j x hx =>
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hx))
  have h1₀ : Z₀₀ ⊔ MU J₀ ⊤ = ⊤ := by rw [sup_comm]; exact hW₀.sup_eq_top
  have h1₁ : Z₀₁ ⊔ MU J₁ ⊤ = ⊤ := by
    rw [eq_top_iff, ← hW₁.sup_eq_top, sup_comm]
    exact sup_le_sup_right le_sup_left _
  set T₀ := (Z₀₀ ⊓ MU J₀ ⊤).comap (JL J₀)
  set T₁ := (Z₀₁ ⊓ MU J₁ ⊤).comap (JL J₁)
  have fdT : ∀ {d : ℕ} {J : Matrix (Fin d) (Fin d) R} (Z : Submodule ℂ (Fin d → R)),
      J.det ≠ 0 → FiniteDimensional ℂ Z → FiniteDimensional ℂ ((Z ⊓ MU J ⊤).comap (JL J)) := by
    intro d J Z hJ hZ
    exact Module.Finite.of_injective ((JL J).restrict (p := (Z ⊓ MU J ⊤).comap (JL J))
      (q := Z ⊓ MU J ⊤) fun x hx => hx)
      (fun a b hab => Subtype.ext (JL_injective J hJ (congrArg Subtype.val hab)))
  have : FiniteDimensional ℂ T₀ := fdT Z₀₀ hJ₀ inferInstance
  have : FiniteDimensional ℂ T₁ := fdT Z₀₁ hJ₁ inferInstance
  set U : Submodule ℂ R := (⨆ k, T₀.map (LinearMap.proj k)) ⊔ (⨆ k, T₁.map (LinearMap.proj k))
  have hT₀ : T₀ ≤ piSub d₀ U := fun w hw => mem_piSub.mpr fun k =>
    Submodule.mem_sup_left (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hw))
  have hT₁ : T₁ ≤ piSub d₁ U := fun w hw => mem_piSub.mpr fun k =>
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hw))
  have h2 : ∀ {d : ℕ} {J : Matrix (Fin d) (Fin d) R} (Z : Submodule ℂ (Fin d → R)),
      (Z ⊓ MU J ⊤).comap (JL J) ≤ piSub d U → Z ⊓ MU J ⊤ ≤ MU J U := by
    intro d J Z hT x hx
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_inf.mp hx).2
    exact ⟨w, hT hx, rfl⟩
  obtain ⟨s, hs⟩ := exists_inf_fR_eq_bot hint U
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (fR f s ⊔ U)
  have hc₀ := isCompl_vertex hJ₀ h1₀ (h2 Z₀₀ hT₀) hs hU'
  have hc₁ := isCompl_vertex hJ₁ h1₁ (h2 Z₀₁ hT₁) hs hU'
  have hB : ∀ j, Z₀₀ ⊔ MU J₀ (U ⊔ U') ≤ (Z₀₁ ⊔ MU J₁ (U ⊔ U')).comap (yL y j) := fun j =>
    sup_le ((hZ₀ j).trans (Submodule.comap_mono le_sup_left))
      ((MU_rep m y hJ _ j).trans (Submodule.comap_mono le_sup_right))
  exact ⟨Nq res hres hker y (s + t), ⟨(truncSES res hres hker y hf (s + t)).ofIso
    (isoN₁ res hres hker y hresf hy)
    (isoSplit res hres hker m y hJ hf hresf hJ₀ hJ₁ hc₀ hc₁ hB ht₀ ht₁).symm (Iso.refl _)⟩⟩

end Assemble

theorem exists_ses_of_dvr [IsDiscreteValuationRing R] (res : R →+* ℂ)
    (hres : ∀ c, res (algebraMap ℂ R c) = c)
    (hkerm : ∀ r, res r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R) {d₀ d₁ : ℕ} (m n : Rep ℂ d₀ d₁)
    (y : Rep R d₀ d₁) (hy : y.map res = n) {J₀ : Matrix (Fin d₀) (Fin d₀) R}
    {J₁ : Matrix (Fin d₁) (Fin d₁) R} (hJ₀ : J₀.det ≠ 0) (hJ₁ : J₁.det ≠ 0)
    (hJ : ∀ j, y j * J₀ = J₁ * (m j).map (algebraMap ℂ R)) :
    ∃ Z : KMod, Nonempty (SES (Rep.toKMod n) (KMod.sum (Rep.toKMod m) Z) Z) := by
  obtain ⟨f, hf⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax := hf.maximalIdeal_eq
  have hresf : res f = 0 := (hkerm f).mpr (hmax ▸ Ideal.subset_span rfl)
  have hker : ∀ r, res r = 0 → f ∣ r := fun r hr => by
    have := (hkerm r).mp hr
    rwa [hmax, Ideal.mem_span_singleton] at this
  have hint : ∀ r : R, (∀ s, f ^ s ∣ r) → r = 0 := by
    intro r hr
    have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have : r ∈ ⨅ i : ℕ, (IsLocalRing.maximalIdeal R) ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hr i
    rw [hK] at this
    exact (Submodule.mem_bot R).mp this
  have hdiv : ∀ {d : ℕ} {J : Matrix (Fin d) (Fin d) R}, J.det ≠ 0 → ∃ t q, f ^ t = J.det * q := by
    intro d J hJ'
    obtain ⟨t, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hJ' hf
    exact ⟨t, ↑u⁻¹, by rw [hu, mul_comm (↑u : R), mul_assoc, Units.mul_inv, mul_one]⟩
  exact exists_ses res hres hker m y hJ hf.ne_zero hresf hint hy hJ₀ hJ₁ (hdiv hJ₀) (hdiv hJ₁)

end OrbitClosure

end

end B0078
