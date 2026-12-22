module

public import B0037.RankFn

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u

variable (K : Type u) [Field K] [Fintype K]

theorem nu_isRankFn (k : ℕ) : IsRankFn (nu K k) :=
  (isRankFn_normRank (endMod K k) (endMod_dim K k)).comp (evk K k) rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl)

theorem rinf_isRankFn : IsRankFn (rinf K) :=
  IsRankFn.of_tendsto (fun i => nu_isRankFn K (subseq K i)) (subseq_spec K).2.2

abbrev S0 := (rinf_isRankFn K).Quo

def mk0 : regClosure K →ₐ[K] S0 K := (rinf_isRankFn K).mkQ K

def rank0 : Mat (S0 K) → ℝ := (rinf_isRankFn K).rankQ

theorem rank0_isSylvester : IsSylvester (rank0 K) := (rinf_isRankFn K).rankQ_isSylvester

theorem rank0_nonneg (A : Mat (S0 K)) : 0 ≤ rank0 K A := (rinf_isRankFn K).rankQ_nonneg A

theorem rank0_faithful (A : Mat (S0 K)) (h : rank0 K A = 0) : A.2.2 = 0 :=
  (rinf_isRankFn K).rankQ_faithful A h

theorem regClosure_regular (x : regClosure K) : ∃ y : regClosure K, x * y * x = x :=
  ⟨⟨reg K x, reg_mem K x.2⟩, Subtype.ext (reg_spec K x)⟩

theorem rank0_regular (x : S0 K) : ∃ y : S0 K, x * y * x = x :=
  (rinf_isRankFn K).quo_regular (regClosure_regular K) x

instance countable_S0 : Countable (S0 K) := (rinf_isRankFn K).quo_countable

def rho0 : Kr K →ₐ[K] S0 K := (mk0 K).comp (kronRegHom K)

theorem rank0_rho0 (A : Mat (Kr K)) :
    rank0 K (Mat.map (rho0 K) A) = rinf K (Mat.map (kronRegHom K) A) := by
  obtain ⟨a, b, A⟩ := A
  exact (rinf_isRankFn K).rankQ_mk (Mat.map (kronRegHom K) ⟨a, b, A⟩)

end

end B0037
