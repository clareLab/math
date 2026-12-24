module

public import B0009.ResolveProjection

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def Origin (F Q : BlockCNF) (read : SubstFn) : Prop :=
  ∀ U ∈ Q, ∃ A ∈ F, ∀ a, Sat read a A → Sat idSubst a U

def supportBound (k r s : Nat) := (fanout r k)^(k-1) * s^k

def lengthPerDownload (c b : Nat) := 1 + 3^b * c

variable {F Q G : BlockCNF} {k r s b c d l : Nat} {read : SubstFn} {B : Blocks}
    {D E : Family}

theorem empty_projection (hk : 0 < k) (pos : 0 < r)
    (disj : (blocks F : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks F, (B i).card ≤ r)
    (free : NonAuthoritarian k (blocks F) B read) :
    projection ∅ read (blocks F) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro C hc
  obtain ⟨names, clean, precise⟩ := mem_projection.mp hc
  obtain ⟨a, no⟩ := (proper_iff_falsifiable hk pos disj size free names).mp clean
  exact no (precise.1 a (by simp [Models]) C (mem_singleton_self _))

theorem final_projection (endproof : (∅ : Formula) ∈ D) (J : Finset Nat) (read : SubstFn) :
    ∅ ∈ projection D read J := by
  refine mem_projection.mpr ⟨by simp, by simp [ProperClause], ?_⟩
  refine precise_iff.mpr ⟨?_, by simp⟩
  intro a ha
  obtain ⟨_, mem, _⟩ := ha _ endproof
  contradiction

theorem project_step
    (width : ∀ A ∈ F, A.card ≤ c) (origin : Origin F Q read)
    (before : (blocks (projection D read (blocks F))).card ≤ b)
    (after : (blocks (projection E read (blocks F))).card ≤ b)
    (track : Tracks G (projection D read (blocks F)))
    (step : Move (Q.image asDNF) Semantic D E d l) :
    ∃ T u v, Derive F (2*b) G T u v ∧ u ≤ d ∧ v ≤ d * lengthPerDownload c b ∧
      Tracks T (projection E read (blocks F)) := by
  have cap := (card_le_card track.2).trans before
  have relax (inc : ∀ a, Models D a → Models E a) :
      ∃ T, Derive F (2*b) G T 0 0 ∧ Tracks T (projection E read (blocks F)) :=
    trim (relax_projection track.1 inc) (by omega)
  cases step with
  | @load U src =>
    obtain ⟨A, hA, rfl⟩ := mem_image.mp src
    obtain ⟨C, hC, ent⟩ := origin A hA
    have add (a : Assignment) (ha : Models D a) (yes : Sat read a C) :
        Models (insert (asDNF A) D) a := by
      intro X hx
      rcases mem_insert.mp hx with rfl | old
      · exact (clause_iff ..).mpr (ent a yes)
      · exact ha X old
    have bound := (card_union_le (blocks G) (blocks (projection (insert (asDNF A) D)
      read (blocks F)))).trans (Nat.add_le_add cap after)
    rw [← Nat.two_mul] at bound
    obtain ⟨T, u, v, path, downloads, hcount, done⟩ :=
      download track hC (fun _ hl => mem_blocks hC hl) add bound
    refine ⟨T, u, v, path, downloads, hcount.trans ?_, done⟩
    rw [one_mul, lengthPerDownload]
    have count := clause_count (G := projection (insert (asDNF A) D) read (blocks F))
      (fun _ h => (mem_projection.mp h).2.1)
    exact Nat.add_le_add_left (Nat.mul_le_mul (count.trans (Nat.pow_le_pow_right (by decide) after))
      (width C hC)) _
  | infer reason =>
    obtain ⟨T, path, done⟩ := relax (by
      intro a ha X hx
      rcases mem_insert.mp hx with rfl | old
      · exact reason a ha
      · exact ha X old)
    exact ⟨T, 0, 0, path, le_rfl, Nat.zero_le _, done⟩
  | drop _ =>
    obtain ⟨T, path, done⟩ := relax (fun a ha X hx => ha X (mem_erase.mp hx).2)
    exact ⟨T, 0, 0, path, le_rfl, Nat.zero_le _, done⟩

theorem project_trace (width : ∀ A ∈ F, A.card ≤ c) (origin : Origin F Q read)
    (start : projection ∅ read (blocks F) = ∅)
    (bound : ∀ D, Within k s D → (blocks (projection D read (blocks F))).card ≤ b)
    (path : Source Q k s Semantic ∅ D d l) :
    ∃ T u v, Derive F (2*b) ∅ T u v ∧ u ≤ d ∧ v ≤ d * lengthPerDownload c b ∧
      Tracks T (projection D read (blocks F)) := by
  induction path with
  | idle =>
    rw [start]
    exact ⟨∅, 0, 0, .idle (by simp [blocks]), le_rfl, Nat.zero_le _, by simp [Tracks, Covers]⟩
  | next prev step valid ih =>
    obtain ⟨G, u, v, a, hu, hv, track⟩ := ih
    obtain ⟨T, i, j, t, hi, hj, done⟩ :=
      project_step width origin (bound _ prev.last) (bound _ valid) track step
    refine ⟨T, u+i, v+j, a.append t, Nat.add_le_add hu hi, ?_, done⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add hv hj

theorem substitution_transfer (hk : 0 < k) (pos : 0 < r)
    (width : ∀ A ∈ F, A.card ≤ c)
    (disj : (blocks F : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks F, (B i).card ≤ r)
    (free : NonAuthoritarian k (blocks F) B read) (origin : Origin F Q read)
    (refute : Refutes Q k s Semantic d l) :
    let b := supportBound k r s
    ∃ u v, Refutation F (2*b) u v ∧ u ≤ d ∧ v ≤ d * lengthPerDownload c b := by
  intro b
  have bound (X : Family) (good : Within k s X) :
      (blocks (projection X read (blocks F))).card ≤ b :=
    (projection_support hk pos good.2 disj size free).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left good.1 _))
  obtain ⟨D, path, done⟩ := refute
  obtain ⟨T, u, v, p, loads, length, track⟩ :=
    project_trace width origin (empty_projection hk pos disj size free) bound path
  obtain ⟨X, hx, sub⟩ := track.1 ∅ (final_projection done _ _)
  have he : X = ∅ := subset_empty.mp sub
  exact ⟨u, v, ⟨T, p, he ▸ hx⟩, loads, length⟩

end B0009.Resolution
