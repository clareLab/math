module

public import B0089.LocalDerivation
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds B0009.Pebbling.Repeated.Batch Finset

variable {p : Shape} {k m cut i j l w : Nat} {D E : BlockCNF}

theorem AllowedClauses.union (h : AllowedClauses cut i D) (g : AllowedClauses cut i E) :
    AllowedClauses cut i (D ∪ E) :=
  fun A ha => (mem_union.mp ha).elim (h A) (g A)

theorem AllowedClauses.insert_fact {v : Nat} (h : AllowedClauses cut i D)
    (hv : Allowed cut i v) : AllowedClauses cut i (insert (fact v) D) := by
  intro C hc
  rcases mem_insert.mp hc with rfl | old
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact hv
  exact h C old

theorem allowed_low (cut i j : Nat) : Allowed cut i (low i j) :=
  fun _ _ => index_node ..

theorem allowed_high (cut i j y : Nat) : Allowed cut i (high j y) := by
  simp [Allowed, high, node]

theorem allowed_prior {v y : Nat} (hv : v ∈ p.prior j y) : Allowed cut i v := by
  by_cases first : y = 0
  · by_cases zero : j = 0
    · simp [Shape.prior, first, zero] at hv
    simp [Shape.prior, first, zero] at hv
    subst v
    exact allowed_high _ _ _ _
  simp [Shape.prior, first] at hv
  subst v
  exact allowed_high _ _ _ _

theorem allowedClauses_incoming (p : Shape) (cut i j : Nat) :
    AllowedClauses cut i (incoming p j) := by
  intro C hc x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
  obtain rfl := mem_singleton.mp hx
  exact allowed_prior hv

theorem allowedClauses_rows (p : Shape) (cut i j w y : Nat) :
    AllowedClauses cut i (rows p j w y) := by
  intro C hc x hx
  obtain ⟨a, _, mem⟩ := mem_biUnion.mp hc
  unfold line at mem
  split at mem
  · contradiction
  obtain rfl := mem_singleton.mp mem
  rcases mem_insert.mp hx with rfl | parent
  · exact allowed_high _ _ _ _
  obtain ⟨v, hv, rfl⟩ := mem_image.mp parent
  exact allowed_prior hv

theorem LocalDerivable.chain_step (h : LocalDerivable p k m cut D l) (cap : D.card ≤ m)
    (hi : i < p.r) (hj : j < p.b) (hallowed : AllowedClauses cut i D)
    (prior : j ≠ 0 → fact (low i (j-1)) ∈ D) :
    LocalDerivable p k m cut (insert (fact (low i j)) D) (l+1) := by
  let v := low i j
  have hv := p.mem_low hi hj
  let A := axiomAt p.graph v
  have ax : A ∈ formula p.graph := mem_insert_of_mem (mem_image_of_mem _ hv)
  have old : facts (p.parents v) ⊆ D := by
    intro U hu
    obtain ⟨u, up, rfl⟩ := mem_image.mp hu
    rw [Shape.parents_low] at up
    split at up
    · contradiction
    obtain rfl := mem_singleton.mp up
    exact prior (by assumption)
  have narrow : (facts (p.parents v)).card ≤ 2 := card_image_le.trans (p.edges v hv).1
  refine h.step (P := insert A (facts (p.parents v))) cap hallowed
    ((card_insert_le ..).trans (by omega)) ?_ (by simp [fact]) ?_ ?_
  · intro U u
    rcases mem_insert.mp u with rfl | pre
    · refine .inr ⟨ax, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | neg
      · exact allowed_low _ _ _
      obtain ⟨y, hy, rfl⟩ := mem_image.mp neg
      exact hallowed _ (old (mem_image_of_mem _ hy)) (y,true) (mem_singleton_self _)
    exact .inl (old pre)
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact allowed_low _ _ _
  · intro a ha
    exact fact_iff.mpr (conditional_iff.mp (ha _ (mem_insert_self ..))
      (fact_of_hits (subset_insert ..) ha))

theorem LocalDerivable.chain_upto {start : Nat} (h : LocalDerivable p k m cut D l)
    (cap : D.card+1 ≤ m) (hi : i < p.r) (sj : start ≤ j) (hj : j < p.b)
    (hallowed : AllowedClauses cut i D)
    (hprev : start ≠ 0 → fact (low i (start-1)) ∈ D) :
    LocalDerivable p k m cut (insert (fact (low i j)) D) (l + (j+1-start)) := by
  induction j, sj using Nat.le_induction with
  | base =>
    rw [show start+1-start = 1 by omega]
    exact h.chain_step (by omega) hi hj hallowed hprev
  | succ j sj ih =>
    have step := (ih (by omega)).chain_step ((card_insert_le ..).trans cap) hi hj
      (hallowed.insert_fact (allowed_low _ _ _)) (fun _ => mem_insert_self ..)
    have trim := step.erase (insert_subset (mem_insert_self ..)
      ((subset_insert ..).trans (subset_insert ..)))
    exact trim.mono (by omega)

def cutFacts (cut r : Nat) := (range r).image fun t => fact (low t (cut-1))

theorem cutFacts_card_le (cut r : Nat) : (cutFacts cut r).card ≤ r :=
  card_image_le.trans (card_range _).le

theorem allowedClauses_cutFacts {r : Nat} (pos : 0 < cut) :
    AllowedClauses cut i (cutFacts cut r) := by
  intro C hc x hx
  obtain ⟨u, _, rfl⟩ := mem_image.mp hc
  obtain rfl := mem_singleton.mp hx
  intro _ le
  have : cut ≤ cut-1 := by simpa [low] using le
  omega

theorem cutFacts_plan (p : Shape) (k : Nat) (room : p.r ≤ m) (pos : 0 < cut)
    (fits : cut ≤ p.b) : LocalDerivable p k m cut (cutFacts cut p.r) (p.r*cut) := by
  have aux (i : Nat) (hi : i ≤ p.r) : LocalDerivable p k m cut (cutFacts cut i) (i*cut) := by
    induction i with
    | zero =>
      simpa [cutFacts] using (LocalDerivable.empty (p := p) (k := k) (m := m) (cut := cut))
    | succ i ih =>
      have cap := cutFacts_card_le cut i
      have step := (ih (by omega)).chain_upto (start := 0) (by omega) hi (Nat.zero_le (cut-1))
        (by omega) (allowedClauses_cutFacts pos) (by simp)
      rw [Nat.sub_zero, Nat.sub_add_cancel pos] at step
      rw [cutFacts, range_add_one, image_insert, Nat.succ_mul]
      exact step
  exact aux _ le_rfl

theorem LocalDerivable.advance (h : LocalDerivable p k m cut D l) (cap : D.card ≤ m)
    (hi : i < p.r) (hj : j < p.h) (hallowed : AllowedClauses cut i D)
    (hanchor : fact (p.anchor i) ∈ D) (old : line p j i ⊆ D) :
    LocalDerivable p k m cut (line p j (i+1) ∪ D) (l+1) := by
  let A := axiomAt p.graph (high j i)
  have ax : A ∈ formula p.graph :=
    mem_insert_of_mem (mem_image_of_mem _ (p.mem_high hj hi))
  have safe : ∀ x ∈ A, Allowed cut i x.1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | pre
    · exact allowed_high _ _ _ _
    obtain ⟨v, hv, rfl⟩ := mem_image.mp pre
    change v ∈ p.parents (high j i) at hv
    rw [Shape.parents_high] at hv
    rcases mem_insert.mp hv with rfl | earlier
    · exact allowed_low _ _ _
    exact allowed_prior earlier
  let P := insert A (insert (fact (p.anchor i)) (line p j i))
  have size : P.card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ (line_card ..))))
  have width : (conditional (p.prior j 0) (high j i)).card ≤ 3 :=
    (card_insert_le ..).trans ((Nat.succ_le_succ (card_image_le.trans
      (prior_card p j 0))).trans (by decide))
  simp only [line, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, singleton_union]
  refine h.step cap hallowed size ?_ width ?_ ?_
  · intro U hu
    rcases mem_insert.mp hu with rfl | mem
    · exact .inr ⟨ax, safe⟩
    exact .inl (insert_subset hanchor old mem)
  · intro x hx
    rcases mem_insert.mp hx with rfl | neg
    · exact allowed_high _ _ _ _
    obtain ⟨y, hy, rfl⟩ := mem_image.mp neg
    exact allowed_prior hy
  intro a ha
  apply conditional_iff.mpr
  intro input
  have hprev := line_sound (p := p) (j := j) (i := i)
    (fun U hu => ha U (mem_insert_of_mem (mem_insert_of_mem hu))) input
  apply conditional_iff.mp (ha _ (mem_insert_self ..))
  change ∀ u ∈ p.parents (high j i), a u = true
  rw [Shape.parents_high]
  intro u hu
  rcases mem_insert.mp hu with rfl | pre
  · exact fact_iff.mp (ha _ (mem_insert_of_mem (mem_insert_self ..)))
  exact hprev u pre

theorem LocalDerivable.link (h : LocalDerivable p k m cut D l) (fits : D.card ≤ m)
    (hallowed : AllowedClauses cut i D)
    (start : incoming p j ⊆ D) (row : line p j p.r ⊆ D) :
    LocalDerivable p k m cut (incoming p (j+1) ∪ D) (l+1) := by
  have E : line p j p.r = {conditional (p.prior j 0) (p.last j)} := by
    simp [line, Nat.ne_of_gt p.cols, Shape.last]
  let P := line p j p.r ∪ incoming p j
  have size : P.card ≤ 3 :=
    (card_union_le ..).trans
      ((Nat.add_le_add (line_card ..) (incoming_card ..)).trans (by decide))
  have sub : P ⊆ D := union_subset row start
  have step := h.step (X := fact (p.last j)) fits hallowed size (fun _ hx => .inl (sub hx))
    (by simp [fact]) (by
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact allowed_high _ _ _ _) (by
      intro a ha
      have cond := ha (conditional (p.prior j 0) (p.last j)) (mem_union_left _ (by simp [E]))
      exact fact_iff.mpr (conditional_iff.mp cond (fact_of_hits subset_union_right ha)))
  simpa [incoming, Shape.prior, facts] using step

theorem LocalDerivable.finish (h : LocalDerivable p k m cut D l) (fits : D.card ≤ m)
    (hallowed : AllowedClauses cut i D) (done : fact p.graph.target ∈ D) :
    ∃ S : ConfigurationSequence (problem p.graph k) 1 (capacity k m) Syntax,
      (∅ : Formula) ∈ S.config S.last ∧ S.length S.last ≤ (l+1) * stepLength k ∧
      ∀ t ≤ S.last, ∃ i, AllowedConfig cut i (S.config t) := by
  let N : Clause := {(p.graph.target, false)}
  let P := insert (fact p.graph.target) ({N} : BlockCNF)
  have count : P.card ≤ 3 := (card_insert_le ..).trans (by simp)
  have last := h.step (X := ∅) fits hallowed count (by
    intro U hu
    rcases mem_insert.mp hu with rfl | mem
    · exact .inl done
    obtain rfl := mem_singleton.mp mem
    refine .inr ⟨mem_insert_self .., ?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact allowed_high _ _ _ _) (by simp) (by simp) (by
    intro a ha
    have on := fact_iff.mp (ha _ (mem_insert_self ..))
    have off : a p.graph.target = false := by
      simpa [N, Sat, idSubst] using ha N (mem_insert_of_mem (mem_singleton_self _))
    exact (Bool.false_ne_true (off.symm.trans on)).elim)
  obtain ⟨S, eq, hlength, localAt⟩ := last.proof
  refine ⟨S, ?_, hlength, localAt⟩
  rw [eq]
  refine mem_biUnion.mpr ⟨∅, mem_insert_self .., mem_image.mpr ⟨∅, ?_, by simp [asDNF]⟩⟩
  classical
  refine mem_image.mpr ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩, ?_⟩
  · simp [Sat]
  · simp [exclude, bitSet]

def cutBase (p : Shape) (cut j : Nat) := incoming p j ∪ cutFacts cut p.r

def groupLength (p : Shape) (cut w : Nat) := p.r * (p.b-cut+w) + w

theorem cutBase_card (p : Shape) (cut j : Nat) :
    (cutBase p cut j).card ≤ 1 + p.r :=
  (card_union_le ..).trans (Nat.add_le_add (incoming_card ..) (cutFacts_card_le ..))

theorem allowedClauses_cutBase (p : Shape) (i j : Nat) (pos : 0 < cut) :
    AllowedClauses cut i (cutBase p cut j) :=
  (allowedClauses_incoming p cut i j).union (allowedClauses_cutFacts pos)

theorem LocalDerivable.column (pos : 0 < cut) (lt : cut < p.b)
    (room : bandSpace w + p.r ≤ m) (hj : j+w ≤ p.h) (hi : i < p.r)
    (h : LocalDerivable p k m cut (rows p j w i ∪ cutBase p cut j) l) :
    LocalDerivable p k m cut (rows p j w (i+1) ∪ cutBase p cut j) (l + (p.b-cut+w)) := by
  let D := rows p j w i ∪ cutBase p cut j
  let F := insert (fact (p.anchor i)) D
  have cap : D.card ≤ w+(1+p.r) :=
    (card_union_le ..).trans (Nat.add_le_add (rows_card ..) (cutBase_card ..))
  have hallowed : AllowedClauses cut i D :=
    (allowedClauses_rows p cut i j w i).union (allowedClauses_cutBase p i j pos)
  unfold bandSpace at room
  have hanchor : LocalDerivable p k m cut F (l+(p.b-cut)) := by
    have step := h.chain_upto (start := cut) (by change D.card + 1 ≤ m; omega) hi
      (show cut ≤ p.b-1 by omega) (by omega) hallowed (by
        intro _
        exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))))
    rw [Nat.sub_add_cancel p.depth] at step
    exact step
  have top : F.card ≤ w+(1+p.r)+1 := (card_insert_le ..).trans (by omega)
  have hallowedF : AllowedClauses cut i F := hallowed.insert_fact (allowed_low _ _ _)
  have process (a : Nat) (ha : a ≤ w) :
      LocalDerivable p k m cut (rows p j a (i+1) ∪ F) (l+(p.b-cut)+a) := by
    induction a with
    | zero => simpa [rows] using hanchor
    | succ a ih =>
      have enough := (card_union_le ..).trans (Nat.add_le_add (rows_card p j a (i+1)) top)
      have old : line p (j+a) i ⊆ rows p j a (i+1) ∪ F :=
        ((rows_at ha).trans subset_union_left).trans
          ((subset_insert ..).trans subset_union_right)
      have step := (ih (by omega)).advance (enough.trans (by omega)) hi (by omega)
        ((allowedClauses_rows p cut i j a (i+1)).union hallowedF)
        (mem_union_right _ (mem_insert_self ..)) old
      rw [rows_succ, union_assoc]
      exact step
  rw [← Nat.add_assoc]
  exact (process w le_rfl).erase (union_subset subset_union_left
    (subset_union_right.trans ((subset_insert ..).trans subset_union_right)))

theorem LocalDerivable.link_rows (pos : 0 < cut) (room : bandSpace w + p.r ≤ m)
    (h : LocalDerivable p k m cut (rows p j w p.r ∪ cutBase p cut j) l) :
    LocalDerivable p k m cut (cutBase p cut (j+w)) (l+w) := by
  have process (a : Nat) (ha : a ≤ w) :
      LocalDerivable p k m cut (rows p j w p.r ∪ cutBase p cut (j+a)) (l+a) := by
    induction a with
    | zero => exact h
    | succ a ih =>
      have enough := (card_union_le ..).trans
        (Nat.add_le_add (rows_card p j w p.r) (cutBase_card p cut (j+a)))
      have step := (ih (by omega)).link (j := j+a)
        (enough.trans (by unfold bandSpace at room; omega))
        ((allowedClauses_rows p cut 0 j w p.r).union
          (allowedClauses_cutBase p 0 (j+a) pos))
        (subset_union_left.trans subset_union_right) ((rows_at ha).trans subset_union_left)
      refine step.erase (union_subset (subset_union_left.trans subset_union_right) ?_)
      exact union_subset subset_union_left
        (subset_union_right.trans (subset_union_right.trans subset_union_right))
  exact (process w le_rfl).erase subset_union_right

theorem LocalDerivable.rowGroup (pos : 0 < cut) (lt : cut < p.b)
    (room : bandSpace w + p.r ≤ m) (hj : j+w ≤ p.h)
    (h : LocalDerivable p k m cut (cutBase p cut j) l) :
    LocalDerivable p k m cut (cutBase p cut (j+w)) (l + groupLength p cut w) := by
  have process (i : Nat) (hi : i ≤ p.r) :
      LocalDerivable p k m cut (rows p j w i ∪ cutBase p cut j) (l + i*(p.b-cut+w)) := by
    induction i with
    | zero => simpa [rows, line] using h
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact LocalDerivable.column pos lt room hj hi (ih (by omega))
  rw [groupLength, ← Nat.add_assoc]
  exact LocalDerivable.link_rows pos room (process p.r le_rfl)

theorem local_refutation (p : Shape) (k w q : Nat) (pos : 0 < cut) (lt : cut < p.b)
    (cover : p.h ≤ q*w) :
    ∃ S : ConfigurationSequence (problem p.graph k) 1 (capacity k (bandSpace w + p.r)) Syntax,
      (∅ : Formula) ∈ S.config S.last ∧
      S.length S.last ≤ (p.r*cut + q*groupLength p cut w + 1) * stepLength k ∧
      ∀ t ≤ S.last, ∃ i, AllowedConfig cut i (S.config t) := by
  have upto (a n : Nat) (hn : n ≤ p.h) (ha : n ≤ a*w) :
      LocalDerivable p k (bandSpace w + p.r) cut (cutBase p cut n)
        (p.r*cut + a*groupLength p cut w) := by
    induction a generalizing n with
    | zero =>
      have : n = 0 := by omega
      subst n
      simpa [cutBase, incoming, Shape.prior, facts] using
        cutFacts_plan p k (Nat.le_add_left p.r (bandSpace w)) pos lt.le
    | succ a ih =>
      rw [Nat.succ_mul] at ha ⊢
      let d := min n w
      have prior := ih (n-d) (by omega) (by omega)
      have add : n-d+d = n := by omega
      have step := LocalDerivable.rowGroup (w := d) pos lt (by unfold bandSpace; omega)
        (by omega) prior
      rw [add] at step
      rw [← Nat.add_assoc]
      apply step.mono
      have le : d ≤ w := min_le_right _ _
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.add_le_add_left le _)) le) _
  have final := upto q p.h le_rfl cover
  exact final.finish ((cutBase_card ..).trans (by unfold bandSpace; omega))
    (allowedClauses_cutBase p 0 p.h pos)
    (mem_union_left _ (by simp [incoming, Shape.prior, Nat.ne_of_gt p.rows, facts, Shape.graph]))

theorem AllowedConfig.index_eq {D : Family} (ok : AllowedConfig cut i D) {j y : Nat}
    (le : cut ≤ y) (key : Statements.Mentions D k (low j y)) : j = i := by
  obtain ⟨X, hx, t, ht, z, hz, mem⟩ := key
  have allowedHere := ok X hx t ht z hz
  obtain ⟨c, _, eq⟩ := mem_image.mp mem
  rw [← eq, Nat.unpair_pair] at allowedHere
  have hindex := allowedHere (by simp [low, node]) (by simpa [low] using le)
  simpa [low] using hindex

def localSpace (k r : Nat) := capacity k (bandSpace r + r)

theorem localSpace_bounds (k : Nat) {r : Nat} (hr : 0 < r) :
    r ≤ localSpace k r ∧ localSpace k r ≤ localSpace k 1 * r := by
  have pos : 0 < expansionSize k := Nat.pow_pos (by decide)
  constructor
  · have := Nat.le_mul_of_pos_right (bandSpace r+r+4) pos
    unfold localSpace capacity
    omega
  · have a := Nat.le_mul_of_pos_right (2*stepVars k+1) hr
    have b := Nat.mul_le_mul_right (expansionSize k)
      (show bandSpace r + r + 4 ≤ (bandSpace 1 + 1 + 4)*r by unfold bandSpace; omega)
    rw [Nat.mul_right_comm (bandSpace 1 + 1 + 4)] at b
    unfold localSpace capacity
    rw [Nat.add_mul _ 1 r, Nat.add_mul _ (2*stepVars k) r, Nat.one_mul]
    rw [Nat.add_mul, Nat.one_mul] at a
    omega

theorem local_upper (k : Nat) {r n : Nat} (hr : 0 < r) (hheight : r < n) :
    ∃ S : ConfigurationSequence (problem (shape r n hr (hr.trans hheight)).graph k) 1
        (localSpace k r) Syntax,
      (∅ : Formula) ∈ S.config S.last ∧ S.length S.last ≤ 8 * stepLength k * (n*r) ∧
      ∀ t ≤ S.last, ∃ i, AllowedConfig (n-r) i (S.config t) := by
  let p := shape r n hr (hr.trans hheight)
  let q := n/r+1
  have div := Nat.div_mul_le_self n r
  have cover : n ≤ q*r := by
    have := Nat.mod_add_div n r
    have := Nat.mod_lt n hr
    unfold q
    rw [Nat.succ_mul, Nat.mul_comm (n/r)]
    omega
  have upper : q*r ≤ 2*n := by unfold q; rw [Nat.succ_mul]; omega
  obtain ⟨S, done, hlength, valid⟩ := local_refutation (cut := n-r) p k r q (by omega)
    (by change n-r < n; omega) cover
  refine ⟨S, done, hlength.trans ?_, valid⟩
  have one := Nat.mul_pos (hr.trans hheight) hr
  have hfirst : p.r*(n-r) ≤ n*r :=
    (Nat.mul_le_mul_left r (Nat.sub_le n r)).trans_eq (Nat.mul_comm ..)
  have batch : groupLength p (n-r) r ≤ 3*r*r := by
    change r*(n-(n-r)+r)+r ≤ _
    rw [Nat.sub_sub_self hheight.le, Nat.mul_add, Nat.mul_assoc 3]
    have := Nat.le_mul_of_pos_left r hr
    omega
  have total : q*groupLength p (n-r) r ≤ 6*(n*r) := by
    calc
      _ ≤ q*(3*r*r) := Nat.mul_le_mul_left _ batch
      _ = 3*(q*r)*r := by ring
      _ ≤ 3*(2*n)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  rw [Nat.mul_right_comm 8]
  exact Nat.mul_le_mul_right _ (by omega)

end B0089
