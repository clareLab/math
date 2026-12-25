module

public import B0060.BI.Rigid

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

variable {I : ConstraintSystem} (e : Const I ≃ Fin (Nat.card (Const I)))

def Fβ {J : Type} {𝒜 : Type*} (h : (J → Elt I) → Elt I → 𝒜) (β : J → Bool) : 𝒜 :=
  h (fun ι => .base (bit I (β ι))) (.base (bit I true))

def Qι {J : Type} {𝒜 : Type*} [DecidableEq J] (h : (J → Elt I) → Elt I → 𝒜) (ι : J) : 𝒜 :=
  Fβ h (fun κ => decide (κ = ι))

def blockEndo {J : Type} {𝒜 : Type*} [Mul 𝒜] [DecidableEq J] (h : (J → Elt I) → Elt I → 𝒜)
    (ι : J) (w c : Base I) : 𝒜 :=
  Qι h ι * h (constTuple J w) (.base c)

structure CornerEndo (I : ConstraintSystem) {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] (Q₀ : 𝒜)
    (g : Base I → Base I → 𝒜) : Prop where
  proj : ∀ w c, IsStarProjection (g w c)
  left : ∀ w c, Q₀ * g w c = g w c
  right : ∀ w c, g w c * Q₀ = g w c
  sum : ∀ w, ∑ c, g w c = Q₀
  fixed : ∀ κ, g (.const κ) (.const κ) = Q₀
  table : ∀ (T : Table I) (t : Fin T.arity → Base I), t ∈ T.tuples I →
    ∀ b : Fin T.arity → Base I, b ∉ T.tuples I → (List.ofFn fun k => g (t k) (b k)).prod = 0

theorem bit_true_ne_false : bit I true ≠ bit I false := by
  simp [bit]

def notCols {J : Type} (β : J → Bool) : J → {s // s ∈ (Table.NOT : Table I).tuples I} := fun ι =>
  ⟨![bit I (β ι), bit I (!β ι)], by
    cases β ι
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

def andCols {J : Type} (β γ : J → Bool) : J → {s // s ∈ (Table.AND : Table I).tuples I} := fun ι =>
  ⟨![bit I (β ι), bit I (γ ι), bit I (β ι && γ ι)], ⟨(β ι, γ ι), rfl⟩⟩

def mCols {J : Type} (β : J → Bool) (a : J → Base I) :
    J → {s // s ∈ (Table.M : Table I).tuples I} :=
  fun ι => ⟨![bit I (β ι), a ι, if β ι then a ι else bit I false], by
    cases hb : β ι
    · exact Or.inr ⟨a ι, rfl⟩
    · exact Or.inl ⟨a ι, rfl⟩⟩

section Columns

variable {J : Type} [Fintype J] [DecidableEq J] {𝒜 : Type*} [CStarAlgebra 𝒜]
  {h : (J → Elt I) → Elt I → 𝒜}

theorem col_eq_zero (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k : Fin T.arity) (c : Base I)
    (hc : ∀ s ∈ T.tuples I, s k ≠ c) : h (fun ι => .base ((t ι).1 k)) (.base c) = 0 := by
  classical
  rw [col_eq_sum e hh T t k c]
  exact Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.mp hs).2 (hc s.1 s.2)

theorem col_eq_col (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k k' : Fin T.arity) (c c' : Base I)
    (hiff : ∀ s ∈ T.tuples I, s k = c ↔ s k' = c') :
    h (fun ι => .base ((t ι).1 k)) (.base c) = h (fun ι => .base ((t ι).1 k')) (.base c') := by
  classical
  rw [col_eq_sum e hh T t k c, col_eq_sum e hh T t k' c']
  exact Finset.sum_congr (Finset.filter_congr fun s _ => hiff s.1 s.2) fun _ _ => rfl

open scoped Classical in
theorem col_mul_col (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k k' : Fin T.arity) (c c' : Base I) :
    h (fun ι => .base ((t ι).1 k)) (.base c) * h (fun ι => .base ((t ι).1 k')) (.base c') =
      ∑ s with s.1 k = c ∧ s.1 k' = c', rowFam h T t s := by
  rw [col_eq_sum e hh T t k c, col_eq_sum e hh T t k' c',
    sum_mul_sum_of_orth (rowFam h T t) (rows_idem e hh T t)
      (fun s s' hs => rows_orth e hh T t hs), ← Finset.filter_and]

theorem col_mul_col_eq_col (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k k' k'' : Fin T.arity) (c c' c'' : Base I)
    (hiff : ∀ s ∈ T.tuples I, (s k = c ∧ s k' = c') ↔ s k'' = c'') :
    h (fun ι => .base ((t ι).1 k)) (.base c) * h (fun ι => .base ((t ι).1 k')) (.base c') =
      h (fun ι => .base ((t ι).1 k'')) (.base c'') := by
  classical
  rw [col_mul_col e hh T t k k' c c', col_eq_sum e hh T t k'' c'']
  exact Finset.sum_congr (Finset.filter_congr fun s _ => hiff s.1 s.2) fun _ _ => rfl

theorem col_mul_col_eq (hh : IsQHom false ((B I e).pow J) (B I e) h) (T : Table I)
    (t : J → {s // s ∈ T.tuples I}) (k₁ k₂ k₃ k₄ : Fin T.arity) (c₁ c₂ c₃ c₄ : Base I)
    (hiff : ∀ s ∈ T.tuples I, (s k₁ = c₁ ∧ s k₂ = c₂) ↔ (s k₃ = c₃ ∧ s k₄ = c₄)) :
    h (fun ι => .base ((t ι).1 k₁)) (.base c₁) * h (fun ι => .base ((t ι).1 k₂)) (.base c₂) =
      h (fun ι => .base ((t ι).1 k₃)) (.base c₃) * h (fun ι => .base ((t ι).1 k₄)) (.base c₄) := by
  classical
  rw [col_mul_col e hh T t k₁ k₂ c₁ c₂, col_mul_col e hh T t k₃ k₄ c₃ c₄]
  exact Finset.sum_congr (Finset.filter_congr fun s _ => hiff s.1 s.2) fun _ _ => rfl

end Columns

section Boolean

variable {J : Type} [Fintype J] [DecidableEq J] {𝒜 : Type*} [CStarAlgebra 𝒜]
  {h : (J → Elt I) → Elt I → 𝒜}

theorem Fβ_not_support (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool)
    (c : Base I) (h0 : c ≠ bit I false) (h1 : c ≠ bit I true) :
    h (fun ι => .base (bit I (β ι))) (.base c) = 0 := by
  have k0 : 0 < Table.arity I Table.NOT := by simp [Table.arity]
  exact col_eq_zero e hh .NOT (notCols β) ⟨0, k0⟩ c fun s hs => by
    rcases hs with rfl | rfl
    · exact fun h' => h0 h'.symm
    · exact fun h' => h1 h'.symm

theorem Fβ_eq_not (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool) :
    Fβ h β = h (fun ι => .base (bit I (!β ι))) (.base (bit I false)) := by
  have k0 : 0 < Table.arity I Table.NOT := by simp [Table.arity]
  have k1 : 1 < Table.arity I Table.NOT := by simp [Table.arity]
  exact col_eq_col e hh .NOT (notCols β) ⟨0, k0⟩ ⟨1, k1⟩ (bit I true) (bit I false)
    fun s hs => by
      rcases hs with rfl | rfl
      · exact ⟨fun h' => absurd h'.symm bit_true_ne_false,
          fun h' => absurd h' bit_true_ne_false⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem Fβ_add_not (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool) :
    Fβ h β + Fβ h (fun ι => !β ι) = 1 := by
  classical
  have hnn : Fβ h (fun ι => !β ι) = h (fun ι => .base (bit I (β ι))) (.base (bit I false)) := by
    rw [Fβ_eq_not e hh]
    simp only [Bool.not_not]
  rw [hnn, Fβ, ← sum_base_eq_one e hh (fun ι => bit I (β ι)),
    Finset.sum_eq_add (bit I true) (bit I false) bit_true_ne_false]
  · intro c _ hc
    exact Fβ_not_support e hh β c hc.2 hc.1
  · intro hn
    exact absurd (Finset.mem_univ _) hn
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem Fβ_not (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool) :
    Fβ h (fun ι => !β ι) = 1 - Fβ h β :=
  eq_sub_of_add_eq' (Fβ_add_not e hh β)

theorem Fβ_and (hh : IsQHom false ((B I e).pow J) (B I e) h) (β γ : J → Bool) :
    Fβ h β * Fβ h γ = Fβ h (fun ι => β ι && γ ι) := by
  have k0 : 0 < Table.arity I Table.AND := by simp [Table.arity]
  have k1 : 1 < Table.arity I Table.AND := by simp [Table.arity]
  have k2 : 2 < Table.arity I Table.AND := by simp [Table.arity]
  exact col_mul_col_eq_col e hh .AND (andCols β γ) ⟨0, k0⟩ ⟨1, k1⟩ ⟨2, k2⟩
    (bit I true) (bit I true) (bit I true) fun s hs => by
      obtain ⟨⟨a, b⟩, rfl⟩ := hs
      show (bit I a = bit I true ∧ bit I b = bit I true) ↔ bit I (a && b) = bit I true
      cases a <;> cases b <;> simp [bit]

theorem Fβ_false (hh : IsQHom false ((B I e).pow J) (B I e) h) :
    Fβ h (fun _ => false) = 0 := by
  have h1 : h (fun _ => .base (bit I false)) (.base (bit I false)) = 1 :=
    chain_rigid e hh .zero
  calc Fβ h (fun _ => false) = Fβ h (fun _ => false) * h (fun _ => .base (bit I false))
        (.base (bit I false)) := by rw [h1, mul_one]
    _ = 0 := hh.orth _ fun h' => bit_true_ne_false (Elt.base.inj h')

theorem Fβ_true (hh : IsQHom false ((B I e).pow J) (B I e) h) : Fβ h (fun _ => true) = 1 :=
  chain_rigid e hh .one

theorem Fβ_or (hh : IsQHom false ((B I e).pow J) (B I e) h) (β γ : J → Bool)
    (hdis : ∀ ι, (β ι && γ ι) = false) :
    Fβ h (fun ι => β ι || γ ι) = Fβ h β + Fβ h γ := by
  have h1 : Fβ h (fun ι => β ι || γ ι) = 1 - Fβ h (fun ι => !(β ι || γ ι)) :=
    eq_sub_of_add_eq (Fβ_add_not e hh _)
  have h2 : (fun ι => !(β ι || γ ι)) = fun ι => (!β ι) && (!γ ι) := by
    funext ι
    cases β ι <;> cases γ ι <;> rfl
  have h3 : Fβ h β * Fβ h γ = 0 := by
    rw [Fβ_and e hh, show (fun ι => β ι && γ ι) = fun _ => false from funext hdis,
      Fβ_false e hh]
  rw [h1, h2, ← Fβ_and e hh, Fβ_not e hh, Fβ_not e hh, mul_sub, mul_one, sub_mul, one_mul, h3,
    sub_zero]
  abel

theorem Fβ_eq_sum (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool) :
    Fβ h β = ∑ ι with β ι = true, Qι h ι := by
  have key : ∀ U : Finset J, Fβ h (fun ι => decide (ι ∈ U)) = ∑ ι ∈ U, Qι h ι := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using Fβ_false e hh
    | @insert a U ha ih =>
      have hsplit : (fun ι => decide (ι ∈ insert a U)) =
          fun ι => decide (ι = a) || decide (ι ∈ U) := by
        funext ι
        simp [Finset.mem_insert]
      rw [hsplit, Fβ_or e hh _ _ fun ι => ?_, ih, Finset.sum_insert ha]
      · rfl
      · by_cases hι : ι = a
        · subst hι
          simp [ha]
        · simp [hι]
  have hβ : β = fun ι => decide (ι ∈ Finset.univ.filter fun κ => β κ = true) := by
    funext ι
    simp
  calc Fβ h β = Fβ h (fun ι => decide (ι ∈ Finset.univ.filter fun κ => β κ = true)) := by
        rw [← hβ]
    _ = ∑ ι with β ι = true, Qι h ι := key _

theorem Qι_proj (hh : IsQHom false ((B I e).pow J) (B I e) h) (ι : J) :
    IsStarProjection (Qι h ι) :=
  hh.proj _ _

theorem Qι_idem (hh : IsQHom false ((B I e).pow J) (B I e) h) (ι : J) :
    Qι h ι * Qι h ι = Qι h ι :=
  hh.idem _ _

theorem Qι_orth (hh : IsQHom false ((B I e).pow J) (B I e) h) (ι κ : J) (hικ : ι ≠ κ) :
    Qι h ι * Qι h κ = 0 := by
  rw [Qι, Qι, Fβ_and e hh]
  have hf : (fun x => decide (x = ι) && decide (x = κ)) = fun _ => false := by
    funext x
    by_cases hx : x = ι
    · subst hx
      simp [hικ]
    · simp [hx]
  rw [hf, Fβ_false e hh]

theorem sum_Qι (hh : IsQHom false ((B I e).pow J) (B I e) h) : ∑ ι, Qι h ι = 1 := by
  rw [← Fβ_true e hh, Fβ_eq_sum e hh]
  simp

theorem Qι_commute (hh : IsQHom false ((B I e).pow J) (B I e) h) (a : J → Base I) (ι : J)
    (c : Base I) : Commute (Qι h ι) (h (fun κ => .base (a κ)) (.base c)) := by
  have k0 : 0 < Table.arity I Table.M := by simp [Table.arity]
  have k1 : 1 < Table.arity I Table.M := by simp [Table.arity]
  exact base_commute e hh .M (mCols (fun κ => decide (κ = ι)) a) ⟨0, k0⟩ ⟨1, k1⟩
    (bit I true) c

theorem Fβ_restrict (hh : IsQHom false ((B I e).pow J) (B I e) h) (β : J → Bool)
    (a : J → Base I) (c : Base I) :
    Fβ h β * h (fun κ => .base (a κ)) (.base c) =
      Fβ h β * h (fun κ => .base (if β κ then a κ else bit I false)) (.base c) := by
  have k0 : 0 < Table.arity I Table.M := by simp [Table.arity]
  have k1 : 1 < Table.arity I Table.M := by simp [Table.arity]
  have k2 : 2 < Table.arity I Table.M := by simp [Table.arity]
  exact col_mul_col_eq e hh .M (mCols β a) ⟨0, k0⟩ ⟨1, k1⟩ ⟨0, k0⟩ ⟨2, k2⟩ (bit I true) c
    (bit I true) c fun s hs => by
      rcases hs with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Iff.rfl
      · exact ⟨fun h' => absurd h'.1.symm bit_true_ne_false,
          fun h' => absurd h'.1.symm bit_true_ne_false⟩

theorem Qι_erase (hh : IsQHom false ((B I e).pow J) (B I e) h) (a : J → Base I) (ι : J)
    (c : Base I) :
    Qι h ι * h (fun κ => .base (a κ)) (.base c) = Qι h ι * h (constTuple J (a ι)) (.base c) := by
  have hfun : (fun κ => Elt.base (if decide (κ = ι) then a κ else bit I false)) =
      fun κ => Elt.base (if decide (κ = ι) then a ι else bit I false) := by
    funext κ
    by_cases hκ : κ = ι
    · subst hκ
      rfl
    · simp [hκ]
  have h1 := Fβ_restrict e hh (fun κ => decide (κ = ι)) a c
  have h2 := Fβ_restrict e hh (fun κ => decide (κ = ι)) (fun _ => a ι) c
  rw [hfun] at h1
  exact h1.trans h2.symm

theorem blockEndo_spec (hh : IsQHom false ((B I e).pow J) (B I e) h) (ι : J) :
    CornerEndo I (Qι h ι) (blockEndo h ι) := by
  have hcomm : ∀ w c, Commute (Qι h ι) (h (constTuple J w) (.base c)) :=
    fun w c => Qι_commute e hh (fun _ => w) ι c
  refine ⟨fun w c => (Qι_proj e hh ι).mul (hh.proj _ _) (hcomm w c),
    fun w c => ?_, fun w c => ?_, fun w => ?_, fun κ => ?_, fun T t ht b hb => ?_⟩
  · rw [blockEndo, ← mul_assoc, Qι_idem e hh]
  · rw [blockEndo, mul_assoc, ← (hcomm w c).eq, ← mul_assoc, Qι_idem e hh]
  · have hs : ∑ c, h (constTuple J w) (.base c) = 1 := sum_base_eq_one e hh (fun _ => w)
    simp only [blockEndo]
    rw [← Finset.mul_sum, hs, mul_one]
  · rw [blockEndo, chain_rigid e hh κ, mul_one]
  · simp only [blockEndo]
    rw [prod_ofFn_mul_of_commute (fun _ => Qι h ι) (fun k => h (constTuple J (t k)) (.base (b k)))
      fun _ l => hcomm _ _]
    have h0 := base_forbidden e hh T (fun _ => ⟨t, ht⟩) b hb
    change (List.ofFn fun k => h (constTuple J (t k)) (.base (b k))).prod = 0 at h0
    rw [h0, mul_zero]

theorem h_base_eq_sum (hh : IsQHom false ((B I e).pow J) (B I e) h) (a : J → Base I)
    (c : Base I) : h (fun κ => .base (a κ)) (.base c) = ∑ ι, blockEndo h ι (a ι) c := by
  calc h (fun κ => .base (a κ)) (.base c) = (∑ ι, Qι h ι) * h (fun κ => .base (a κ)) (.base c) := by
        rw [sum_Qι e hh, one_mul]
    _ = ∑ ι, blockEndo h ι (a ι) c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ι _ => Qι_erase e hh a ι c

end Boolean

end B0060.BI
