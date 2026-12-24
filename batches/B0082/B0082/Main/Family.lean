module

public import B0082.Network.Counting
public import B0082.Network.Girth
public import B0082.Network.Component

@[expose] public section

namespace B0082

open B0073 B0073.Network

theorem log_four_mul_pow_le {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Real.log (4 * q ^ n) ≤ 3 + n * Real.log q := by
  rw [Real.log_mul (by norm_num) (pow_pos hq n).ne', Real.log_pow]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  linarith

theorem exists_component_family {p : ℕ} (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p),
      Fintype.card K = p ^ (2 * Nat.clog p 5) ∧
      ∀ m : ℕ, 3 ≤ m → ∃ N : Network, N.IsSimple ∧ N.underlyingGraph.Connected ∧
        (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧ (∀ v, N.degree v ≤ (p ^ Nat.clog p 5) ^ 2) ∧
        0 < Fintype.card N.S ∧
        Fintype.card N.E ≤ (Fintype.card K * Fintype.card K + 1) * Fintype.card N.S ∧
        Fintype.card N.V ≤ 4 * Fintype.card K ^ (4 * m) ∧
        (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
          IsCycle N.augmentedEnds c v → m ≤ n + 1) ∧ N.CertifiesRate K 1 1 := by
  have := Fact.mk hp
  set c := Nat.clog p 5
  set h := p ^ c with hhdef
  have hp1 : 1 < p := hp.one_lt
  have hh5 : 5 ≤ h := Nat.le_pow_clog hp1 5
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hhdef, hc, pow_zero] at hh5
    omega
  have hh : 0 < h := by omega
  let : Fintype (GaloisField p (2 * c)) := Fintype.ofFinite _
  set F := GaloisField p (2 * c)
  have hcardp : Fintype.card F = p ^ (2 * c) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * c) (by omega)]
  have hcard : Fintype.card F = h * h := by
    rw [hcardp, hhdef, ← pow_add]
    ring_nf
  have hF : IsFrobeniusInvolution F h :=
    { pos := hh
      mul_self_eq_card := hcard.symm
      add_pow := fun a b => add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
      add_pow_mvPolynomial := fun a b => add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
      add_pow_card_pow := fun k a b => by
        rw [hcard, hhdef, ← pow_add, ← pow_mul]
        exact add_pow_char_pow (x := a) (y := b) (p := p) (n := (c + c) * k)
      pow_pow := fun a => by rw [← pow_mul, ← hcard, FiniteField.pow_card] }
  have hd : 2 * (2 * h) < Fintype.card F - 1 := by
    rw [hcard]
    have : 5 * h ≤ h * h := Nat.mul_le_mul_right h hh5
    omega
  refine ⟨F, inferInstance, inferInstance, inferInstance, hcardp, fun m hm => ?_⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have := Fintype.ofFinite (CongruenceElement F m)
  have hcert := tannerNetwork_certifiesRate (m := m) hF hd
  have hE := card_tannerEdge_le (m := m) hF.add_pow hh hF.pow_pow
  have hV : Nonempty (tannerNetwork F m h).V := ⟨Sum.inl (QuotientGroup.mk 1)⟩
  obtain ⟨Q, hQ, hS, hconn, hEQ, hSQ⟩ :=
    (tannerNetwork F m h).exists_component_card_le hcert one_pos
      (Fintype.card F * Fintype.card F + 1) hE tannerNetwork_exists_incident hV
  set N' := (tannerNetwork F m h).restrict Q hQ hS
  have hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → N'.E ⊕ N'.S) (v : Fin (n + 1) → N'.V),
      IsCycle N'.augmentedEnds c v → m ≤ n + 1 := by
    intro n' c' v' hc'
    have := Network.isCycle_restrict hc'
    rw [tannerNetwork_augmentedEnds] at this
    exact cycle_length_ge hF.add_pow hh _ _ this
  have hVle : Fintype.card N'.V ≤ 4 * Fintype.card F ^ (4 * m) :=
    ((tannerNetwork F m h).card_restrict_V_le).trans card_tannerVertex_le
  refine ⟨N', Network.restrict_isSimple (tannerNetwork_isSimple hF.add_pow hh), hconn,
    fun _ => rfl, Network.restrict_hasLeafTerminals tannerNetwork_hasLeafTerminals, fun v => ?_,
    hSQ, hEQ, hVle, hcyc, Network.certifiesRate_restrict hcert⟩
  rw [Network.degree_restrict, sq, hF.mul_self_eq_card]
  exact tannerNetwork_degree_le hF.add_pow hh v.1

end B0082
