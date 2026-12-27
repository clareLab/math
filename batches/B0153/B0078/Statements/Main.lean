module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0078

open Module Matrix

noncomputable section

abbrev Rep (S : Type*) [CommRing S] (d₀ d₁ : ℕ) := Fin 3 → Matrix (Fin d₁) (Fin d₀) S

namespace Rep

variable {S : Type*} [CommRing S] {d₀ d₁ e₀ e₁ : ℕ}

def act (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (a : Rep ℂ d₀ d₁) : Rep ℂ d₀ d₁ :=
  fun j => (g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) * a j * ((g.1⁻¹ : GL (Fin d₀) ℂ) : Matrix _ _ ℂ)

def Hom (a : Rep ℂ d₀ d₁) (b : Rep ℂ e₀ e₁) :
    Submodule ℂ (Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) where
  carrier := {f | ∀ j, f.2 * a j = b j * f.1}
  add_mem' {f g} hf hg j := by
    change (f.2 + g.2) * a j = b j * (f.1 + g.1)
    rw [Matrix.add_mul, Matrix.mul_add, hf j, hg j]
  zero_mem' j := by simp
  smul_mem' c f hf j := by
    change (c • f.2) * a j = b j * (c • f.1)
    rw [Matrix.smul_mul, Matrix.mul_smul, hf j]

def sum (a : Rep S d₀ d₁) (b : Rep S e₀ e₁) : Rep S (d₀ + e₀) (d₁ + e₁) :=
  fun j => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (a j) 0 0 (b j))

def copies : (k : ℕ) → Rep S d₀ d₁ → Rep S (d₀ * k) (d₁ * k)
  | 0, _ => fun _ => 0
  | k + 1, a => sum (copies k a) a

def map {T : Type*} [CommRing T] (f : S →+* T) (a : Rep S d₀ d₁) : Rep T d₀ d₁ :=
  fun j => (a j).map f

def flat (a : Rep ℂ d₀ d₁) : Fin 3 × Fin d₁ × Fin d₀ → ℂ := fun x => a x.1 x.2.1 x.2.2

end Rep

def zariskiClosure {ι : Type*} (s : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {x | ∀ f : MvPolynomial ι ℂ, (∀ y ∈ s, MvPolynomial.eval y f = 0) → MvPolynomial.eval x f = 0}

def Rep.Degenerates {d₀ d₁ : ℕ} (a b : Rep ℂ d₀ d₁) : Prop :=
  Rep.flat b ∈ zariskiClosure (Rep.flat '' Set.range fun g => Rep.act g a)

def Mblock : Rep ℤ 6 9 := ![
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 0, -2, 0;
     0, 0, 0, 0, 0, -2;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0]]

def Nblock₂ : Rep ℤ 3 6 := ![
  !![1, 0, 0;
     0, 1, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1;
     0, 0, 0],
  !![0, 0, 0;
     1, 0, 0;
     0, 1, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1],
  !![0, 0, -2;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1;
     1, 0, 0;
     0, 1, 0]]

def Nblock₁ : Rep ℤ 9 12 := ![
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1],
  !![0, 0, 0, 0, 0, 0, 0, 0, 5;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 3],
  !![0, 0, 0, 0, 0, -2, 0, 0, 9;
     0, 0, 0, 0, 0, 0, -2, 0, 3;
     0, 0, 0, 0, 0, 0, 0, -2, 1;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 5]]

def M : Rep ℂ 12 18 := (Rep.sum Mblock Mblock).map (Int.castRingHom ℂ)

def N : Rep ℂ 12 18 := (Rep.sum Nblock₁ Nblock₂).map (Int.castRingHom ℂ)

abbrev Pair (S : Type*) [CommRing S] (n : ℕ) := Fin 2 → Matrix (Fin n) (Fin n) S

namespace Pair

variable {S : Type*} [CommRing S] {n m : ℕ}

def Hom (X : Pair ℂ n) (Y : Pair ℂ m) : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) where
  carrier := {F | ∀ i, F * X i = Y i * F}
  add_mem' {F G} hF hG i := by
    change (F + G) * X i = Y i * (F + G); rw [Matrix.add_mul, Matrix.mul_add, hF i, hG i]
  zero_mem' i := by simp
  smul_mem' c F hF i := by
    change (c • F) * X i = Y i * (c • F); rw [Matrix.smul_mul, Matrix.mul_smul, hF i]

def conj (g : GL (Fin n) ℂ) (X : Pair ℂ n) : Pair ℂ n :=
  fun i => (g : Matrix (Fin n) (Fin n) ℂ) * X i * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

def sum (X : Pair S n) (Y : Pair S m) : Pair S (n + m) :=
  fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X i) 0 0 (Y i))

def copies : (k : ℕ) → Pair S n → Pair S (n * k)
  | 0, _ => fun _ => 0
  | k + 1, X => sum (copies k X) X

def flat (X : Pair ℂ n) : Fin 2 × Fin n × Fin n → ℂ := fun x => X x.1 x.2.1 x.2.2

def Degenerates (X Y : Pair ℂ n) : Prop :=
  flat Y ∈ zariskiClosure (flat '' Set.range fun g => conj g X)

def pencil {p q : ℕ} (X : Pair ℂ n) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin n × Fin p) (Fin n × Fin q) ℂ :=
  kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (S 0) + kroneckerMap (· * ·) (X 0) (S 1) +
    kroneckerMap (· * ·) (X 1) (S 2)

def shift (c : ℂ) (X : Pair ℂ n) : Pair ℂ n := ![X 0 + c • 1, X 1]

end Pair

abbrev EncIdx (d₀ d₁ : ℕ) : Type := Fin d₀ ⊕ (Fin d₀ ⊕ (Fin d₀ ⊕ Fin d₁))

def encIdx (d₀ d₁ : ℕ) : Fin (d₀ + (d₀ + (d₀ + d₁))) ≃ EncIdx d₀ d₁ :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))

def encFirst {S : Type*} [CommRing S] (d₀ d₁ : ℕ) : Matrix (EncIdx d₀ d₁) (EncIdx d₀ d₁) S :=
  Matrix.diagonal fun k => match k with
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 2
    | .inr (.inr (.inr _)) => 3

def encSecond {S : Type*} [CommRing S] {d₀ d₁ : ℕ} (Y : Rep S d₀ d₁) :
    Matrix (EncIdx d₀ d₁) (EncIdx d₀ d₁) S :=
  Matrix.of fun r c => match r, c with
    | .inr (.inl b), .inl a => if b = a then 1 else 0
    | .inr (.inr (.inl b)), .inr (.inl a) => if b = a then 1 else 0
    | .inr (.inr (.inr d)), .inl a => Y 0 d a
    | .inr (.inr (.inr d)), .inr (.inl a) => Y 1 d a
    | .inr (.inr (.inr d)), .inr (.inr (.inl a)) => Y 2 d a
    | _, _ => 0

def enc {S : Type*} [CommRing S] {d₀ d₁ : ℕ} (Y : Rep S d₀ d₁) :
    Pair S (d₀ + (d₀ + (d₀ + d₁))) :=
  ![(encFirst d₀ d₁).submatrix (encIdx d₀ d₁) (encIdx d₀ d₁),
    (encSecond Y).submatrix (encIdx d₀ d₁) (encIdx d₀ d₁)]

def A : Pair ℂ 54 := enc M

def B : Pair ℂ 54 := enc N

abbrev Vertex (W : Type) := Option (Option W)

def src {W B : Type} (s' : B → Vertex W) : Fin 3 ⊕ B → Vertex W := Sum.elim (fun _ => none) s'

def tgt {W B : Type} (t' : B → Vertex W) : Fin 3 ⊕ B → Vertex W :=
  Sum.elim (fun _ => some none) t'

abbrev QRep {W B : Type} (s' t' : B → Vertex W) (d : Vertex W → ℕ) :=
  ∀ α : Fin 3 ⊕ B, Matrix (Fin (d (tgt t' α))) (Fin (d (src s' α))) ℂ

namespace QRep

variable {W B : Type} {s' t' : B → Vertex W} {d e : Vertex W → ℕ}

def act (g : ∀ w, GL (Fin (d w)) ℂ) (X : QRep s' t' d) : QRep s' t' d :=
  fun α => (g (tgt t' α) : Matrix (Fin (d (tgt t' α))) (Fin (d (tgt t' α))) ℂ) * X α *
    (((g (src s' α))⁻¹ : GL (Fin (d (src s' α))) ℂ) : Matrix (Fin (d (src s' α)))
      (Fin (d (src s' α))) ℂ)

def Hom (X : QRep s' t' d) (Y : QRep s' t' e) :
    Submodule ℂ (∀ w, Matrix (Fin (e w)) (Fin (d w)) ℂ) where
  carrier := {f | ∀ α, f (tgt t' α) * X α = Y α * f (src s' α)}
  add_mem' {f g} hf hg α := by
    change (f (tgt t' α) + g (tgt t' α)) * X α = Y α * (f (src s' α) + g (src s' α))
    rw [Matrix.add_mul, Matrix.mul_add, hf α, hg α]
  zero_mem' α := by simp
  smul_mem' c f hf α := by
    change (c • f (tgt t' α)) * X α = Y α * (c • f (src s' α))
    rw [Matrix.smul_mul, Matrix.mul_smul, hf α]

def sum (X : QRep s' t' d) (Z : QRep s' t' e) : QRep s' t' (d + e) :=
  fun α => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X α) 0 0 (Z α))

def copies : (k : ℕ) → QRep s' t' d → QRep s' t' (fun w => d w * k)
  | 0, _ => fun _ => 0
  | k + 1, X => sum (copies k X) X

def flat (X : QRep s' t' d) : (Σ α : Fin 3 ⊕ B, Fin (d (tgt t' α)) × Fin (d (src s' α))) → ℂ :=
  fun x => X x.1 x.2.1 x.2.2

def Degenerates (X Y : QRep s' t' d) : Prop :=
  flat Y ∈ zariskiClosure (flat '' Set.range fun g => act g X)

def dim (d₀ d₁ : ℕ) : Vertex W → ℕ
  | none => d₀
  | some none => d₁
  | some (some _) => 0

def ext (s' t' : B → Vertex W) {d₀ d₁ : ℕ} (Y : Rep ℂ d₀ d₁) : QRep s' t' (dim d₀ d₁)
  | .inl j => Y j
  | .inr _ => 0

end QRep

def twistIdx (d₀ d₁ : ℕ) : Fin (3 * d₀ + 3 * d₁) ≃ (Fin 3 × Fin d₀) ⊕ (Fin 3 × Fin d₁) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

def twistBlock (Q : Matrix (Fin 3) (Fin 3) ℂ) {d₀ d₁ : ℕ} (Y : Rep ℂ d₀ d₁) :
    Fin 3 → Matrix ((Fin 3 × Fin d₀) ⊕ (Fin 3 × Fin d₁)) ((Fin 3 × Fin d₀) ⊕ (Fin 3 × Fin d₁)) ℂ :=
  ![1, Matrix.fromBlocks (Matrix.diagonal fun p => ((p.1 : ℕ) : ℂ)) 0 0
      (Matrix.diagonal fun p => ((p.1 : ℕ) : ℂ)),
    Matrix.fromBlocks (kroneckerMap (· * ·) Q 1) 0
      (Matrix.of fun p q => if p.1 = q.1 then Y p.1 p.2 q.2 else 0) (kroneckerMap (· * ·) Q 1)]

def Rep.twist (Q : Matrix (Fin 3) (Fin 3) ℂ) {d₀ d₁ : ℕ} (Y : Rep ℂ d₀ d₁) :
    Rep ℂ (3 * d₀ + 3 * d₁) (3 * d₀ + 3 * d₁) :=
  fun j => (twistBlock Q Y j).submatrix (twistIdx d₀ d₁) (twistIdx d₀ d₁)

namespace MatRep

variable {A : Type*} [Ring A] [Algebra ℂ A] {n m c : ℕ}

def Hom (ρ : A → Matrix (Fin n) (Fin n) ℂ) (σ : A → Matrix (Fin m) (Fin m) ℂ) :
    Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) where
  carrier := {f | ∀ a, f * ρ a = σ a * f}
  add_mem' {f g} hf hg a := by
    change (f + g) * ρ a = σ a * (f + g); rw [Matrix.add_mul, Matrix.mul_add, hf a, hg a]
  zero_mem' a := by simp
  smul_mem' r f hf a := by
    change (r • f) * ρ a = σ a * (r • f); rw [Matrix.smul_mul, Matrix.mul_smul, hf a]

def sum (ρ : A → Matrix (Fin n) (Fin n) ℂ) (σ : A → Matrix (Fin m) (Fin m) ℂ) :
    A → Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
  fun a => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (ρ a) 0 0 (σ a))

def copies : (k : ℕ) → (A → Matrix (Fin n) (Fin n) ℂ) → A → Matrix (Fin (n * k)) (Fin (n * k)) ℂ
  | 0, _ => fun _ => 0
  | k + 1, ρ => sum (copies k ρ) ρ

def conj (g : GL (Fin n) ℂ) (ρ : A → Matrix (Fin n) (Fin n) ℂ) : A → Matrix (Fin n) (Fin n) ℂ :=
  fun a => (g : Matrix (Fin n) (Fin n) ℂ) * ρ a * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

def flat (ρ : A → Matrix (Fin n) (Fin n) ℂ) : A × Fin n × Fin n → ℂ := fun x => ρ x.1 x.2.1 x.2.2

def Degenerates (ρ σ : A → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  flat σ ∈ zariskiClosure (flat '' Set.range fun g => conj g ρ)

def Factors (C : A → Matrix (Fin c) (Fin c) ℂ) (ρ : A → Matrix (Fin n) (Fin n) ℂ)
    (σ : A → Matrix (Fin m) (Fin m) ℂ) (f : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → Matrix (Fin m) (Fin c) ℂ) (h : Fin r → Matrix (Fin c) (Fin n) ℂ),
    (∀ i, g i ∈ Hom C σ) ∧ (∀ i, h i ∈ Hom ρ C) ∧ f = ∑ i, g i * h i

end MatRep

def blockIdx (p q d₀ d₁ : ℕ) : Fin (p * d₀ + q * d₁) ≃ (Fin p × Fin d₀) ⊕ (Fin q × Fin d₁) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

structure ExactFunctor (A : Type*) [Ring A] [Algebra ℂ A] where
  p : ℕ
  q : ℕ
  P : A →ₐ[ℂ] Matrix (Fin p) (Fin p) ℂ
  Q : A →ₐ[ℂ] Matrix (Fin q) (Fin q) ℂ
  R : Fin 3 → A →ₗ[ℂ] Matrix (Fin q) (Fin p) ℂ
  map_mul : ∀ j a b, R j (a * b) = Q a * R j b + R j a * P b

namespace ExactFunctor

variable {A : Type*} [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {d₀ d₁ e₀ e₁ : ℕ}

def obj (U : Rep ℂ d₀ d₁) :
    A → Matrix (Fin (E.p * d₀ + E.q * d₁)) (Fin (E.p * d₀ + E.q * d₁)) ℂ :=
  fun a => (Matrix.fromBlocks (kroneckerMap (· * ·) (E.P a) (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) 0
    (∑ j, kroneckerMap (· * ·) (E.R j a) (U j))
    (kroneckerMap (· * ·) (E.Q a) (1 : Matrix (Fin d₁) (Fin d₁) ℂ))).submatrix
    (blockIdx E.p E.q d₀ d₁) (blockIdx E.p E.q d₀ d₁)

def map (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    Matrix (Fin (E.p * e₀ + E.q * e₁)) (Fin (E.p * d₀ + E.q * d₁)) ℂ :=
  (Matrix.fromBlocks (kroneckerMap (· * ·) (1 : Matrix (Fin E.p) (Fin E.p) ℂ) g.1) 0 0
    (kroneckerMap (· * ·) (1 : Matrix (Fin E.q) (Fin E.q) ℂ) g.2)).submatrix
    (blockIdx E.p E.q e₀ e₁) (blockIdx E.p E.q d₀ d₁)

def IsControlled {c : ℕ} (C : A → Matrix (Fin c) (Fin c) ℂ) : Prop :=
  ∀ {d₀ d₁ e₀ e₁ : ℕ} (U : Rep ℂ d₀ d₁) (V : Rep ℂ e₀ e₁) (f : Matrix (Fin (E.p * e₀ + E.q * e₁))
    (Fin (E.p * d₀ + E.q * d₁)) ℂ), f ∈ MatRep.Hom (E.obj U) (E.obj V) →
    ∃! g, g ∈ Rep.Hom U V ∧ MatRep.Factors C (E.obj U) (E.obj V) (f - E.map g)

end ExactFunctor

end

namespace Statements

/-- R0171 Hom order without stable degeneration for the 3-Kronecker quiver: the complex
  representations M and N of the 3-Kronecker quiver of dimension vector (12, 18) given by explicit
  integer arrow matrices satisfy dim Hom(X, M) ≤ dim Hom(X, N) and dim Hom(M, X) ≤ dim Hom(N, X) for
  every finite-dimensional representation X, and for every k ≥ 1 and every finite-dimensional
  representation Z, M^⊕k ⊕ Z does not degenerate to N^⊕k ⊕ Z -/
def HomOrderWithoutStableDegeneration : Prop :=
  (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁), finrank ℂ (Rep.Hom X M) ≤ finrank ℂ (Rep.Hom X N)) ∧
  (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁), finrank ℂ (Rep.Hom M X) ≤ finrank ℂ (Rep.Hom N X)) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁),
    ¬ Rep.Degenerates ((M.copies k).sum Z) ((N.copies k).sum Z)

/-- R0172 Hom order and pencil ranks without stable degeneration for pairs of matrices under
  simultaneous similarity: for M and N as in R0171 and the pairs A = (D, E_M) and B = (D, E_N) of
  operators on V₀ ⊕ V₀ ⊕ V₀ ⊕ V₁ (V₀ = ℂ¹², V₁ = ℂ¹⁸) with D(a, b, c, d) = (0, b, 2c, 3d) and E_Y(a,
  b, c, d) = (0, a, b, Y₀a + Y₁b + Y₂c) for a representation Y = (Y₀, Y₁, Y₂), dim Hom(X, A) ≤ dim
  Hom(X, B) and dim Hom(A, X) ≤ dim Hom(B, X) for every pair X of complex n × n matrices, rank(I ⊗
  S₀ + D ⊗ S₁ + E_N ⊗ S₂) ≤ rank(I ⊗ S₀ + D ⊗ S₁ + E_M ⊗ S₂) for all complex p × q matrices S₀, S₁,
  S₂, and for every k ≥ 1 and every pair Z, B^⊕k ⊕ Z is not in the Zariski closure of the
  simultaneous similarity orbit of A^⊕k ⊕ Z -/
def PairsHomOrderWithoutStableDegeneration : Prop :=
  (∀ {n : ℕ} (X : Pair ℂ n), finrank ℂ (Pair.Hom X A) ≤ finrank ℂ (Pair.Hom X B)) ∧
  (∀ {n : ℕ} (X : Pair ℂ n), finrank ℂ (Pair.Hom A X) ≤ finrank ℂ (Pair.Hom B X)) ∧
  (∀ {p q : ℕ} (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ),
    (Pair.pencil B S).rank ≤ (Pair.pencil A S).rank) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : Pair ℂ z),
    ¬ Pair.Degenerates ((A.copies k).sum Z) ((B.copies k).sum Z)

/-- R0173 The pair of R0171 degenerates with varying catalysts, and no monotone additive function
  separates it: for M and N as in R0171 there are pairwise non-isomorphic complex representations
  C₀, C₁, … of the 3-Kronecker quiver of dimension vector (7, 10) such that M^⊕k ⊕ C₀ degenerates to
  N^⊕k ⊕ C_k for every k ≥ 0, and v(N) ≤ v(M) for every function v ≥ 0 from finite-dimensional
  representations to ℝ that is additive on direct sums and satisfies v(Y) ≤ v(X) whenever X
  degenerates to Y -/
def CatalyticDegenerations : Prop :=
  (∃ C : ℕ → Rep ℂ 7 10,
    (∀ k : ℕ, Rep.Degenerates ((M.copies k).sum (C 0)) ((N.copies k).sum (C k))) ∧
    ∀ i k : ℕ, 1 ≤ k → ∀ g, Rep.act g (C i) ≠ C (i + k)) ∧
  ∀ v : ∀ {d₀ d₁ : ℕ}, Rep ℂ d₀ d₁ → ℝ,
    (∀ {d₀ d₁ : ℕ} (x : Rep ℂ d₀ d₁), 0 ≤ v x) →
    (∀ {d₀ d₁ e₀ e₁ : ℕ} (x : Rep ℂ d₀ d₁) (y : Rep ℂ e₀ e₁), v (x.sum y) = v x + v y) →
    (∀ {d₀ d₁ : ℕ} (x y : Rep ℂ d₀ d₁), Rep.Degenerates x y → v y ≤ v x) → v N ≤ v M

/-- R0174 Hom order without stable degeneration for every quiver with three arrows from one vertex
  to another: for every quiver, with any sets of vertices and arrows, with three arrows a₀, a₁, a₂
  from a vertex u to a vertex v ≠ u and M̃, Ñ the representations equal to M, N of R0171 at u, v and
  along a₀, a₁, a₂ and zero elsewhere, dim Hom(X, M̃) ≤ dim Hom(X, Ñ) and dim Hom(M̃, X) ≤ dim
  Hom(Ñ, X) for every representation X with finite-dimensional complex spaces at the vertices, and
  for every k ≥ 1 and every such representation Z, M̃^⊕k ⊕ Z does not degenerate to Ñ^⊕k ⊕ Z -/
def ThreeArrowQuivers : Prop :=
  ∀ {W B : Type} (s' t' : B → Vertex W),
    (∀ {e : Vertex W → ℕ} (X : QRep s' t' e),
      finrank ℂ (QRep.Hom X (QRep.ext s' t' M)) ≤ finrank ℂ (QRep.Hom X (QRep.ext s' t' N))) ∧
    (∀ {e : Vertex W → ℕ} (X : QRep s' t' e),
      finrank ℂ (QRep.Hom (QRep.ext s' t' M) X) ≤ finrank ℂ (QRep.Hom (QRep.ext s' t' N) X)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : Vertex W → ℕ} (Z : QRep s' t' z),
      ¬ QRep.Degenerates (((QRep.ext s' t' M).copies k).sum Z)
        (((QRep.ext s' t' N).copies k).sum Z)

/-- R0175 Matrix pairs with Hom order and pencil ranks and without stable degeneration that agree on
  any finite list of Hom tests: for D, E_M and E_N as in R0172 and every finite list T₁, …, T_m of
  pairs of square complex matrices there is a natural number c such that A = (D + cI, E_M) and B =
  (D + cI, E_N) satisfy dim Hom(X, A) ≤ dim Hom(X, B) and dim Hom(A, X) ≤ dim Hom(B, X) for every
  pair X of complex n × n matrices, rank(I ⊗ S₀ + (D + cI) ⊗ S₁ + E_N ⊗ S₂) ≤ rank(I ⊗ S₀ + (D + cI)
  ⊗ S₁ + E_M ⊗ S₂) for all complex p × q matrices S₀, S₁, S₂, dim Hom(T_l, A) = dim Hom(T_l, B) and
  dim Hom(A, T_l) = dim Hom(B, T_l) for every l, and for every k ≥ 1 and every pair Z, B^⊕k ⊕ Z is
  not in the Zariski closure of the simultaneous similarity orbit of A^⊕k ⊕ Z -/
def ShiftedPairsAgreeOnFiniteTests : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℕ) (T : ∀ l, Pair ℂ (t l)), ∃ c : ℕ,
    (∀ {n : ℕ} (X : Pair ℂ n),
      finrank ℂ (Pair.Hom X (A.shift c)) ≤ finrank ℂ (Pair.Hom X (B.shift c))) ∧
    (∀ {n : ℕ} (X : Pair ℂ n),
      finrank ℂ (Pair.Hom (A.shift c) X) ≤ finrank ℂ (Pair.Hom (B.shift c) X)) ∧
    (∀ {p q : ℕ} (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ),
      (Pair.pencil (B.shift c) S).rank ≤ (Pair.pencil (A.shift c) S).rank) ∧
    (∀ l, finrank ℂ (Pair.Hom (T l) (A.shift c)) = finrank ℂ (Pair.Hom (T l) (B.shift c)) ∧
      finrank ℂ (Pair.Hom (A.shift c) (T l)) = finrank ℂ (Pair.Hom (B.shift c) (T l))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : Pair ℂ z),
      ¬ Pair.Degenerates (((A.shift c).copies k).sum Z) (((B.shift c).copies k).sum Z)

/-- R0176 Representations of the 3-Kronecker quiver with Hom order and without stable degeneration
  that agree on any finite list of Hom tests: for M and N as in R0171 and every finite list T₁, …,
  T_m of finite-dimensional complex representations there is a complex 3 × 3 matrix Q with nonzero
  off-diagonal entries such that, writing Y^Q for the representation with (ℂ³ ⊗ ℂ^d₀) ⊕ (ℂ³ ⊗ ℂ^d₁)
  at both vertices and arrows I, diag(0, 1, 2) ⊗ I and [[Q ⊗ I, 0], [diag(Y₀, Y₁, Y₂), Q ⊗ I]] for a
  representation Y = (Y₀, Y₁, Y₂) of dimension vector (d₀, d₁), dim Hom(X, M^Q) ≤ dim Hom(X, N^Q)
  and dim Hom(M^Q, X) ≤ dim Hom(N^Q, X) for every finite-dimensional representation X, dim Hom(T_l,
  M^Q) = dim Hom(T_l, N^Q) and dim Hom(M^Q, T_l) = dim Hom(N^Q, T_l) for every l, and for every k ≥
  1 and every finite-dimensional representation Z, (M^Q)^⊕k ⊕ Z does not degenerate to (N^Q)^⊕k ⊕ Z
  -/
def KroneckerAgreeOnFiniteTests : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℕ × ℕ) (T : ∀ l, Rep ℂ (t l).1 (t l).2),
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, i ≠ j → Q i j ≠ 0) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom X (M.twist Q)) ≤ finrank ℂ (Rep.Hom X (N.twist Q))) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom (M.twist Q) X) ≤ finrank ℂ (Rep.Hom (N.twist Q) X)) ∧
      (∀ l, finrank ℂ (Rep.Hom (T l) (M.twist Q)) = finrank ℂ (Rep.Hom (T l) (N.twist Q)) ∧
        finrank ℂ (Rep.Hom (M.twist Q) (T l)) = finrank ℂ (Rep.Hom (N.twist Q) (T l))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁),
        ¬ Rep.Degenerates (((M.twist Q).copies k).sum Z) (((N.twist Q).copies k).sum Z)

/-- R0177 Modules with Hom order and without stable degeneration that agree on any finite list of
  Hom tests, over every finite-dimensional algebra with a finitely controlled functor from
  representations of the 3-Kronecker quiver: let A be a finite-dimensional complex algebra, E a
  functor from finite-dimensional complex representations of the 3-Kronecker quiver to A-modules
  with E(U) = (ℂ^p ⊗ ℂ^d₀) ⊕ (ℂ^q ⊗ ℂ^d₁) for a representation U = (U₀, U₁, U₂) of dimension vector
  (d₀, d₁), on which a ∈ A acts by [[F(a) ⊗ I, 0], [Σⱼ Rⱼ(a) ⊗ Uⱼ, G(a) ⊗ I]] for algebra
  homomorphisms F: A → M_p(ℂ), G: A → M_q(ℂ) and linear maps Rⱼ: A → M_{q×p}(ℂ) with Rⱼ(ab) =
  G(a)Rⱼ(b) + Rⱼ(a)F(b), and on morphisms by g ↦ (I ⊗ g₀) ⊕ (I ⊗ g₁), and C a finite-dimensional
  A-module controlling E, that is, for every homomorphism f: E(U) → E(V) there is exactly one g ∈
  Hom(U, V) such that f − E(g) is a sum of homomorphisms factoring through C; then for every finite
  list T₁, …, T_m of finite-dimensional A-modules there is Q as in R0176 such that X = E(M^Q) and Y
  = E(N^Q) satisfy dim Hom(S, X) ≤ dim Hom(S, Y) and dim Hom(X, S) ≤ dim Hom(Y, S) for every
  finite-dimensional A-module S, dim Hom(T_l, X) = dim Hom(T_l, Y) and dim Hom(X, T_l) = dim Hom(Y,
  T_l) for every l, and for every k ≥ 1 and every finite-dimensional A-module Z, X^⊕k ⊕ Z does not
  degenerate to Y^⊕k ⊕ Z -/
def ControlledWildAlgebras : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (E : ExactFunctor A) {c : ℕ}
    (C : A →ₐ[ℂ] Matrix (Fin c) (Fin c) ℂ), E.IsControlled ⇑C →
  ∀ (m : ℕ) (t : Fin m → ℕ) (T : ∀ l, A →ₐ[ℂ] Matrix (Fin (t l)) (Fin (t l)) ℂ),
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (X Y : A →ₐ[ℂ] Matrix (Fin (E.p * (3 * 12 + 3 * 18) +
      E.q * (3 * 12 + 3 * 18))) (Fin (E.p * (3 * 12 + 3 * 18) + E.q * (3 * 12 + 3 * 18))) ℂ),
    (∀ i j, i ≠ j → Q i j ≠ 0) ∧ ⇑X = E.obj (M.twist Q) ∧ ⇑Y = E.obj (N.twist Q) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑S ⇑X) ≤ finrank ℂ (MatRep.Hom ⇑S ⇑Y)) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑X ⇑S) ≤ finrank ℂ (MatRep.Hom ⇑Y ⇑S)) ∧
    (∀ l, finrank ℂ (MatRep.Hom ⇑(T l) ⇑X) = finrank ℂ (MatRep.Hom ⇑(T l) ⇑Y) ∧
      finrank ℂ (MatRep.Hom ⇑X ⇑(T l)) = finrank ℂ (MatRep.Hom ⇑Y ⇑(T l))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : A →ₐ[ℂ] Matrix (Fin z) (Fin z) ℂ),
      ¬ MatRep.Degenerates (MatRep.sum (MatRep.copies k ⇑X) ⇑Z)
        (MatRep.sum (MatRep.copies k ⇑Y) ⇑Z)

end Statements

end B0078
