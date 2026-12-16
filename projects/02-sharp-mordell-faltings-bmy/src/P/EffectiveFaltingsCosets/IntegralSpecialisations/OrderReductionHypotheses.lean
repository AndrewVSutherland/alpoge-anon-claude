module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.GenEquivFin
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FramesCondition_2
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

structure MvPolynomialDenCondition (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace MvPolynomialDenCondition
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : MvPolynomialDenCondition r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def submonoidEndRes (l : Fin (r + 1)) : K := X.W (.inr l)

def valuationInProof_2 (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.submonoidEndRes l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.valuationInProof_2 (X.J s t) t').det

structure OrderReductionHypotheses [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  genEqAdjoin : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, AlgOfSize g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.submonoidEndRes t') = if t = t' then 1 else 0
  bounded : ∀ i b l, Bounded g (X.q i b l)
  hOneIdentity_10 : X.submonoidEndRes X.o = 1
  chartImpl : ∀ b, X.submonoidEndRes b ≠ 0 → (∀ l ∈ X.Λ b, X.submonoidEndRes l ≠ 0) ∧ ∀ i t, X.valuationInProof_2 i t = mvPolynomialDomain (X.Λ b) b X.submonoidEndRes
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.submonoidEndRes j / X.submonoidEndRes b) (X.q i b l)) (X.D t)
  hValueNeZero_12 : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def matrixIdentity_3 (b l : Fin (r + 1)) : K := X.submonoidEndRes l / X.submonoidEndRes b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.matrixIdentity_3 b)) (X.q i b l)

def sizeZMod (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.matrixIdentity_3 b l else X.matrixIdentity_3 b l

def expBound (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.sizeZMod b ε l

def fieldIdentity (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.sizeZMod b ε (φ t)

open Classical in
def NumberFieldDimCondition (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, aevalEqPolynomial (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, aevalEqPolynomial (.inr t) = X.D t

variable {F : Type} [Field F]

def pairInProof_8 (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def filterRange (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (pairInProof_8 x b)) (X.q i b l)

def pairInProof_9 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + pairInProof_8 x b l else pairInProof_8 x b l

def valuationConditionNeZero (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.pairInProof_9 x b ε l

def frameInProof_43 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.pairInProof_9 x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev imLmEqReLm : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := GPointConditionCondition.cardInProof_20 X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def evalEqZero (hX : X.OrderReductionHypotheses g) (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : AbcStatement.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.imLmEqReLm
  x_zero := by simp [GPointConditionCondition.cardInProof_20]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [GPointConditionCondition.cardInProof_20] at h
    | succ b => exact GPointConditionCondition.valueNeZero_312 X.W _ (by simpa [GPointConditionCondition.cardInProof_20] using h)
  hIntermediateFieldEqTop := (GPointConditionCondition.intermediateFieldEqGen X.W).trans hX.genEqAdjoin
  n := Fintype.card (X.U ⊕ X.T)
  aevalEqPolynomial := aevalEqPolynomial.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def cardInProof_19 (hX : X.OrderReductionHypotheses g) (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.evalEqZero hX aevalEqPolynomial).n → Fin ((X.evalEqZero hX aevalEqPolynomial).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def botTop (hX : X.OrderReductionHypotheses g) (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.evalEqZero hX aevalEqPolynomial).n → (X.evalEqZero hX aevalEqPolynomial).K :=
  fun i => X.fieldIdentity b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end MvPolynomialDenCondition

end Corollaries.LogCotangent.FramesCondition_2
