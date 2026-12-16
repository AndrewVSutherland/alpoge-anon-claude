module

public import P.AbcPolynomialMethod.GeneralPosition.TightAtom
public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import P.AbcPolynomialMethod.NumberFieldAbcTriples.CoprimeRadicalCondition

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

abbrev logBound_114 (R : UltrafilterFilterAtTopUniformOnData) (n : ℕ) : UltrafilterFilterAtTopUniformOnData := { R with n := n }

structure notInPrime (R : UltrafilterFilterAtTopUniformOnData) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  isRelPrimeBind : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  idealMembership : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure FinValuationSubringDepthAtomData (R : UltrafilterFilterAtTopUniformOnData) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 < (valuationSubringInProof.fin (u f)).depth R
  disjointSpan : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))

attribute [instance] FinValuationSubringDepthAtomData.fin

def FrameElimCondition.τ (k : FrameElimCondition) : Fin 7 → ℝ≥0 := ![k.hZeroGe, k.signType_3, k.hZeroGe, k.signType_3, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : Pt uniformOnInProof := ![coeffEqSupport a, coeffEqSupport b, 0, 0, 0, 0, 0]
def z₂ : Pt uniformOnInProof := ![coeffEqSupport a, coeffEqSupport b, coeffEqSupport a, coeffEqSupport b, 0, 0, 0]
def valuationSubringValuation (u u' : ℕ → ℕ) : Pt uniformOnInProof := ![coeffEqSupport a, coeffEqSupport b, 0, 0, coeffEqSupport u, coeffEqSupport u', coeffEqSupport u]
def toSubmoduleInProof (u : ℕ → ℕ) : Pt uniformOnInProof := ![coeffEqSupport a, coeffEqSupport b, coeffEqSupport a, coeffEqSupport b, 0, 0, coeffEqSupport u]
end Points

abbrev submoduleInProof_290 (V : Type) := submoduleInProof_6 (IhCases V) × submoduleInProof_6 (IhCases V)

namespace FrameElimCondition
variable (k : FrameElimCondition) {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : submoduleInProof_6 (IhCases (Pt uniformOnInProof)) := .atom (.t (z₁ a b) ackMembership (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : submoduleInProof_6 (IhCases (Pt uniformOnInProof)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def submoduleInProof_289 (F : FinValuationSubringDepthAtomData R k.r₀ a b c) (f : F.ι) : List (submoduleInProof_290 (Pt uniformOnInProof)) :=
  let z := valuationSubringValuation a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z ackMembership (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z ackMembership (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z ackMembership (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def submoduleInProof_316 (a b c : ℕ → ℕ) (v : Fin 3) : List (submoduleInProof_290 (Pt uniformOnInProof)) :=
  let z := toSubmoduleInProof a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) ackMembership (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def mvPolynomialLeCard (F : FinValuationSubringDepthAtomData R k.r₀ a b c) : List (submoduleInProof_290 (Pt uniformOnInProof)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.submoduleInProof_289 F)) ++ k.submoduleInProof_316 a b c 1 ++ k.submoduleInProof_316 a b c 2
def algebraMapMemEval (a b : ℕ → ℕ) : submoduleInProof_290 (Pt uniformOnInProof) := (k.S₂ a b, up _ k.k₂)
structure SignTypeAtomData : Prop where
  θ : 0 < k.θ
  hZeroGe : 0 < k.hZeroGe ∧ k.hZeroGe ≤ 1
  signType_3 : 1 / 2 < k.signType_3 ∧ k.signType_3 ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end FrameElimCondition

def IhCases.IntegralIdentityLogCondition (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0) : IhCases (Pt uniformOnInProof) → Prop
  | .t z _ _ => PrimePowerModules.IntegralIdentityLogCondition R τ z
  | .c _ _ => True

def TightValInvCornerData.ev {X : matrixInProof_7} {R : UltrafilterFilterAtTopUniformOnData} {τ} (W : TightValInvCornerData X R τ) (s : UltrafilterTendstoAtTopRepData) (x : submoduleInProof_6 (IhCases (Pt uniformOnInProof))) : W.𝔏 :=
  (x.accCard (s.S R.n)).eval W.val

end ArithmeticProofFramework.PrimePowerModules
