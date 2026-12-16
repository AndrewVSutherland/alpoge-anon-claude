module
public import P.SmallPlaneModels.BranchClasses.Small
public import P.SmallPlaneModels.AdmissibleFamilies.IsHomogeneousEvalCondition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

def raiseInProof {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def RaiseCondition {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (raiseInProof (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / raiseInProof (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def PivotSecondPowerLcInvData.evalIff (c : PivotSecondPowerLcInvData s ψ φ) {R : Type} [CommRing R] (q computableGt_4 : R) (f : φ) : BranchCarrierCarrier s.σ.g → R
  | .inl i => if i = c.twoLePivot then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else computableGt_4 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def BasisBranchData.rangeLagrangeLog (s : BasisBranchData) : ℝ :=
  rangeLagrange s.logInProof_14 * 2 ^ (s.σ.irredInProof * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) + (s.β.r + 2)

namespace PairHeightOneSpectrumRangeLaData

variable (C : PairHeightOneSpectrumRangeLaData la X e)

structure LamHmarkedLePowBoundRaiseData (lam : BranchCarrier s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  hmarkedLe : 2 ≤ U
  powBoundInProof_21 : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  largeImpl : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lamLeExp : ∀ i, lam i ≤ (q : ℝ) ^ A
  mvPolynomialInProof_4 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure LamHeightOneSpectrumInfinitePlace (c : PivotSecondPowerLcInvData s ψ φ) (lam : BranchCarrier s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  heightOneSpectrum_18 : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  infinitePlaceInProof_9 : InfinitePlace X.F → φ
  hmarkedLe : 2 ≤ U
  powBoundInProof_21 : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lamLeExp : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  mvPolynomialInProof_4 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  hLamLeExp : lam c.twoLePivot ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, heightOneSpectrum_18 l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  supportLeLog : ∀ l ∈ X.S, ∃ f, heightOneSpectrum_18 l = .inr f ∧ c.ε f = 0 ∧ c.setInProof f = C.finitePlace_5 l ∧
    RaiseCondition (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (infinitePlaceInProof_9 v) = 1 ∧ c.setInProof (infinitePlaceInProof_9 v) = C.cardInProof_35 v ∧
    RaiseCondition v.1 (U : X.F)⁻¹ C.a (c.raise (infinitePlaceInProof_9 v)) (c.lower (infinitePlaceInProof_9 v))

structure OriginValueCondition (c : PivotSecondPowerLcInvData s ψ φ) (f : BranchCarrier s.σ.g → X.K) (U q : ℕ) (t : BaseClassesPairLcInvData s ψ φ X.F) : Prop where
  projSpec_2 : C.SpecCommRingCatCondition f t.base
  U_eq : t.base.U = U
  hBaseIdentity_2 : t.base.hSizeLeN = (U : X.F)⁻¹
  idealIdentity_4 : t.base.q = q
  hBaseIdentity_3 : t.base.computableGt_4 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).IsHomogeneousEvalCondition (C.fieldIdentity η)
    fun j => c.evalIff (q : X.F) (q : X.F)⁻¹ i j • C.jumpInProof f η j
  unfoldGt : ∀ i j k, t.part i j k = raiseInProof (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  hSmallIdentity : ∀ i j k, t.hPartEqSmall i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.cardLeN c (.inl p), FinitePlace.mk l z ≤ 1

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
