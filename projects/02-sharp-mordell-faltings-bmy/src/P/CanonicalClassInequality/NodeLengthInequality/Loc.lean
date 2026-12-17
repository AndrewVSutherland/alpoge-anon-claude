import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod
import P.ArithmeticMiyaokaYau.WronskianConditions.GenusConditionCondition

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def aevalIdentity_2 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (submoduleAddSubmonoid F ρ)) (Λ : Set (F × F))
    (p l : submoduleAddSubmonoid F ρ) (u ξ z m : F) : Prop where
  xiImpl : ξ ∈ V
  zzImpl : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ aevalIdentity_2 V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, matrixZMod κ g ∈ aevalIdentity_2 V (u * ξ) Λ
  hMatrixZModMemAevalIdentity : matrixZMod κ p ∈ aevalIdentity_2 V m Λ
  sub : ∀ v ∈ G', v ∈ aevalIdentity_2 V u {p} ⊔ aevalIdentity_2 V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ aevalIdentity_2 V (u * ξ) E

section IsGoodRule

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ))

def matrixIdentity_217 : Set (F × F) := {ω | ∃ i ∈ d, ω = matrixIdentity_10 E.a E.X.D i.φ}

def AtTopMeasureCondition (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : submoduleAddSubmonoid F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = injectiveIdentity d V ∧ mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ tailGt b d ∧
  (∃ c : Ω, ∃ p₀ ∈ mvPolynomialSubring d, p = c • p₀) ∧ Loc V N E.κ (up F '' tailGt b d) (valuationLtIsAlgebraic d) (valuationLtIsAlgebraic d')
    (matrixIdentity_217 E d) (up F p) l u ξ z m

def ExpBoundCondition : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ weierstrassPIdentity (valuationLtIsAlgebraic d') V

variable (L) in
structure SubfieldWittVectorCondition : Prop where
  adm : IntegralIdentityLogCondition E n d
  fill : ExpBoundCondition d d ∧ ExpBoundCondition d d'
  valuationBound_2 : ∀ V, ValuationConditionConjCondition b V → AtTopMeasureCondition t E N b d d' V
  hTailGtLeOne : ∃ c : L, ∀ v ∈ tailGt b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def ValuationCondition (y : ℝ) : Prop :=
  SubfieldWittVectorCondition L t E n N b d d' ∧ ∃ z μ 𝒱, MatrixTailGtCondition E b d z y ∧ CountImpl t E n b d μ 𝒱 (N ^ 2 * z)

def ValuationSubringCondition_14 (i : ExplicitConstantsFormCarrier Ω F ρ) : Prop := ∀ V : ValuationSubring F, ValuationConditionConjCondition b V → i.g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V

end IsGoodRule

section Model

variable {S : FintFieldAlgRedData L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof)

def dimInProof (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genusImpl Ω F - 2) * drop (expLen b (sSupGen_2 X b M P ω))
  (expLen b (sSupGen_2 X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, logLeNatAbs (b ω) ^ 2 / M.lengthInProof β

structure SubgroupEquivBoxPminData (ω : Ω) (N : ℕ) (k : S.endInProof → ℕ) : Prop where
  topInProof : ∀ β, k (S.topInProof β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.topInProof β).1 (M.par β) ^ k β

structure OrderTacticData (ω : Ω) (io : S.endInProof → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.topInProof β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def ContainsNodeRingAndRatio (β : S.endInProof) (V : ValuationSubring F) : Prop := (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) ∧ matrixLog M P (S.topInProof β) / matrixLog M P β ∈ V

def natDegreeNeEval_2 (io : S.endInProof → Fin ρ) (la : Fin ρ → Ω) (β : S.endInProof) : Fin ρ → Ω :=
  if β ∈ P ∨ S.topInProof β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def analyticAtIdentity (la : Fin ρ → Ω) : Set (submoduleAddSubmonoid F ρ) := .range fun j => up F (Pi.single j (la j))

structure LamInsertRangeFillData (τ : Ω) (lam : S.endInProof → Fin ρ → F) (G : S.endInProof → F) (k : S.endInProof → ℕ) (io : S.endInProof → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Prop where
  hasFDerivAtIdentity : (∀ i ∈ d, i.c = 1) ∧ (mvPolynomialSubring d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  toLexIdentity : ∃ d₀, LamInsertRangeParData X M P τ lam G d₀ ∧ (∀ V, injectiveIdentity d V = injectiveIdentity d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, ContainsNodeRingAndRatio M P β V → mvPolynomialPolynomial_3 d V = V.valuation (G β * matrixLog M P β ^ k β / M.gen X β)
  sec : ∀ β V, ContainsNodeRingAndRatio M P β V → ∀ g ∈ valuationLtIsAlgebraic d, g - g.2 • (lam β, 1) ∈
    aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (insert ((matrixLog M P β ^ 2)⁻¹ • up F (natDegreeNeEval_2 P io (1 : Fin ρ → Ω) β)) (analyticAtIdentity F la))
  fill : ∀ β V, ContainsNodeRingAndRatio M P β V → aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (analyticAtIdentity F la) ≤ weierstrassPIdentity (valuationLtIsAlgebraic d) V ⊓ weierstrassPIdentity (valuationLtIsAlgebraic d') V
  sub : ∀ β V, ContainsNodeRingAndRatio M P β V →
    weierstrassPIdentity (valuationLtIsAlgebraic d') V = aevalIdentity_2 V (G β) {up F (natDegreeNeEval_2 P io la β)} ⊔ aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (analyticAtIdentity F la)

end Model

section TopologicalSpaceIsAdmissible

variable {K : Type} [Field K] [Algebra Ω K]

def MatrixCondition_6 (D : IsPrimeTrdegCondition K) : Prop := ∃ S : Finset K, ∀ V, LatticeChernInequality.logHeightLeFinrank_2 D V = S.sup V.valuation

structure submoduleInProof_22 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (submoduleAddSubmonoid K r)) (Ψ : Finset K) (N : ℕ) (D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases : IsPrimeTrdegCondition K) : Prop where
  spanRange_3 : SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin r → Ω))
  hTailGtLeOne : AlgebraMapCondition_13 ν κ
  pos : 0 < N
  loc : ∀ b V, ValuationConditionConjCondition b.1 V → ∃ u θ x z m p l, GeneralPositionImpl D V u ∧ GeneralPositionImpl IsOpenIsConnectedCondition V θ ∧ GeneralPositionImpl (-MatrixPderivGtNotAndCases) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (matrixIdentity_10 A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ V, ValuationConditionConjCondition b.1 V → GeneralPositionImpl MatrixPderivGtNotAndCases V 1

variable (L Ω) in
def Sub (G G' : Finset (submoduleAddSubmonoid K r)) (D D' : IsPrimeTrdegCondition K) : Prop := ∀ V, Over L Ω V → ∀ u u', GeneralPositionImpl D V u → GeneralPositionImpl D' V u' →
  ∀ w : submoduleAddSubmonoid K r, u' • w ∈ weierstrassPIdentity G' V ↔ w.2 = 0 ∧ u • w ∈ weierstrassPIdentity G V

end TopologicalSpaceIsAdmissible

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
