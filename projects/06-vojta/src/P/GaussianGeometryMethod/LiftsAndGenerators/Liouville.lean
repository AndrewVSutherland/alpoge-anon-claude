import P.GaussianGeometryMethod.LiftsAndGenerators.DepStdCondition
import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)
open Arithmetic.E.RuleSystemTransfer (DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

def DepSpecialisesElimCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ),
  (∀ z (s t : FamElimInrDepNilData dep → ℝ≥0) b, SubgroupEquivLocCondition (specialisesElim K z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 K dep) (x : submoduleInProof_6 α), (∀ i, SubgroupEquivLocCondition (U i)) → SubgroupEquivLocCondition (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def DepMatrixCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 50) 10 (K.Q ^ 10) →
  N * (K.affineHeightImpl a.wittVector_4 (G.wt dep s t) - 3 * K.erImpl 9 * K.lam * K.J) ≤ A.D y
def DepMatrixCondition_4 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (w : matrixInProof_2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) w x (K.erImpl 60) 100 1 →
  radius x.shiftByNegFirstMoment ≤ K.Q * K.lam → A.logInProof_2 a.q a.Λ x ≤ 2 * K.erImpl 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erImpl 4 ∧ -(K.erImpl 4 * K.J) ≤ A.polynomialInProof_2 a.q a.Λ (x.step l)
def DepStdCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauCardDepData K dep τ → Nonempty a.DepSubMembershipFinDepData

def DepCondition_7 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCondition_2 s t → K.subsemiringMvPolynomial a.F (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submoduleInProof_47 (y.step l) (specialisesElim K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def DepSubCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 K dep) (ϱ realInProof_38 : ℝ) (c c' : ℕ), a.submoduleInProof_47 T U ϱ c →
  (ϱ ≤ realInProof_38 → c ≤ c' → a.submoduleInProof_47 T U realInProof_38 c') ∧ (a.submoduleInProof_47 T' U' realInProof_38 c' → c + c' ≤ K.Q ^ 9 →
    a.submoduleInProof_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submoduleInProof_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def DepSubCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α),
    x.ForAllDataInProof (fun i => a.submoduleInProof_47 (f i) (U i) ϱ c) → subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submoduleInProof_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (subalgebraMvPolynomial_2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ realInProof_38 : ℝ) (c c' : ℕ), a.submoduleInProof_47 T U ϱ c → a.submoduleInProof_47 T' U realInProof_38 c' → c + c' ≤ K.Q ^ 9 →
    RealValuedLattice.rankDistance T T' ≤ 2 * (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60)
def DepSubgroupEquivCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : subgroupEquiv) z s t (l : ℤ), DepCondition_2 s t → subalgebraMvPolynomial (submoduleInProof_21 g a.F) (eNNRealIdentity (matrixDep_3 K dep z) a.F) K.π →
    a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submoduleInProof_47 (A.cardPos_2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SubringLamCondition x → a.submoduleInProof_47 (V.val x) (V.valuationBound_2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submoduleInProof_47 (V.val x) (specialisesElim K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def DepForAllDataCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : submoduleInProof_6 (G.DepTightData dep (ι → K.C → ℤ)), x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q →
  A.SubGenBotBotMemCases (x.eval V.val) ∧ -A.asIdealEqP (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.NatDegreeBoundedDegreeCondition_2 a.F ((N : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def DepIntegralIdentityCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : submoduleInProof_6 (G.DepTightData dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.natDegreeNeEval_2 a.q).integralIdentity p = 0 → MatrixDepCondition K a.q a.Λ a.F ω p → x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q →
  A.polynomialInProof_2 a.q p (x.eval V.val) ≤ K.J * conePairing (L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).shiftByNegFirstMoment + K.erImpl 3 * K.J
def DepDistCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : FamElimInrDepNilData dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erImpl 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
def DepForAllDataCondition_4 : Prop := ∀ z (x : submoduleInProof_6 (G.DepTightData dep (ι → K.C → ℤ))), a.IntegralIdentityLogCondition z → x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q → a.matrixDep_2 z (x.eval V.val) ≤ K.erImpl 2 * K.J
def DepCondition_12 : Prop := ∀ z (x : G.DepTightData dep (ι → K.C → ℤ)), a.IntegralIdentityLogCondition z → a.SubringLamCondition x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCondition_2 K a.q a.PrimrecConstCondition x.y) → -(K.erImpl 2 * K.J) ≤ a.matrixDep_2 z (V.val x)
def DepSigCondition : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.idealMvPowerSeries) (G : ℕ) (g b : ℝ) (s : FamElimInrDepNilData dep → ℝ≥0), a.IntegralIdentityLogCondition z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → normFinrank (u ^ G) = G * normFinrank u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β = l then 1 else 0) →
  A.B.indepConditionNorm a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erImpl 2 * K.J
def DepForAllDataCondition_3 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : submoduleInProof_6 (G.DepTightData dep (ι → K.C → ℤ))), a.IntegralIdentityLogCondition z → a.IntegralIdentityLogCondition_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllDataInProof a.SubringLamCondition → x'.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β), γ⟩ ≤ x'.eval V.val →
  A.B.boundConditionPrimesLog a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RealValuedLattice.rel (x.eval V.val) (x'.eval V.val) -
    a.matrixDep_2 z (x.eval V.val) - a.matrixDep_2 0 (x'.eval V.val) + K.erImpl 2 * K.J
def DepForAllDataCondition_2 : Prop := ∀ (𝒲 : List (submoduleInProof_6 (G.DepTightData dep (ι → K.C → ℤ)))) (M : A.idealMvPowerSeries), (∀ x ∈ 𝒲, x.ForAllDataInProof a.SubringLamCondition) → (𝒲.map subalgebraMvPolynomial_2).sum ≤ K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J → ∀ M' : A.idealMvPowerSeries, M' ≠ 0 → varLocalHeight M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : FilterPrimesPrimesCondition A n P (matrixInProof_2 dep × K.C), IsUniformLocal (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RealValuedLattice.val (x.eval V.val) -
      RealValuedLattice.val (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E)| ≤ subalgebraMvPolynomial_2 x * (6 / (K.Q : ℝ) ^ 4)
end

def DepCondition_9 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_4 V
def DepDepConditionCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCondition_12 V
def ToBlocksCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCondition V
def Liouville : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_3 V
def NumberFieldFinrankCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_2 V

def OrderReductionHypothesesDepCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} (T : FinDecDepRulesData) (K : RealDepData A T.n) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ),
  E.AtomRulesTheory.OrderReductionHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauCardDepData K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ equivFinInProof_2 : List T.V, equivFinInProof_2.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ equivFinInProof_2) ∧
      ∀ x ∈ E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s, x.ForAllDataInProof fun i => i.y.1 ∈ equivFinInProof_2
structure DepAdmDepData {A : SubmoduleMaskElimMaskData} {T : FinDecDepRulesData} {K : RealDepData A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (equivFinInProof_2 : List T.V) (y : T.V → T.ι → A.idealMvPowerSeries)
    (e : T.V → T.ι → ℕ) (m₀ : A.idealMvPowerSeries) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ varLocalHeight m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.PrimrecConstCondition l
  adm : ∀ v, a.IntegralIdentityLogCondition (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, ExpLogCondition_2 K a.q a.PrimrecConstCondition (c v)
  val : ∀ v ∈ equivFinInProof_2, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.idealMvPowerSeries) ^ (a.PrimrecConstCondition l - e v l) * y v l
def DepStdCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} (T : FinDecDepRulesData) {K : RealDepData A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ) (M : A.idealMvPowerSeries)
  (equivFinInProof_2 : List T.V) (y : T.V → T.ι → A.idealMvPowerSeries) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → equivFinInProof_2.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmLogSmallMachineData T Q' K.J a.q M y e → ∃ m₀ c, DepAdmDepData a equivFinInProof_2 y e m₀ c
def DepOrderReductionHypothesesCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} (T : FinDecDepRulesData) {K : RealDepData A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q' : ℕ) (M m₀ : A.idealMvPowerSeries) (equivFinInProof_2 : List T.V) (y : T.V → T.ι → A.idealMvPowerSeries) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.LamLowDepData → E.AtomRulesTheory.OrderReductionHypotheses T s m → RulesCondition T → K.Q = 100 * m ^ 3 → M ≠ 0 → NormFinrankDepCondition K a.q M →
  AdmLogSmallMachineData T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ equivFinInProof_2 ∧ a.IntegralIdentityLogCondition_2 r.ω) → DepAdmDepData a equivFinInProof_2 y e m₀ c → DepForAllDataCondition_4 V → DepCondition_12 V →
  DepSigCondition V → DepForAllDataCondition_3 V → ∃ L : E.AtomRulesTheory.RelativeInequalityAtArithmeticData T s m (fun v l => normFinrank (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : submoduleInProof_6 (E.AtomRulesTheory.RelativeInequalityAt T), RealValuedLattice.val (x.eval L.val) =
      RealValuedLattice.val ((x.map (G.DepTightData.map fun v : E.AtomRulesTheory.Pt T => c v.1)).eval V.val)
def DepMatrixCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (P : A.PrImpl)
  (E : FilterPrimesPrimesCondition A n P (matrixInProof_2 dep × K.C)) (u : ι → WittVectorSubfieldCarrier P.1), P ∈ K.S.W → IsUniformLocal (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : matrixInProof_2 dep → matrixInProof_2 dep × K.C → WittVectorSubfieldCarrier P.1, OrthonormalCondition (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → WittVectorSubfieldCarrier P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → subInProof_29 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = specialisesElim K z s t (b * K.sig) P E
def StdOrderReductionHypothesesCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} (T : FinDecDepRulesData) (K : RealDepData A T.n) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q' : ℕ), K.Std →
  E.AtomRulesTheory.OrderReductionHypotheses T s m → RulesCondition T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → NormFinrankPrimeCondition A.F T s m Q' K.J

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
