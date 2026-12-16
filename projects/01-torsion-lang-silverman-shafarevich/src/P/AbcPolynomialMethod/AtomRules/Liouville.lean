import P.AbcPolynomialMethod.AtomRules.DepStdCondition
import P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

def DepMatrixCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : PrimesPminLogPminData d n) {dep : ι → ℕ}
  (F : matrixInProof_2 dep → submoduleInProof_16) (z : ι → ℤ) (g : subgroupEquiv) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → subalgebraMvPolynomial (submoduleInProof_21 g F) (G.finrankIdentity dep z F) p' →
  UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 S F y e (p + p') m → UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 S F (g⁻¹ • y) e p m
def DepMatrixCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ)
  (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N), IsUnit (q : ZMod N) →
  (IsUniformLocal (fun ω α => E α ω) → IsUniformLocal fun ω α => valuationEqAeval_2 q PrimrecConstCondition z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ PrimrecConstCondition l * y l = z l) → G.finrankIdentity dep y (valuationEqAeval_2 q PrimrecConstCondition 0 E) = valuationEqAeval_2 q PrimrecConstCondition z E
def DepSpecialisesElimCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), (∀ z s t b, a.SubgroupEquivLocCondition (a.specialisesElim z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 A n (matrixInProof_2 dep)) (x : submoduleInProof_6 α), (∀ i, a.SubgroupEquivLocCondition (U i)) → a.SubgroupEquivLocCondition fun P E => x.eval fun i => U i P E
def DepMatrixCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.subsemiringMvPolynomial a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 50) 10 (K.Q ^ 10) →
  N * (K.affineHeightImpl a.wittVector_4 (G.wt dep s t) - 3 * K.erImpl 9 * K.lam * K.J) ≤ d.D y
def DepMatrixCondition_4 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (w : matrixInProof_2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.subsemiringMvPolynomial a.F w x (K.erImpl 60) 100 1 →
  radius x.shiftByNegFirstMoment ≤ K.Q * K.lam → logInProof_2 d a.q a.Λ x ≤ 2 * K.erImpl 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erImpl 4 ∧ -(K.erImpl 4 * K.J) ≤ polynomialInProof_2 d a.q a.Λ (x.step l)
def DepStdCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauCardDepData K dep τ → Nonempty a.DepSubMembershipFinDepData

def DepCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCondition_2 s t → K.subsemiringMvPolynomial (G.finrankIdentity dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submoduleInProof_47 (y.step l) (a.specialisesElim z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def DepSubCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 A n (matrixInProof_2 dep)) (ϱ realInProof_38 : ℝ) (c c' : ℕ), a.submoduleInProof_47 T U ϱ c →
  (ϱ ≤ realInProof_38 → c ≤ c' → a.submoduleInProof_47 T U realInProof_38 c') ∧ (a.submoduleInProof_47 T' U' realInProof_38 c' → c + c' ≤ K.Q ^ 9 →
    a.submoduleInProof_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submoduleInProof_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def DepSubCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α),
    x.ForAllDataInProof (fun i => a.submoduleInProof_47 (f i) (U i) ϱ c) → subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submoduleInProof_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (subalgebraMvPolynomial_2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 A n (matrixInProof_2 dep)) (ϱ realInProof_38 : ℝ) (c c' : ℕ), a.submoduleInProof_47 T U ϱ c → a.submoduleInProof_47 T' U realInProof_38 c' → c + c' ≤ K.Q ^ 9 →
    RealValuedLattice.rankDistance T T' ≤ 2 * (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60)
def DepSubgroupEquivCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : subgroupEquiv) z s t (l : ℤ), DepCondition_2 s t → subalgebraMvPolynomial (submoduleInProof_21 g a.F) (G.finrankIdentity dep z a.F) K.π →
    a.submoduleInProof_47 (cardPos_2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submoduleInProof_47 (cardPos_2 A g ((V.x s t).step l)) (a.specialisesElim 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SubringLamCondition x → a.submoduleInProof_47 (V.val x) (V.valuationBound_2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submoduleInProof_47 (V.val x) (a.specialisesElim x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def DepForAllDataCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ)), x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q →
  A.IsStepGenerated (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 K.S a.F ((N : ℝ≥0) • L2Filtration.ofLatticeElement (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def DepIntegralIdentityCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).integralIdentity p = 0 → MatrixDepCondition K a.q a.Λ a.F ω p → x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q →
  polynomialInProof_2 d a.q p (x.eval V.val) ≤ K.J * conePairing (L2Filtration.ofLatticeElement (x.eval V.val)).shiftByNegFirstMoment (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).shiftByNegFirstMoment + K.erImpl 3 * K.J
def DepDistCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : FamElimInrDepNilData dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erImpl 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
def DepForAllDataCondition_4 : Prop := ∀ z (x : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))), a.IntegralIdentityLogCondition z → x.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x ≤ K.Q → a.matrixDep_2 z (x.eval V.val) ≤ K.erImpl 2 * K.J
def DepCondition_12 : Prop := ∀ z (x : G.DepTightData dep (ι → ℤ)), a.IntegralIdentityLogCondition z → a.SubringLamCondition x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCondition_2 K a.q a.PrimrecConstCondition x.y) → -(K.erImpl 2 * K.J) ≤ a.matrixDep_2 z (V.val x)
def DepSigCondition : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : FamElimInrDepNilData dep → ℝ≥0), a.IntegralIdentityLogCondition z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.FamElimInrDepNilData.submatrixIdentity β = l then 1 else 0) →
  BoundCondition.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erImpl 2 * K.J
def DepForAllDataCondition_3 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))), a.IntegralIdentityLogCondition z → a.IntegralIdentityLogCondition_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllDataInProof a.SubringLamCondition → x'.ForAllDataInProof a.SubringLamCondition → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β), γ⟩ ≤ x'.eval V.val →
  boundConditionPrimesLog A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RealValuedLattice.rel (x.eval V.val) (x'.eval V.val) -
    a.matrixDep_2 z (x.eval V.val) - a.matrixDep_2 0 (x'.eval V.val) + K.erImpl 2 * K.J
def DepForAllDataCondition_2 : Prop := ∀ (𝒲 : List (submoduleInProof_6 (G.DepTightData dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.ForAllDataInProof a.SubringLamCondition) → (𝒲.map subalgebraMvPolynomial_2).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RealValuedLattice.val (x.eval V.val) -
      RealValuedLattice.val (x.eval fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E)| ≤ subalgebraMvPolynomial_2 x * (6 / (K.Q : ℝ) ^ 4)
end

def DepCondition_9 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_4 V
def DepDepConditionCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCondition_12 V
def ToBlocksCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCondition V
def Liouville : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_3 V
def NumberFieldFinrankCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauCardDepData K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCondition_2 V

def polynomialMvPolynomial_4 {ι V : Type} (q : ℕ) (PrimrecConstCondition : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (PrimrecConstCondition l - e v l)
def OrderReductionHypothesesDepCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : FinDecDepRulesData) (K : RealDepData d T.n) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ),
  AtomRulesTheory.OrderReductionHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauCardDepData K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def DepStdCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : FinDecDepRulesData) {K : RealDepData d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → K.Q ^ 12 ≤ Q' → AdmLogSmallRulesData T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.PrimrecConstCondition l) ∧ (∀ v, a.IntegralIdentityLogCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)) ∧ polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e T.o = 0 ∧
    ∀ v ∈ T.small, ExpLogCondition_2 K a.q a.PrimrecConstCondition (polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v)
def DepOrderReductionHypothesesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : FinDecDepRulesData) {K : RealDepData d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → AtomRulesTheory.OrderReductionHypotheses T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → AdmLogSmallRulesData T Q' K.J a.q y e → (∀ r ∈ T.rules, a.IntegralIdentityLogCondition_2 r.ω) → DepForAllDataCondition_4 V → DepCondition_12 V → DepSigCondition V → DepForAllDataCondition_3 V →
  ∃ L : AtomRulesTheory.RelativeInequalityAtArithmeticData T s m (fun v l => intLogHeight (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : submoduleInProof_6 (AtomRulesTheory.RelativeInequalityAt T), RealValuedLattice.val (x.eval L.val) =
      RealValuedLattice.val ((x.map (G.DepTightData.map fun v : AtomRulesTheory.Pt T => polynomialMvPolynomial_4 a.q a.PrimrecConstCondition y e v.1)).eval V.val)
def StdOrderReductionHypothesesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (T : FinDecDepRulesData) (K : RealDepData d T.n) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m Q' : ℕ), K.Std →
  AtomRulesTheory.OrderReductionHypotheses T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → AtomRulesTheory.ArithmeticPrimeCondition T s m Q' K.J

end Arithmetic.E.RuleSystemTransfer
