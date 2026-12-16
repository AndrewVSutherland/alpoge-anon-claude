import P.IntegralShimuraModels.AutomorphicGradedModel.SubringSubCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix MvPolynomial
open matrixInProof_3 (DenEqvCondition isAlgebraicIff idealEqFinrank algebraicIndependentEqZero)
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubgroupClosureCondition_2 : Prop := CharZeroCondition_7 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ subgroupInProof_8 m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def MemPtsCardCondition : Prop := ∀ (D : Dt) c R, mvPowerSeries_3 D R → c ∈ D.X → MvPolynomialMatrixCondition ℝ R c → ∃ s : Finset (memPts D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.subMembership 3 ∧ subringMvPolynomial (F R) a) ∧
  Bp (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → DenEqvCondition D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * idealEqFinrank g⁻¹ * idealEqFinrank (isAlgebraicIff a.1) * D.pm c +
    (1 - D.pm c) * idealEqFinrank g⁻¹ * idealEqFinrank (isAlgebraicIff a.1) * (1 - D.pm c)).det = 1
def AlgebraicIndependentAlgebraic : Prop := CharZeroCondition_7 fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, SubringMonoCondition m R (x b)) → AlgebraicIndependent AlgebraicNumbersImpl x →
  (∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbersImpl (Set.range x)) (m.z i)) → SubringMonoCondition m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) AlgebraicNumbersImpl),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, matrixInProof_9 (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbersImpl] T.R) f = 0
def StdTorsionCondition : Prop := CharZeroCondition_7 fun T m R => ∀ f, SubringMonoCondition m R f → (T.gam f).natDegree ≤ R ∧ (∀ j, SubringMonoCondition m (F R) ((T.gam f).coeff j)) ∧
  (f ∈ T.aevalEqU m.Γ → ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, matrixInProof_9 (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.matrixInProof_16 j f → P.IsHomogeneous j)
def CardGeneralPositionCondition : Prop := CharZeroCondition_7 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → GeneralPositionImpl ξ →
  (∀ i, u i ∈ T.aevalEqU m.Γ ∧ T.matrixInProof_16 j (u i) ∧ ∀ l, SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ ∀ i, submoduleAddSubmonoid m (F R) (c • u i)
def SubringCondition_13 : Prop := ∀ (D : Dt) M R y, mvPowerSeries_3 D R → subringInProof M R → D.FiniteDimensionalStarCondition y → MvPolynomialMatrixCondition ℝ R y → ∀ i j, IsAlgebraicSubringCondition (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end PureShimuraBounds.M
