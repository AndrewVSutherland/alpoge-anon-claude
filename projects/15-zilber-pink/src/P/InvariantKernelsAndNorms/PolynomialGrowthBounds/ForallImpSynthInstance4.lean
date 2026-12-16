import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {l t : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {B k Y : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
def MvPolynomialTopCondition_63 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X _ t => ∀ Γ Y B, MatrixZModCondition D Γ Y → ∃ s : Finset (FlipCondition D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, KInProof D B (t i) l → (subgroupRingAut D (matrixInProof_6 l)).Nonempty ∧ (∃ γ ∈ Γ, isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, KInProof D B (t i) (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹)
theorem MvPolynomialTopCondition_63.toLexIdentity : MvPolynomialTopCondition_63  → NumberFieldSubmoduleCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_63.coe : Coe (MvPolynomialTopCondition_63 ) (NumberFieldSubmoduleCondition ) := ⟨MvPolynomialTopCondition_63.toLexIdentity⟩
theorem forallImp (gp : IsHomogeneousAevalCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (logLeFinrank : MvPolynomialTopCondition_30) (addBoundMinpolyIdentity_2 : MvPolynomialTopCondition_13) (mapMapEvalEq : MvPolynomialTopCondition_25) : MvPolynomialTopCondition_63 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := mapMapEvalEq D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := addBoundMinpolyIdentity_2 n, logLeFinrank n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .subringLinearMap <| show PbImpl _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, polynomialMvPolynomial, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, k1Impl, -, k⟩ := k i
  obtain ⟨i1Impl, -, i2Impl⟩ := k B l m
  have x : ∃ x, x ∈ subgroupRingAut D (matrixInProof_6 l) := m.elim fun α a => ⟨aevalIff_2 α (aevalIff_2 ι y₀), a.1.1.2.2.2 _ polynomialMvPolynomial.1, by
    change aevalIff_2 _ _ = _
    rw [← aevalIffIdentity l, a.2, aevalIffIdentity, k1Impl]⟩
  obtain ⟨y₁, y1Impl, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ i1Impl i2Impl x.choose_spec
  obtain ⟨γ, g, q, q1Impl, q2Impl, -⟩ := s2 l y₁ i1Impl (impDenIdentity i2Impl (by omega)) y1Impl.2 (mulLeMulOfNonnegRightCastLe y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, q1Impl, by rw [← q2Impl, mul_assoc, (invEqRightInvSubMembershipEq γ).1, mul_one]⟩⟩,
    fun γ g => matrixMulIdentity gp withLpEqStar s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory
