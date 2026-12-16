import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.InvariantKernelsAndNorms.RootOfUnityAverages.CountableMvPolynomial
import P.PureShimuraBounds.ZariskiClosureBounds.VanishingIdealEqIdeal
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.AddDenDvdDenPos
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.Ambient
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.MatrixCondition
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SingleMembershipMulIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory
open Matrix PureShimura PureShimura.InvariantKernel PureShimuraBounds.submoduleInProof_47
open PureShimura.W (idealEqLog matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData subgroupRingAut IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2)
open PureShimuraBounds.K (sAImpl mulIdentity subgroupEquivEval)

def SubalgebraSubmoduleCondition_2 : Prop := ∀ (D₀ : Dt) y₀ (s : FlipCondition D₀.n ℚ) P₀ n R, mvPowerSeries_3 D₀ R → n ≤ R → MvPolynomialMatrixCondition ℝ R y₀ → subalgebraInProof_3 R s → IsStarProjectionCondition D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) → idealMvPolynomial_6 D₀ P₀ → (∀ W : Submodule ℝ (MatrixMvPolynomialCondition D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, matrixInProof_6 s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : Dt) ι (Y : ℕ) (t : FlipCondition D.n ℚ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) → ∀ l α, N.IsUnitCondition D α → l * α = α * matrixInProof_6 t → IsAlgebraicInlIdentityCondition D l (α *ᵥ aevalIff_2 ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.OpensDifferentiableAtToMulData f →
  (∀ x ∈ subgroupRingAut D l, idealEqLog D k f x ≤ 1) → ∀ x ∈ subgroupRingAut D l, SecNilIsNilpotentSecData D Z x →
    ∃ x' ∈ subgroupRingAut D l, SecNilIsNilpotentSecData D ((Y + 2) ^ A 892 R) x' ∧ idealEqLog D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * idealEqLog D k f x'

theorem mulIdentityAckMonoRight (nd : submoduleInProof_47.PolynomialEvalCondition) (notBallCountable : submoduleInProof_47.setoidSmul) (fractionRingAlgebraMap : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : SubalgebraSubmoduleCondition_2 := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' toAffinePoint e c' u α a e' v Z k f
  have b := h.1
  have : mulIdentity (sAImpl b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := MapsIsHomogeneousXPowTheory.vanishingIdealEqIdeal (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (matrixInProof_6 s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.algebraMapIff_2 (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show casesZero (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := InvLeIffOneLeMulNormLePiNormTheory.uniformPoints_13 D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ toAffinePoint m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := InvLeIffOneLeMulNormLePiNormTheory.mulNonsingInvMulAssoc D _ _ _ u P₂ α a e' i₂ r₂
  have dt := toAffinePoint.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (countableMvPolynomial D.n) f (notBallCountable _ _ (subgroupEquivEval (sAImpl b) _ 891)) (Nat.cast_le.2 (by
    unfold countableMvPolynomial SiegelModularVarieties.N.polynomialIdentity; exact subgroupEquivEval (sAImpl b) _ 891)) (lamBinEntropy fractionRingAlgebraMap l2Impl _) (subgroupEquivEval (sAImpl b) _ 891) (existsMemPtsSubMembership _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((powBoundCastLeLe (ValInvImpTheory.coeffEqSupport b (by omega))).trans_eq (congrArg _ ValInvImpTheory.addIdentity_4))

theorem matrixEqOne_128 {n : ℕ} : matrixInProof_6 (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : SubalgebraSubmoduleCondition_2) {D₀ : Dt} {n R : ℕ} (a : mvPowerSeries_3 D₀ R) (l : n ≤ R)
include h a l
theorem subIdentity_39 (s₀ : IsStarProjectionCondition D₀) (D : Dt) (ι) (X Z k : ℕ) (f) (s : IsStarProjectionCondition D) (l' : D.n ≤ n) (toAffinePoint : PrimeMatrixCondition D₀ D ι X X) (mvPolynomialInProof : 0 < k) (m : f ∈ D.castGtDet)
    (b : ∀ y ∈ D.X, idealEqLog D k f y ≤ 1) (x) (t : SecNilIsNilpotentSecData D Z x) :
    ∃ y, SecNilIsNilpotentSecData D ((X + 2) ^ A 892 R) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * idealEqLog D k f y := by
  have y0Impl : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have auImpl : N.IsUnitCondition D (1 : FlipCondition D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => SizeBounds.pNeNatDegree_3 ?_) s₀ y0Impl (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.mvPolynomialAevalEquiv W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [matrixEqOne_128, one_mulVec])⟩) D ι X 1 s l' toAffinePoint
    (by simp) (by simp) 1 1 auImpl (by rw [matrixEqOne_128]) ⟨⟨auImpl, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact toAffinePoint.2.2.2.1 _ y0Impl⟩ Z k f mvPolynomialInProof m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem mulIdentityPolynomialIdentity (toAffinePoint : FixedLocusForms.ContainsSpecialLinearAevalIff) (hk : FixedLocusForms.SubsemiringDepMatrixCondition_3) {y₀ t₀} (c : InvariantKernel.CutOutInWeightImpl D₀ y₀ t₀) (ay : MvPolynomialMatrixCondition ℝ R y₀) (sq : ∀ i, subalgebraInProof_3 R (t₀ i)) (D : Dt) (ι X t) (s : IsStarProjectionCondition D)
    (l' : D.n ≤ n) (b : PrimeMatrixCondition D₀ D ι X X) (e : W.matrixInProof_7 D ι t₀ t) (i : Fin 2) : FixedLocusForms.MatrixCondition_45 (A 892 R) D X t i := by
  intro B Z k f mvPolynomialInProof hf u natDegreeEqQ x m valuationLePow polynomialMvPolynomial
  obtain ⟨_, _, -, hB⟩ := toAffinePoint D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := q B u natDegreeEqQ
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := natDegreeEqQ
  have aevalMemSubmodule : AutomorphicForms.StarCastGtCondition D (matrixInProof_6 α) := connectedComponentIn_subset {g : FlipCondition D.n ℝ | AutomorphicForms.StarCastGtCondition D g} 1 g
  have hMatrixIdentity_172 : matrixInProof_6 u * matrixInProof_6 α = matrixInProof_6 α * matrixInProof_6 (t i) := by rw [← FixedLocusForms.matrixIdentity_553, ← FixedLocusForms.matrixIdentity_553, eα]
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.existsMvPolynomialIdeal.1 c.existsMvPolynomialIdeal.2.2.2 (c.inv i).2.2.1 ⟨p2, p3Impl, FixedLocusForms.mulIdentity_836 D₀ P p1⟩ primrecGtPair D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ aevalMemSubmodule.1 hMatrixIdentity_172 ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 wittVector).1, by rw [← FixedLocusForms.matrixIdentity_553, primrecGtUnpair, matrixEqOne_128], by
      rw [mulVec_mulVec, hMatrixIdentity_172, ← mulVec_mulVec]; exact congrArg _ ty, aevalMemSubmodule.2 _ (b.2.2.2.1 _ c.existsMvPolynomialIdeal.2.2.2)⟩ Z k f mvPolynomialInProof hf valuationLePow x m polynomialMvPolynomial

end PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory
