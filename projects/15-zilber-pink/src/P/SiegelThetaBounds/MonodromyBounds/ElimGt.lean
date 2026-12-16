import P.SiegelThetaBounds.MonodromyBounds.Nonnegative
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MonodromyBounds Matrix PureShimuraBounds.K
open SiegelModularVarieties.GaloisOrbitLemmas (Bd)
variable {s : Sc} {i j n : ℕ} {D : Dt}
theorem measurableGtMvPolynomial (z : Z s D) (y : MatrixMvPolynomialCondition D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    Bd (B ^ s.mvPolynomialInProof_3 7) (D.summableGtExp y) ∧ (y ∈ D.X → Bd (B ^ s.mvPolynomialInProof_3 7) (D.summableGtExp y)⁻¹) := by
  have := z.nonnegativeInProof
  have a : MvPolynomialSubmatrixIdentity s (fun (y : MatrixMvPolynomialCondition D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .countableLeIntermediateField z fun _ _ _ => Or.inr
  have t : MvPolynomialSubmatrixIdentity s (fun (y : MatrixMvPolynomialCondition D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.matrixInProof_21 D.L y := by
    simp only [L.matrixInProof_21, pow_two]
    exact MvPolynomialSubmatrixIdentity.ackMembership.add ((a.submatrixIdentity a).smul 2)
  have h := ((MvPolynomialSubmatrixIdentity.const z.kroneckerMapEqTrace.1).submatrixIdentity t).existsCharZeroIsAlgClosed y B b q
  have h' := (t.submatrixIdentity (.const z.kroneckerMapEqTrace.2)).existsCharZeroIsAlgClosed y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.matrixIdentity_446 m ▸ h'⟩
theorem powLeMul_8 {M : FlipCondition n ℝ} (h : M.PosDef) (x : MatrixMvPolynomialCondition n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end PureShimuraBounds.H.G

namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition SubGenBotBotMemCases boundConditionIff boundConditionIff_2 boundConditionIff_3)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open PureShimura.N (IsUnitCondition)
open PureShimura.L (idealIdentity)
variable {s : Sc} {D : Dt}
theorem coefficientNormInProof_15 (z : Z s D) : matrixInProof_7 s 15 (subgroupSubalgebra_4 D) := by
  have := z.nonnegativeInProof
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.mvPolynomialInProof_3 7 * (x ⬝ᵥ D.summableGtExp y *ᵥ x) := fun y m B b q x i =>
    (powLeMul_8 (pderivEqTotalDegree m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((measurableGtMvPolynomial z y B b q).2 m i i)) (valueNonneg_12 m x))
  have en : ∀ a, IsUnitCondition D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.mvPolynomialInProof_3 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [arithmeticActionIdentity_25 h, (appEqS h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((measurableGtMvPolynomial z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have mvPolynomialInProof := valueNonneg_12 (D := D) MonodromyFramework.AlgImpl.memConnectedComponentInMemMem D.y₀
  have y0Impl := fun i => (norm_le_pi_norm D.y₀ i).trans z.y0Impl
  obtain ⟨c, _, hc⟩ := existsIsUnitFactorial_2 s (D.y₀ ⬝ᵥ D.summableGtExp D.y₀ *ᵥ D.y₀) (D.n * (s.mvPolynomialInProof_3 0 * (D.n * (s.mvPolynomialInProof_3 0 ^ s.mvPolynomialInProof_3 7 * s.mvPolynomialInProof_3 0)))) (s.mvPolynomialInProof_3 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (normBoundInProof_4 y0Impl fun i => normBoundInProof_4
      ((measurableGtMvPolynomial z _ _ (by exact_mod_cast subgroupEquivEval s 2 0) z.y0Impl).1 i) y0Impl))
  refine ⟨(c + 1) * s.mvPolynomialInProof_3 7, ⟨subgroupEquivEval s _ _⟩, fun y m => ⟨pderivEqTotalDegree m, fun y' m' => ⟨specIdentity_2 m m', fun κ e => ⟨fun γ h => eqvArithmeticAction ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have b1Impl : 1 ≤ B := one_le_two.trans h1
  have b2Impl := one_le_pow₀ b1Impl (n := c + 1)
  have b3Impl : B ≤ B ^ (c + 1) := le_self_pow₀ b1Impl c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := algebraicIndependentEqZero m'
    have := (e (b *ᵥ D.y₀)).2
    rw [arithmeticActionIdentity_25 hb.1, (appEqS hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.mvPolynomialInProof_3 7 * (B * (D.y₀ ⬝ᵥ D.summableGtExp D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 mvPolynomialInProof)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ b1Impl c.le_succ
      _ ≤ _ := le_self_pow₀ b2Impl two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ b2Impl (Nat.one_le_iff_ne_zero.1 (subgroupEquivEval s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (idealIdentity_26 h).1 y m' _ (h1.trans b3Impl) (h3.trans b3Impl) n1 i j
  · have r : idealIdentity ℝ γ⁻¹ *ᵥ y' = y := e' ▸ arithmeticActionIdentity_2 γ y
    exact en _ (idealIdentity_26 (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans b3Impl) n1 (r.symm ▸ h3.trans b3Impl) i j
end PureShimura.MonodromyBounds.PbImpl

namespace PureShimura.MonodromyBounds.Ab
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory Filter PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
open PureShimura.TorCondition (castInProof)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 powBoundInProof_75 matrixNormOneClass normOneClassMatrix iffCast powBoundInProof_26 traceLeCard_2 hIdentity_3 tracePos traceIdentity_15 fromBlocksIdentity traceCard matrixMulApply_2
  matrixMulApply)
variable {s : Sc} {D : Dt}
theorem elimGt_9 (lv : F.CanonicalHeightsImpl) (z : Z s D) : matrixInProof_7 s 15 (mulIdentity_169 D) := by
  have := z.nonnegativeInProof
  obtain ⟨k, _, hk⟩ := existsIsUnitFactorial_2 s (Fintype.card (Fin D.n)) _ (s.mvPolynomialInProof_3 7 * 2) le_rfl
  refine ⟨k, ⟨subgroupEquivEval s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, spanInsertIffSubmodule p o, fun γ m => mulVecLinInProof_4 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine xLePow (iffCast.1 ((traceCard (TorCondition.posDefInProof o.1) (valuationBound_7 p) (primrecGtPair p o) (natDegreeEqEval p o)).2 _ (measurableGtMvPolynomial z y B b q).1
    ((measurableGtMvPolynomial z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (valuationBound_7 p).le))
  ring
end PureShimura.MonodromyBounds.Ab
