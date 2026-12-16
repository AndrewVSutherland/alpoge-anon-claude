import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem relNonneg_3 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ RealValuedLattice.rel S T ∧ RealValuedLattice.rel S T ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  refine ⟨sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2Filtration.padicValRatNonneg _)).trans ((L2Filtration.leTopOrdNonnegLe _).trans_eq hm)

private theorem oneBound_65 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  have h₁ := L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)
  have h₂ : radius (L2Filtration.ofLatticeElement T) ^ 2 ≤ 1 := (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valueNonneg _)).1 h₂)

private theorem addLeMul_13 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : RealDepData d n} (hK : K.LamLowDepData) :
    4 + 2 * (K.erImpl 3 * K.J) + 2 * (K.erImpl 10 * K.J) + K.erImpl 10 * K.J +
      K.J * (2 * K.erImpl 60 + 1 + 2 * K.erImpl 10) + 2 * K.erImpl 4 * K.J ≤ K.erImpl 2 * K.J := by
  have hJImpl := hK.oneBound_6
  have relIndexInProof_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundInProof_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundInProof_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundInProof_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.erImpl 3 + 2 * K.erImpl 4 + 5 * K.erImpl 10 + 7 * K.erImpl 60 ≤ K.erImpl 2 := by
    linarith [hK.valuePos_4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJImpl)
  have hprodImpl := mul_nonneg (sub_nonneg.2 relIndexInProof_2) (zero_le_one.trans hJImpl)
  nlinarith

theorem cornerDep : DepConditionLiouvilleCondition_4 := by
  intro varArithmetic liouvilleInProof liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_44 liouvilleInProof_3 linearIndependentFintypeCardLe liouvilleInProof_10 liouvilleInProof_21 corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz rulesInProof_11 hω hValueEqZero_44 hx hx' heightLeFinrank hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesInProof_11
  have hJ0Impl : 0 ≤ K.J := hK.valuePos_3.le
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) (fun β => hω _)
  have hLeTransIdentity_102 : subalgebraMvPolynomial_2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) heightLeFinrank
  have hLeTransIdentity_112 : subalgebraMvPolynomial_2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) heightLeFinrank
  have hBallMembership_2 := (liouvilleInProof_10 a hK hS V x hx hLeTransIdentity_102).1
  have hAlgebraMapNeNeEq := (liouvilleInProof_10 a hK hS V x' hx' hLeTransIdentity_112).1
  have hrep := (V.rep 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixIdentity_68 := liouvilleInProof_2 K hK (matrixInProof_2 dep)
  have hMonoIdentity_38 := hMatrixIdentity_68.mono a.F _ _ _ (K.erImpl 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLePowOfLeOneInvPosLe (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.oneLePow 10)
  have logInProof_154 := hTwist_2 _ hMonoIdentity_38
  have hELeL : ∀ T, polynomialInProof_2 d a.q a.Λ T + K.J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).shiftByNegFirstMoment -
      K.erImpl 10 * K.J ≤ polynomialInProof_2 d a.q p T := by
    intro T
    have hΛ := (varArithmetic.exact.t3Impl A d a.q a.Λ a.integralIdentity).1 T 1
    have hp := (varArithmetic.exact.t3Impl A d a.q p hTwist).1 T 1
    simp only [logInProof_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logInProof_154.2 (L2Filtration.ofLatticeElement T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A a.q T)
      (mul_nonneg (hK.valuePos_4 10).le hJ0Impl)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      polynomialInProof_2 d a.q p T ≤ K.J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).shiftByNegFirstMoment + K.erImpl 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleInProof_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ heightLeFinrank
    · exact liouvilleInProof_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ heightLeFinrank
  have equivFinInProof_5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) ≤
      2 * K.erImpl 60 + 1 := by
    have h₁ := hMatrixIdentity_68.mv a.F _ _ _ _ _ (a.mv z) a.hElimGt.1 hrep
    have h₂ := hMatrixIdentity_68.off _ (G.finrankIdentity dep z a.F) _ _ _ 99 _ (a.submoduleMatrixDep z hz) h₁
    have h₃ : K.subsemiringMvPolynomial a.F (G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) (a.mv z • V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β))
        (K.erImpl 60) 99 1 := by
      have := (liouvilleInProof_9 K a.F z 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hfam := (liouvilleInProof_44 K hK a.F a.F a.wittVector_4 1 a.hElimGt (fun α => (a.size α).2)
      (liouvilleInProof K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedImpl := hK.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedImpl
      omega
    have hd := liouvilleInProof_3 K hK a.F _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subInProof 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).step ((V.subMembership 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β), γ⟩ =
        (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)).step ((V.subMembership 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.existsFilter]
      exact A.act.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe d K.J ((V.subMembership 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) γ : ℤ) : ℝ) (K.erImpl 3 * K.J)
    (K.erImpl 10 * K.J) (K.erImpl 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) y'
    (x.eval V.val) (x'.eval V.val) hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Impl hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFinInProof_5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A a.q (x.eval V.val) (x'.eval V.val)
  have hXIdentity_4 : a.matrixDep_2 0 (x'.eval V.val) = polynomialInProof_2 d a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matrixDep_2, a.existsFilter]
  have hEvalEqPolynomial : a.matrixDep_2 z (x.eval V.val) = polynomialInProof_2 d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMembership 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) γ : ℤ) : ℝ) * RealValuedLattice.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * RealValuedLattice.rel (x.eval V.val) (x'.eval V.val) + 2 * K.erImpl 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Impl) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valuePos_4 4).le) hJ0Impl) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Impl
  have hE := addLeMul_13 hK
  rw [hXIdentity_4, hEvalEqPolynomial]
  linarith

end Arithmetic.E.RuleSystemTransfer
