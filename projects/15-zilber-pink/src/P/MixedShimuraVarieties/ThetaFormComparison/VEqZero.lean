import P.MixedShimuraVarieties.ThetaFormComparison.LawProj

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ComapIdentityIsGaloisCondition MixedShimura.ModelSequenceOfBlowupsCondition MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open OptimalSubvarieties (ssImpl matrixInProof_12)
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)
variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {χ χ' : MatrixMvPolynomialCondition n ℚ} {φ φ' : MatrixMvPolynomialCondition n ℂ → ℂ} {Γ : Subgroup (memPts n)}

variable (a : SubmoduleFrameSubalgebraEmbGraphData) (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
include a auImpl h₀
theorem vEqZero {q s M Λ} (finrankEqProd : LamMatrixCondition e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : FrameAnalyticAtLawData D μ₀ χ φ)
    (law : ∀ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ Λ, OptimalSubvarieties.baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ hermitianDomain D μ₀, e.σ μ = valuationStrictBound β δ (e.σ μ') →
      φ μ = ((SiegelModularVarieties.den β.1 (e.σ μ').1).det * B.D.castGt (adjoinEqA B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (valuationLePow : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ hermitianDomain D μ₀, (∀ i j, |(ssImpl (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (detLaw (e.σ μ).1 * cardEqT B.D (e.σ μ).2 ^ q) ^ m ≤ C) (psImpl : ∀ μ ∈ hermitianDomain D μ₀, 0 < detLaw (e.σ μ).1 * cardEqT B.D (e.σ μ).2 ^ q) :
    ∃ f, IsForm D μ₀ Γ (q * m) χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = φ μ / mvPolynomialInProof_9 s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have lieLeNorm : ∀ {b}, ArithmeticActionCondition_2 D μ₀ b → ∀ μ, μ = matrixInProof_12 b *ᵥ matrixInProof_12 b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (hmcImpl h).2, one_mulVec]
  refine ⟨fun F => f F / mvPolynomialInProof_9 s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((mvPolynomialGt_30 s F).fun_pow m)
    (pow_ne_zero m (finrankEqProd.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / mvPolynomialInProof_9 s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / mvPolynomialInProof_9 s (of F * u) ^ m * _ = f F / mvPolynomialInProof_9 s (of F) ^ m
    rw [finrankEqProd.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨matrixInProof, ia, l⟩ := law β hβ δ hδ
    have c' := finrankIdentity (hmcImpl b) c (matrixMembership_35 auImpl h₀ ⟨_, b⟩ c.1)
    have k := lieLeNorm b μ
    generalize matrixInProof_12 (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show matrixInProof_12 (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := finrankEqProd.law μ F c γ β δ matrixInProof ia ha hr μ' c'.1 k
    have n0 := finrankEqProd.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / mvPolynomialInProof_9 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / mvPolynomialInProof_9 s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (mvPolynomialInProof_9 _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / mvPolynomialInProof_9 s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / mvPolynomialInProof_9 s (of F) ^ m)
    rw [finrankEqProd.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.ixImpl t b μ c.1,
      (p _ _ (finrankIdentity (hm2Impl b) c (((auImpl n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := valuationLePow (∑ i, ∑ j, |(ssImpl (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖mvPolynomialInProof_9 s (of F)‖ ^ 2 * (detLaw (e.σ μ).1 * cardEqT B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := finrankIdentity (hmcImpl ht) c (matrixMembership_35 auImpl h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (matrixIdentity_139 e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9
      ((auImpl n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (oneLeTrace (fun i j => abs_nonneg (ssImpl (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (finrankEqProd.ne _ _ c')
    have p0 := psImpl _ c'.1
    rw [← finrankEqProd.nm μ F c t ht _ c'.1 (lieLeNorm ht μ)]
    refine sq1Impl ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / mvPolynomialInProof_9 s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end MixedShimuraBounds.commuteInProof
