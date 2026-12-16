module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraAlgebraMap
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExistsSubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound11
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UniformMordellCountSharpEqRoot
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubalgebra3
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubalgebra2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityMemSubmoduleZMod
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.InlMemCone

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.fderivEqMul (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hR : AlgebraMapToExtCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * ∑ b, (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b) ≤
        subalgebraInProof.D - R.r' * Real.log Q * subalgebraInProof.a₀ * ∑ b, rexpInProof (Real.log subalgebraInProof.x) (subalgebraInProof.repEqZero b) +
          Real.log Q / 2 * subalgebraInProof.a₀ * (∑ ν : Fin subalgebraInProof.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          subalgebraInProof.I * subalgebraInProof.a₀ / (3 * Real.sqrt subalgebraInProof.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := SubalgebraGamPrimitiveElementData.uniformMordellCountSharpEqRoot hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := SubalgebraGamPrimitiveElementData.expIdentityMemSubalgebra hH β₀ A a K₀ Q cH
  obtain ⟨c3Impl, hC⟩ := SubalgebraGamPrimitiveElementData.expIdentityMemSubmoduleZMod hH β₀ A a K₀ Q cH
  obtain ⟨ofNatCond, hF⟩ := SubalgebraGamPrimitiveElementData.inlMemCone hH β₀ A a K₀ Q cH
  obtain ⟨ofNatCond_2, hN⟩ := SubalgebraGamPrimitiveElementData.gamPrimitiveElementConstant_3 (L := L) β₀ A a K₀ Q cH
  obtain ⟨dvdRflAlg, hP⟩ := SubalgebraGamPrimitiveElementData.expIdentityMemSubalgebra_3 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max c3Impl ofNatCond)) (max (max ofNatCond_2 dvdRflAlg) 1), fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  simp only [max_le_iff] at hOneBound_41
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6Impl⟩, h7⟩ := hOneBound_41
  obtain ⟨x1, hx1⟩ := hW gamPrimitiveElementConstant_8 h1 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x2Impl, hx2⟩ := hG gamPrimitiveElementConstant_8 h2 gam_2 primitiveElementConstantImpl c B
  obtain ⟨powBoundInProof_2, hx3⟩ := hC gamPrimitiveElementConstant_8 h3 gam_2 primitiveElementConstantImpl c B
  obtain ⟨powBoundInProof_8, hPowLeX_3⟩ := hF gamPrimitiveElementConstant_8 h4 gam_2 primitiveElementConstantImpl c B
  obtain ⟨valuePos_6, hSubalgebraEqLeTrans_2⟩ := hN gamPrimitiveElementConstant_8 h5 gam_2 primitiveElementConstantImpl c B
  obtain ⟨powBoundAddBoundLe, hLogHeightEqBy⟩ := hP gamPrimitiveElementConstant_8 h6Impl gam_2 primitiveElementConstantImpl c B
  obtain ⟨mulLePow_7, hKeyIdentity_2⟩ := SubalgebraGamPrimitiveElementData.subalgebraBound_7 (L := L) β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  obtain ⟨powBoundInProof_43, hSubalgebraEqPowNonneg⟩ := SubalgebraGamPrimitiveElementData.subalgebraBound_6 (L := L) (LamDenseIsDenseLamData.valuePos_84 (L := L)).choose β₀ A a K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B
  refine ⟨max (max (max x1 x2Impl) (max powBoundInProof_2 powBoundInProof_8)) (max (max valuePos_6 powBoundAddBoundLe) (max (max mulLePow_7 powBoundInProof_43) ((99 + 18 * Real.log Q) ^ 2))),
    fun subalgebraInProof R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1Impl, hx2Impl⟩, hSubEqMapSubEqOfLtLeft, hScInProof_34⟩, ⟨hHx1Hx2_3, hPowIdentity_356⟩, ⟨hHx1Hx2_2, hSubalgebraIdentity_27⟩, hHx1Hx2⟩ := hx
  obtain ⟨v, hvImpl, hgvImpl⟩ := hx2 subalgebraInProof R hx2Impl
  obtain ⟨X, Xb, hJU⟩ := R.existsSubmoduleExpIdentity_4
  obtain ⟨hgcImpl, hgq⟩ := hgvImpl X Xb hJU
  obtain ⟨hcc, hcqImpl⟩ := hx3 subalgebraInProof R hSubEqMapSubEqOfLtLeft v hvImpl X Xb hJU
  obtain ⟨hm1, hm2Impl, hMBound, hltInProof_2, hn1, -⟩ := hSubalgebraEqLeTrans_2 subalgebraInProof R hHx1Hx2_3 X Xb hJU
  obtain ⟨yp, submoduleSubfield_4, y2, ⟨hyp, polynomialIff_13, distSubmoduleZMod⟩, ⟨hyA, polynomialIffSubmoduleSubfield, distSubmoduleSubfield⟩, ⟨hy2, polynomialIff_12, distSubalgebra⟩⟩ := hx1 subalgebraInProof R hx1Impl X Xb hJU
  exact IPosSumUnionTheory.subalgebraAlgebraMap subalgebraInProof R h7 hHx1Hx2 (hSubalgebraEqPowNonneg subalgebraInProof R hSubalgebraIdentity_27) (hKeyIdentity_2 subalgebraInProof R hHx1Hx2_2) R.valuationSubringEqLog R.subalgebraEqRexp
    v X Xb hgcImpl hgq hcc hcqImpl (hPowLeX_3 subalgebraInProof R hScInProof_34 X Xb hJU) hm1 hm2Impl hMBound (hltInProof_2 v hvImpl) hn1 (hLogHeightEqBy subalgebraInProof R hPowIdentity_356 v hvImpl X Xb hJU)
    yp submoduleSubfield_4 y2 hyp polynomialIff_13 distSubmoduleZMod hyA polynomialIffSubmoduleSubfield distSubmoduleSubfield hy2 polynomialIff_12 distSubalgebra

theorem SubalgebraGamPrimitiveElementData.logBound_253 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
    (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hlo : 1 ≤ subalgebraInProof.sc.lo) :
    Real.log subalgebraInProof.q - subalgebraInProof.sc.n * Real.log R.q₀ - 3 * Real.log subalgebraInProof.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.primeInProof_3.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hLoNonneg_2 : (0 : ℝ) < subalgebraInProof.sc.lo := by linarith
  have hq : (0 : ℝ) < subalgebraInProof.q := by
    haveI := subalgebraInProof.neZeroInProof
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.hSubalgebraStrictBound.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end ArtinLSeries
