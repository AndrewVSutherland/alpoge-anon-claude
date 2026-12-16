module
public import P.RationalPointApproximation.TruncationBounds.ToFLeMatrix
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OnePoint
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem stepIdentityCeilIntCast_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStepWithin (natAbsInlBound z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [stepIdentity_20, stepIdentity_20, Int.ceil_intCast]
  · rw [stepIdentity_20]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [stepIdentity_20]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem intervalIntegrableGtVolume_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.isIntegralToSubring G (natAbsInlBound z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, hvImpl⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • toZeroMatrix v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [toZeroMatrix, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [toZeroMatrix]
      field_simp
  have hRangeNotMem : (toZeroMatrix v).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have e : (fun θ => 𝔟.isIntegralToSubring G (natAbsInlBound z θ)) = fun θ => 𝔟.isIntegralToSubring (toZeroMatrix v) (OfLeAddMulInfiniteTheory.natAbsInlBound θ z) := by
    funext θ
    exact SaturatedFamily.addIdentityHgEq hRangeNotMem 𝔟 hG hvImpl _
  rw [e]
  exact OfLeAddMulInfiniteTheory.intervalIntegrableGtMatrix_2 𝔟 v z

theorem toFInProof_8 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem resIdentity_53 (z : M.F) (θ : ℝ) : Z.resInProof (natAbsInlBound z θ) = natAbsInlBound (Z.resInProof z) θ := by
  apply L2Filtration.ext
  funext a
  rw [resEqRed, stepIdentity_20, stepIdentity_20, resEqRed]

theorem toFLeRes {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.isIntegralToSubring (toF g) z ≤ (Z.resInProof_4 𝔟).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) + Z.valuationIdentity 𝔟 x q := by
  have hHcoordEachIdentity := toFInProof_8 (𝔽 := 𝔽) hg
  have hdx : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hi1 := intervalIntegrableGtVolume_3 𝔟 hHcoordEachIdentity z
  have hi2Impl := intervalIntegrableGtVolume_3 (Z.resInProof_4 𝔟) hdx (Z.resInProof z)
  have hptImpl : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.isIntegralToSubring (toF g) (natAbsInlBound z θ) ≤
      (Z.resInProof_4 𝔟).isIntegralToSubring (toZeroMatrix x) (natAbsInlBound (Z.resInProof z) θ) + Z.valuationIdentity 𝔟 x q := by
    intro θ hθ
    have hz := stepIdentityCeilIntCast_2 hlo hhi hθ
    have hz' := Z.supportMonomialRes_2 hz
    rw [Z.resIdentity_53] at hz'
    have hs := Z.toFLeMatrix_2 h hg hgx hz hq
    rw [Z.resIdentity_53] at hs
    rw [SaturatedFamily.natAbsInlBoundEq hHcoordEachIdentity 𝔟 hz, SaturatedFamily.natAbsInlBoundEq hdx (Z.resInProof_4 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (hi2Impl.add intervalIntegrable_const) hptImpl
  rw [intervalIntegral.integral_add hi2Impl intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [SaturatedFamily.natAbsIdentity_8 hHcoordEachIdentity 𝔟 z, SaturatedFamily.natAbsIdentity_8 hdx (Z.resInProof_4 𝔟) (Z.resInProof z)]
  simpa using hmono

theorem toFLeStepRes (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.isIntegralToSubring (toF g) z ≤ (Z.stepRes c).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) + Z.ValuationLamCondition c x q := by
  have hHcoordEachIdentity := toFInProof_8 (𝔽 := 𝔽) hg
  have hdx : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).isIntegralToSubring (toF g) z - if a < 0 then z.firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.isIntegralToSubring (toF g) z)
      (by rw [SaturatedFamily.constEqMatrix_2 hHcoordEachIdentity, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [SaturatedFamily.constEqMatrix_2 hHcoordEachIdentity, L2Filtration.topIdentity_3])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.stepRes c).step a).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) - if a < 0 then (Z.resInProof z).firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 (Z.stepRes c) (fun 𝔟 => 𝔟.isIntegralToSubring (toZeroMatrix x) (Z.resInProof z))
      (by rw [SaturatedFamily.constEqMatrix_2 hdx, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [SaturatedFamily.constEqMatrix_2 hdx, L2Filtration.topIdentity_3])
  have hO := Z.integrableGtValuationIdentity c x q
  have hm : (Z.resInProof z).firstMoment = z.firstMoment := (Z.resIdentity_2 z).1
  have hptImpl : ∀ a, ((c.step a).isIntegralToSubring (toF g) z - if a < 0 then z.firstMoment else 0) ≤
      (((Z.stepRes c).step a).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) - if a < 0 then (Z.resInProof z).firstMoment else 0) +
        Z.valuationIdentity (c.step a) x q := by
    intro a
    have hs := Z.toFLeRes (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.stepRes c).step a = Z.resInProof_4 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.isIntegralToSubring (toF g) z = ∫ a, ((c.step a).isIntegralToSubring (toF g) z - if a < 0 then z.firstMoment else 0) := rfl
    _ ≤ ∫ a, ((((Z.stepRes c).step a).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) -
          if a < 0 then (Z.resInProof z).firstMoment else 0) + Z.valuationIdentity (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) hptImpl
    _ = (Z.stepRes c).isIntegralToSubring (toZeroMatrix x) (Z.resInProof z) + Z.ValuationLamCondition c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
