import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition2
import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.AbcPolynomialMethod.TowerConstants.SizeHeight
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SizesEqSubringMembership
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework Arithmetic.E

theorem arithmeticCastNonneg (hECImpl : PrimeNeZeroCondition_68) :
    MaxLogCondition_4 := by
  intro A d n J t 𝔖 hn hT hK differentiableOnEqExp h𝔖 hliftsInProof
  have hc := Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_2 d
  have hB := AbcPolynomialMethod.containsSpecialLinearMax hT hK (AbcPolynomialMethod.logLeT_2 hn hT hK differentiableOnEqExp)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.hLe_6.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hpowImpl : ∀ k ≤ WidthExponentTheory.maxInProof_5 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := WidthExponentTheory.resPrimes @WidthExponentTheory.dependsOnHbaseOrder d hc n J t
      (Q := fun p _ _ _ 𝒥 => LamCondition_5 (p := p) 𝒥)
    (fun p η Λ => hECImpl p (A.res p) n η Λ hn) hn hT hK differentiableOnEqExp
  have hη : 3 * LeFloorIffPrimesTheory.subringMembership t < 1 - 1 / 2 := by
    have : LeFloorIffPrimesTheory.subringMembership t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, logInProof_11, hζ⟩ := primesRes_2 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.hBBound; omega) (by linarith) hη (hpowImpl _ (by unfold WidthExponentTheory.maxInProof_5; omega))
    (by linarith [hB.powBoundInProof_9]) hlifts
  let W : LeFloorIffPrimesTheory.PairMemDomUpperData d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', logInProof_11, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hHsizeIdentity, hc₀, -, hζ', -, hκ', hlam⟩ :=
    sizesEqSubringMembership (Arithmetic.E.PairMemDomUpperData.filterInProof.leTransLtOfLtOfLe Arithmetic.E.PairMemDomUpperData.filterInProof.leTransOneLePow)
      (LeFloorIffPrimesTheory.PairMemDomUpperData.hzErr LeFloorIffPrimesTheory.PairMemDomUpperData.hzCastNonneg)
      (LeFloorIffPrimesTheory.PairMemDomUpperData.logPowBound Arithmetic.E.PairMemDomUpperData.partsDep)
      LeFloorIffPrimesTheory.PairMemDomUpperData.powBoundLog LeFloorIffPrimesTheory.PairMemDomUpperData.ZetaCarrier.logTpos W 𝔖 h𝔖 hliftsInProof
  refine ⟨S, hnum, by rw [hc₀]; exact hB, hHsizeIdentity, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.subInProof P hP
  rw [hζ', hκ', hlam]
  exact (hζ P hlo hhi).2

theorem arithmeticAllDegreesForm_16 : ArithmeticAllDegreesFormCondition_91 := arithmeticCastNonneg

end Arithmetic.AllDegreesForm
