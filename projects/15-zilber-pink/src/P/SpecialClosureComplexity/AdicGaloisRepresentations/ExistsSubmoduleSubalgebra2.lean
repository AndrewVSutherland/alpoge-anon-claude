import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmoduleSubalgebra

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory B Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition SubalgebraNumberFieldCondition ModelSequenceOfBlowupsCondition_2)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open SpecialClosureComplexity.R (valuationLeOne_6 normLeHeight coeffLeCard integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94)
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open PureShimura.LT (linearMapCompLeft algebraMapIdentity_14 algebraMapMapMulVecEq)
open InvariantKernel (matrixInProof_8)
open scoped IntermediateField
theorem existsSubmoduleSubalgebra_3 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (fullCondition_65 : NumberFieldMatrixCondition) (mk : SubalgebraPrimeCondition_3) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (uniformBoundsArtinLSeries : subgroupInProof_6.N.ArtinLSeriesImpl S) {mm : ℕ} {D U₀ D' factInProof_3} (memSupportIffCoeffSum : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D c)
    (mf' : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.primeInProof_6 S D' c) (polynomialIdentityLog : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_2 S D D' c) (factorialBoundFactorial_2 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D U₀ c N ζ)
    (hSubmoduleBound_6 : ∃ N ≤ submoduleInProof_30, ∃ ζ, PureShimuraBounds.IsAlgebraicSubringCondition submoduleInProof_30 ζ ∧ ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt S D' factInProof_3 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ submoduleInProof_30)
    (factorialBoundCut : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.evalGtSel S D U₀ mm c n₀) (valuationBound_5 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity S D mm f c) (out : PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_2 S D D' mm 1) : ∃ c ≤ PureShimuraBounds.A 70 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.subalgebraInProof_45 S D D' U₀ factInProof_3 f c := by
  obtain ⟨a, _, n0, prodEqZero⟩ := factorialBoundCut
  obtain ⟨N₀, inlInr_2, natDegreeBound, c, _, h⟩ := existsSubmoduleSubalgebra_2 factorialBoundIdentity fullCondition_65 mk pxImpl memSupportIffCoeffSum mf' polynomialIdentityLog factorialBoundFactorial_2 hSubmoduleBound_6 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) ‹_› n0
  obtain ⟨_, st⟩ := uniformBoundsArtinLSeries D
  obtain ⟨b, _, supportEqUpdate⟩ := valuationBound_5
  obtain ⟨o, _, addBoundMinpolyIdentity⟩ : ∃ o ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_2 S D D' mm o := ⟨1, le_trans (by decide) factorialBoundIdentity, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds.A 46 submoduleInProof_30 := hg.trans_le (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 60) (E.existsSubmodulePrime (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 51) factorialBoundIdentity) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ mapDomainEqDegree lo F _ r submoduleZMod_2 tendstoGtAtTop
  obtain ⟨r₁, k₁, r1, colIdentity, f1, fkImpl, u, pl⟩ := prodEqZero y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, subringInProof_24⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have hValuePos_3 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have l2Impl : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have hMap_6 : 2 ≤ Y := by linarith
  have specialisesElim : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, subgroupInProof_6.N.MvPolynomialSubringCondition R U t e F N τ → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ AevalIdentityCondition_5 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ BaseBaseInjAckData D.L e (etaleLam e 𝔱) F ∧ R'.SmoothSmoothBijContDiffOnData σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := valuationEqOne_3 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, valuationIdentity_7, cn, n1, n2Impl, bp⟩ := subringInProof_24 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos tendstoGtAtTop cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast fkImpl) (powAddMulLeMul Z (powBoundInProof_41 Z a) (valuationEqOne_3 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (logLePow_5 Z r1 (mul_pos tendstoGtAtTop cl.1) (colIdentity.trans (powMulPowLePowLeft X a))
          (logLePow_5 Z tendstoGtAtTop cl.1 (valuationEqOne_3 (by linarith)) (valuationEqOne_3 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, mulIdentity_5, cardFactorial_2⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) valuationIdentity_7) (monotoneLe_2 natDegreeBound G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => valuationIdentity_7 ((a.mul_right _).mul_left _), mulIdentity_5,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => valuationIdentity_7 ((a.mul_left _).mul_left _)) cn mulIdentity_5.toLexIdentity, n2Impl, le_trans (by linarith)
        (hg ▸ addLePow_6 Z bp (cardFactorial_2.trans (powMulPowLePowLeft (addLePow_6 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, subgroupInProof_6.N.MvPolynomialSubringCondition R U t e F N τ) Y hMap_6 (st k' y R U t B j gp e F _ mapDomainEqDegree.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (indexDistinct R inlInr_2).1 (indexDistinct R' inlInr_2).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, mulIdentity_5, primeInProof, -, bp⟩ := specialisesElim N τ m cl
    obtain ⟨N', hContinuousEqContinuousOfFinite, bN⟩ := supportEqUpdate k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ mapDomainEqDegree.fac.1 submoduleZMod_2 ev mulIdentity_5 primeInProof
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have expLeNorm := Real.log_natCast_nonneg N
    have logLeMul := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have addBound_3 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have addLePow_2 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, hContinuousEqContinuousOfFinite⟩, bN.trans (powMulPowLePowLeft (le_trans (by linarith) (addLePow_6 Z (valuationEqOne_3 le_rfl)
      (addLePow_2.trans (powAddMulLeMul Z (powBoundInProof_41 Z g) (valuationEqOne_3 addBound_3) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, valuationIdentity_7, mulIdentity_5, primeInProof, n2Impl, bp⟩ := specialisesElim N τ m cl
  have := i.2.1
  have := existsNumberFieldFinrank k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((fullCondition_65 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (powMulPowLePowLeft (addLePow_6 hMap_6 (valuationEqOne_3 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, valuationIdentity_7, ?_, addBoundMinpolyIdentity k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex mapDomainEqDegree ev mulIdentity_5 primeInProof n2Impl m0
    fun l _ z => ?_⟩
  · push_cast
    exact addLePow_6 hMap_6 ((le_add_of_nonneg_right (by positivity)).trans bp) (powMulPowLePowLeft ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact idealSpanIdentity_13 (polynomialEqMatrix R a) (polynomialEqMatrix R' a') (lo _ γ γ' (matrixIff_2.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
