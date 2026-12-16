import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimesGam
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)
theorem gamTraceEnd : PrimeSubalgebraCondition_2 := by
  intro subalgebraInProof_271 detPow mulEqIsOfFinOrder D r₀ tendstoGtAtTop
  obtain ⟨isAdicCompleteIdeal_2, hDetPow_3, hA⟩ := detPow D.n
  choose gam_2 traceEnd gam_17 hcTImpl using fun q : Nat.Primes => (mulEqIsOfFinOrder D.n q.1).ex
  have hRelativeInequalityAtSubring_9 : ∀ q : ℕ, PureShimuraBounds.Y.RelativeInequalityAt ((PureShimuraBounds.Y.subringInProof_5 D.n).depGt (PureShimuraBounds.Y.subringInProof_5 q)) (PureShimuraBounds.Y.subringInProof_5 (if h : q.Prime then gam_2 ⟨q, h⟩ else 1)) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) := fun q => by
    split_ifs with h
    exacts [traceEnd ⟨q, h⟩, inferInstance]
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then gam_2 ⟨q, h⟩ else 1)
  have powerSeries : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact gam_17 _
    · rw [dif_neg h]; exact one_pos
  have TotalDegreeValuationSubringCondition_2 : ∀ q : Nat.Primes, q.1 ∣ r₀ → gam_2 q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then gam_2 ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd tendstoGtAtTop hq)))
    rwa [dif_pos q.2] at this
  refine ⟨isAdicCompleteIdeal_2 * T, mul_pos hDetPow_3 powerSeries, fun p _ x 𝔱 δ' g f pairIdentity valuationBound it _ _ hg => ?_⟩
  have e : ∀ a, matrixInProof_4 δ' *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : matrixInProof_4 δ' *ᵥ x = x := by
    have : Submodule.span ℝ (isAdicCompleteIdeal '' (𝔱 : Set (MatrixMvPolynomialCondition D.n ℚ))) ≤ LinearMap.eqLocus (matrixInProof_4 δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg isAdicCompleteIdeal (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this valuationBound.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := subalgebraInProof_271 D x valuationBound.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, hSubringGtMvPolynomial⟩ := hA δ' f p pairIdentity hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff hDetPow_3.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow pairIdentity.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (mapPowPowNeZero hSubringGtMvPolynomial T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, hCoeffMemSubring⟩ : ∃ G : FlipCondition D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [aevalCast, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ isAdicCompleteIdeal_2 := by
    rw [← hB, hG]
    exact (castInProof_29 _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (castInProof_29 _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (isAdicCompleteIdeal_2 * T)).map (· q)
  rw [hCoeffMemSubring, castInProof_29, hB]
  exact aevalEqPow_8 G P f isAdicCompleteIdeal_2 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := TotalDegreeValuationSubringCondition_2 q.1 hq
    rw [hs, pow_mul, hcTImpl q.1 ζ f pairIdentity h, one_pow]
end PureShimura.SpecialPointFrobenius
