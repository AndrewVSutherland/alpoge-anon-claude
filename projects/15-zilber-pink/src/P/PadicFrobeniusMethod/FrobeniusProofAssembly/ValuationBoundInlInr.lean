import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DetNeZeroOfLeftInverseToLin
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.H
open Polynomial Finset Matrix Dt PureShimura.L
variable {n : ℕ} {L : LieLattice n} {S : Finset ℂ} {P : ℚ[X]}
theorem valuationBoundInlInr (sp : SpecialPointFrobenius.PolynomialNatDegreeCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : MatrixSubringCondition_35 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' valuationBound h₀ h ⟨inlInr_2, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, DetTopCondition D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ cardEqNatDegree δ, ‖b‖ = 1 := fun δ h =>
    have := auImpl D x valuationBound.1.1 δ h.1.1 h.2.1 ((submoduleIff (W := LinearMap.eqLocus (toLin' (matrixInProof_4 δ)) LinearMap.id)).2
      (fun a m => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (h.2.2 a m))) valuationBound.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨algebraicIndependentIff_2 _, aevalIff_27.1 m⟩)⟩
  have smImpl : ∀ {g : FlipCondition D.n ℚ} {v : MatrixMvPolynomialCondition D.n ℂ} {b : ℂ} (N : ℕ), idealSpan_3 ℂ g *ᵥ v = b • v → idealSpan_3 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, l2Impl⟩ := evalIdentity_9 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun submoduleMatrix i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (aevalEqZeroOfDvdAevalEqZeroMinpoly s).den rangeIdentity_2 mvPolynomialInProof_326 (R := N) cardLeN_2 inlInr_2 (fun i j => by
    have := congrArg (fun B : FlipCondition D.n ℚ => (B i j : ℂ)) hA
    simp only [SubgroupZModCondition.isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ isIntegralAlgebraMapIsIntegral _) fun b m => by
      obtain ⟨v, v0, e⟩ := idealSpanIdentity_3 m
      exact ⟨isIntegralCard (hA ▸ isIntegralInProof_24 A) (smImpl N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x valuationBound
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ cardEqNatDegree δ₀, ∃ a : ℂ, NilIsNilpotentEngelCases (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, idealSpan_3 ℂ δ₀ *ᵥ v = b • v → idealSpan_3 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := l2Impl δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := idealSpanIdentity_3 m
    exact ⟨r, isIntegralCard i (smImpl N' (hr v e)) v0, (a δ h).2 r ((aevalEqZeroOfDvdAevalEqZeroMinpoly (a δ h).1).zModIff (hr v e) v0), hr⟩
  choose Z hZImpl using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => smImpl N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => smImpl N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 submoduleMatrix, h.2.1, of Z, of Z', Matrix.ext fun i j => (hZImpl i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end PureShimura.PadicFrobenius.H
