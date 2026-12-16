import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem mulIdentity_1348 {q : FlipCondition n ℂ} (hq : qᴴ = q) (hqqImpl : q * q = q) (A : FlipCondition n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * hqqImpl * Aᴴ

theorem traceIdentity_106 {p : FlipCondition n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : FlipCondition n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem traceIdentity_93 {p q : FlipCondition n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqqImpl : q * q = q) (N : FlipCondition n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * hqqImpl * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem traceIdentity_108 {p q : FlipCondition n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqqImpl : q * q = q) (N : FlipCondition n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have hMulEqLinearCombination : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) hqqImpl
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [traceIdentity_93 hp hpp hq hqqImpl, traceIdentity_93 hp hpp hq' hMulEqLinearCombination, traceIdentity_106 hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem traceNonneg_3 (A : FlipCondition n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem normIdentity_73 {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem mulIdentity_1309 {t p q N Ni : FlipCondition n ℂ} (httImpl : t * t = 1) (hN : Nᴴ = t * Ni * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqqImpl : q * q = q)
    (evalEqSuccAbove : t * p = p ∨ t * p = -p) (cardLeIntermediateField : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * Ni)‖ ≤ (trace (t * Ni * t * N)).re ∧ (trace (p * N * q * Ni) = 0 → p * N * q = 0) := by
  have hNi : Ni = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(httImpl * Ni * t * t) - Ni * httImpl
  have c : trace (p * N * q * Ni) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [hNi, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * Ni) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * Ni) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases evalEqSuccAbove with h1 | h1 <;> rcases cardLeIntermediateField with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := traceIdentity_93 hp hpp hq hqqImpl N
  have h0 := traceNonneg_3 (p * N * q)
  have hs : trace (t * Ni * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← traceIdentity_108 hp hpp hq hqqImpl N, ← hN, trace_mul_comm]
  have mulIdentity_16 : ‖trace (p * N * q * Ni)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← normIdentity_73 h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [mulIdentity_16, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (traceNonneg_3 (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (traceNonneg_3 ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem mulIdentity_926 {B valuationSubringTotalDegree P A A' : FlipCondition n ℂ} (htargetInProof : B * valuationSubringTotalDegree = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * valuationSubringTotalDegree)ᴴ = B * A' * valuationSubringTotalDegree := by
  have hMulEqConjTransposeMul : valuationSubringTotalDegreeᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, htargetInProof, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(valuationSubringTotalDegreeᴴ * Aᴴ * Bᴴ) * htargetInProof + valuationSubringTotalDegreeᴴ * Aᴴ * hP * valuationSubringTotalDegree + valuationSubringTotalDegreeᴴ * h * valuationSubringTotalDegree -
    valuationSubringTotalDegreeᴴ * hP * A' * valuationSubringTotalDegree + hMulEqConjTransposeMul * B * A' * valuationSubringTotalDegree

theorem mulIdentity_1203 {B valuationSubringTotalDegree K θ a : FlipCondition n ℂ} (htargetInProof : B * valuationSubringTotalDegree = 1) (hBB' : valuationSubringTotalDegree * B = 1) (hP : Bᴴ * B = -(K * θ))
    (hMulIdentity_20 : θᴴ * K = K * θ) (hBB : (B * θ * valuationSubringTotalDegree)ᴴ = B * θ * valuationSubringTotalDegree) (ha1Impl : a * a = a) (ha2Impl : aᴴ * K = K * a)
    (ha3Impl : θ * a = a ∨ θ * a = -a) :
    (B * a * valuationSubringTotalDegree)ᴴ = B * a * valuationSubringTotalDegree ∧ (B * a * valuationSubringTotalDegree) * (B * a * valuationSubringTotalDegree) = B * a * valuationSubringTotalDegree ∧
    ((B * θ * valuationSubringTotalDegree) * (B * a * valuationSubringTotalDegree) = B * a * valuationSubringTotalDegree ∧ (B * a * valuationSubringTotalDegree) * (B * θ * valuationSubringTotalDegree) = B * a * valuationSubringTotalDegree ∨
     (B * θ * valuationSubringTotalDegree) * (B * a * valuationSubringTotalDegree) = -(B * a * valuationSubringTotalDegree) ∧ (B * a * valuationSubringTotalDegree) * (B * θ * valuationSubringTotalDegree) = -(B * a * valuationSubringTotalDegree)) := by
  have hH : (B * a * valuationSubringTotalDegree)ᴴ = B * a * valuationSubringTotalDegree := by
    refine mulIdentity_926 htargetInProof hP ?_
    rcases ha3Impl with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * hMulIdentity_20 - c * K - ha2Impl + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * hMulIdentity_20 - c * K + ha2Impl + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * valuationSubringTotalDegree + B * ha1Impl * valuationSubringTotalDegree, ?_⟩
  rcases ha3Impl with h | h
  · have e : (B * θ * valuationSubringTotalDegree) * (B * a * valuationSubringTotalDegree) = B * a * valuationSubringTotalDegree := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * valuationSubringTotalDegree + B * h * valuationSubringTotalDegree
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, hBB] at this
  · have e : (B * θ * valuationSubringTotalDegree) * (B * a * valuationSubringTotalDegree) = -(B * a * valuationSubringTotalDegree) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * valuationSubringTotalDegree + B * h * valuationSubringTotalDegree
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, hBB] at this

theorem traceIdentity_101 {B valuationSubringTotalDegree : FlipCondition n ℂ} (hBB' : valuationSubringTotalDegree * B = 1) (X : FlipCondition n ℂ) : trace (B * X * valuationSubringTotalDegree) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem mulIdentity_882 {K θ G matrixSubmoduleZMod π π₀ B valuationSubringTotalDegree : FlipCondition n ℂ} (htargetInProof : B * valuationSubringTotalDegree = 1) (hBB' : valuationSubringTotalDegree * B = 1) (hB : Bᴴ * B = -(K * θ))
    (hMulEqOne_7 : θ * θ = 1) (hMulIdentity_20 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * matrixSubmoduleZMod)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (hq1Impl : π₀ * π₀ = π₀) (hq2Impl : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * matrixSubmoduleZMod)‖ ≤ (trace (θ * matrixSubmoduleZMod * θ * G)).re ∧ (trace (π * G * π₀ * matrixSubmoduleZMod) = 0 → π * G * π₀ = 0) := by
  have hBB : (B * θ * valuationSubringTotalDegree)ᴴ = B * θ * valuationSubringTotalDegree := mulIdentity_926 htargetInProof hB (by linear_combination (norm := noncomm_ring) -(hMulIdentity_20 * θ))
  have hNsubH : (B * G * valuationSubringTotalDegree)ᴴ = B * (θ * matrixSubmoduleZMod * θ) * valuationSubringTotalDegree :=
    mulIdentity_926 htargetInProof hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * hMulEqOne_7 * matrixSubmoduleZMod * θ)
  obtain ⟨powerSeriesCoeff_14, idealValuationSubring, idealMvPolynomial_4⟩ := mulIdentity_1203 htargetInProof hBB' hB hMulIdentity_20 hBB hp1 hp2 hp3
  obtain ⟨hSpectrum, hInrMulIdentity, inrInProof⟩ := mulIdentity_1203 htargetInProof hBB' hB hMulIdentity_20 hBB hq1Impl hq2Impl hq3
  have httImpl : (B * θ * valuationSubringTotalDegree) * (B * θ * valuationSubringTotalDegree) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * valuationSubringTotalDegree + B * hMulEqOne_7 * valuationSubringTotalDegree + htargetInProof
  have hN : (B * G * valuationSubringTotalDegree)ᴴ = (B * θ * valuationSubringTotalDegree) * (B * matrixSubmoduleZMod * valuationSubringTotalDegree) * (B * θ * valuationSubringTotalDegree) := by
    rw [hNsubH]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * matrixSubmoduleZMod * valuationSubringTotalDegree * B * θ * valuationSubringTotalDegree) - B * θ * matrixSubmoduleZMod * hBB' * θ * valuationSubringTotalDegree
  have core := mulIdentity_1309 httImpl hN powerSeriesCoeff_14 idealValuationSubring hSpectrum hInrMulIdentity (idealMvPolynomial_4.imp (·.1) (·.1)) (inrInProof.imp (·.2) (·.2))
  have e1 : (B * π * valuationSubringTotalDegree) * (B * G * valuationSubringTotalDegree) * (B * π₀ * valuationSubringTotalDegree) * (B * matrixSubmoduleZMod * valuationSubringTotalDegree) = B * (π * G * π₀ * matrixSubmoduleZMod) * valuationSubringTotalDegree := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (valuationSubringTotalDegree * B) * π₀ * (valuationSubringTotalDegree * B) * matrixSubmoduleZMod * valuationSubringTotalDegree +
      B * π * G * hBB' * π₀ * (valuationSubringTotalDegree * B) * matrixSubmoduleZMod * valuationSubringTotalDegree + B * π * G * π₀ * hBB' * matrixSubmoduleZMod * valuationSubringTotalDegree
  have e2 : (B * θ * valuationSubringTotalDegree) * (B * matrixSubmoduleZMod * valuationSubringTotalDegree) * (B * θ * valuationSubringTotalDegree) * (B * G * valuationSubringTotalDegree) = B * (θ * matrixSubmoduleZMod * θ * G) * valuationSubringTotalDegree := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * matrixSubmoduleZMod * (valuationSubringTotalDegree * B) * θ * (valuationSubringTotalDegree * B) * G * valuationSubringTotalDegree +
      B * θ * matrixSubmoduleZMod * hBB' * θ * (valuationSubringTotalDegree * B) * G * valuationSubringTotalDegree + B * θ * matrixSubmoduleZMod * θ * hBB' * G * valuationSubringTotalDegree
  have e3Impl : (B * π * valuationSubringTotalDegree) * (B * G * valuationSubringTotalDegree) * (B * π₀ * valuationSubringTotalDegree) = B * (π * G * π₀) * valuationSubringTotalDegree := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (valuationSubringTotalDegree * B) * π₀ * valuationSubringTotalDegree + B * π * G * hBB' * π₀ * valuationSubringTotalDegree
  rw [e1, traceIdentity_101 hBB', e2, traceIdentity_101 hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [e3Impl] at h0
  linear_combination (norm := noncomm_ring) valuationSubringTotalDegree * h0 * B - hBB' * (π * G * π₀) * (valuationSubringTotalDegree * B) - (π * G * π₀) * hBB'

theorem mulIdentity_1284 {A B : FlipCondition n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem mulIdentity_871 {A B : FlipCondition n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem conjTransposeApplyEq_3 (A : FlipCondition n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem conjTransposeApplyEq_2 (A : FlipCondition n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem aevalMvPolynomial_2 : UltrafilterDerivationCondition_2 := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨constantZeroImpl, a0, hS⟩ : ∃ S : FlipCondition D.n ℝ, Sᵀ = S ∧ S * S = -(isKillingDistinct D.L ℝ * PureShimura.L.matrixInProof_21 D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨intermediateFieldFrame, tendstoGtAtTop⟩ := (isUnit_of_mul_isUnit_left (x := constantZeroImpl) (y := constantZeroImpl) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have submoduleSubsetSpan := mul_eq_one_comm.1 tendstoGtAtTop
  have hMulDistinct_2 : (isKillingDistinct D.L ℝ).map ((↑) : ℝ → ℂ) = isKillingDistinct D.L ℂ := by ext i j; simp [isKillingDistinct]
  have hKQ : (isKillingDistinct D.L ℚ).map ((↑) : ℚ → ℂ) = isKillingDistinct D.L ℂ := by ext i j; simp [isKillingDistinct]
  have htKImpl : (PureShimura.L.matrixInProof_21 D.L x)ᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * PureShimura.L.matrixInProof_21 D.L x := by
    have e := PureShimura.L.mulIdentity_13 (L := D.L) x
    simp only [PureShimura.L.matrixInProof_21, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := PureShimura.L.MvPolynomialIsHomogeneousCondition.isKillingDistinct hg hgg
  have liftInProof_38 : InvariantKernel.matrixInProof_8 g.1 * InvariantKernel.matrixInProof_8 g⁻¹.1 = 1 := by
    simp only [InvariantKernel.matrixInProof_8]
    rw [← mulIdentity_871, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have hMvPolynomialAeval_2 : (InvariantKernel.matrixInProof_8 g.1)ᴴ * isKillingDistinct D.L ℂ * InvariantKernel.matrixInProof_8 g.1 = isKillingDistinct D.L ℂ := by
    simp only [InvariantKernel.matrixInProof_8]
    rw [conjTransposeApplyEq_2, ← hKQ, ← mulIdentity_871, ← mulIdentity_871, hgk]
  have hGK : (InvariantKernel.matrixInProof_8 g.1)ᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * InvariantKernel.matrixInProof_8 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((InvariantKernel.matrixInProof_8 g.1)ᴴ * isKillingDistinct D.L ℂ) * liftInProof_38 + hMvPolynomialAeval_2 * InvariantKernel.matrixInProof_8 g⁻¹.1
  have hMulEqOne_7 : θ * θ = 1 := by
    rw [hθ, ← mulIdentity_1284, PureShimura.L.matrixEqOne_6 h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have hMulIdentity_20 : θᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * θ := by
    rw [hθ, conjTransposeApplyEq_3, ← hMulDistinct_2, ← mulIdentity_1284, ← mulIdentity_1284, htKImpl]
  have hB0' : -(isKillingDistinct D.L ℝ * PureShimura.L.matrixInProof_21 D.L x) = constantZeroImplᵀ * constantZeroImpl := by rw [a0, hS]
  have hB : (constantZeroImpl.map ((↑) : ℝ → ℂ))ᴴ * constantZeroImpl.map (↑) = -(isKillingDistinct D.L ℂ * θ) := by
    rw [conjTransposeApplyEq_3, ← mulIdentity_1284, ← hB0', hθ, ← hMulDistinct_2, ← mulIdentity_1284]
    ext i j
    simp
  have htargetInProof : constantZeroImpl.map ((↑) : ℝ → ℂ) * intermediateFieldFrame.map (↑) = 1 := by
    rw [← mulIdentity_1284, tendstoGtAtTop]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : intermediateFieldFrame.map ((↑) : ℝ → ℂ) * constantZeroImpl.map (↑) = 1 := by
    rw [← mulIdentity_1284, submoduleSubsetSpan]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : FlipCondition D.n ℚ, (W.matrixInProof_6 A).map ((↑) : ℝ → ℂ) = InvariantKernel.matrixInProof_8 A := fun A => by
    ext i j; simp [W.matrixInProof_6, InvariantKernel.matrixInProof_8]
  have hhs : ((mvPowerSeriesDvdDiagonal D x g : ℝ) : ℂ) = trace (θ * InvariantKernel.matrixInProof_8 g⁻¹.1 * θ * InvariantKernel.matrixInProof_8 g.1) := by
    rw [hθ, ← hm, ← hm, ← mulIdentity_1284, ← mulIdentity_1284, ← mulIdentity_1284]
    simp [mvPowerSeriesDvdDiagonal, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := hπ π₀ (by simp)
  have c := mulIdentity_882 htargetInProof hBB' hB hMulEqOne_7 hMulIdentity_20 hGK a1 a2 a3 b1Impl b2Impl b3Impl
  have e : mvPowerSeriesDvdDiagonal D x g = (trace (θ * InvariantKernel.matrixInProof_8 g⁻¹.1 * θ * InvariantKernel.matrixInProof_8 g.1)).re := by rw [← hhs, Complex.ofReal_re]
  rw [e]
  exact c

end PureShimura.AdicIndexBounds
