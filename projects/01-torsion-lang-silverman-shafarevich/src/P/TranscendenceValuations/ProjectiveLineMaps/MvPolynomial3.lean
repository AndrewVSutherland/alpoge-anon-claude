import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalHneTop
import P.TranscendenceValuations.ProjectiveLineMaps.Subst

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial Height

theorem C.mvPolynomialInProof_142 : mvPolynomialInProof_2.logHeightDistinct := by
  intro L ι κ _ _ _ row J c hJImpl hR hc hTotalDegreeLePow
  obtain ⟨c', hc', hk, hh⟩ := logHeightDistinct row J hJImpl hR ⟨c, hc, hTotalDegreeLePow⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.SiegelImpl.logLePow_15 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.mvPolynomialInProof_291 : mvPolynomialInProof_2.matrixLeSubmodule := by
  intro L _ _ m M U submoduleInProof Z submoduleInProof_682 hOneIdentity_23 hU hZImpl hcard
  obtain ⟨matrixInProof_7, hEx, h⟩ := matrixLeSubmodule submoduleInProof_682 hU Z (fun z hz => (hZImpl z hz).1) (fun z hz => (hZImpl z hz).2) hcard
  exact ⟨matrixInProof_7, hEx, fun z hz hEIdentity_2 => by simpa using h z hz hEIdentity_2⟩

theorem C.mvPolynomialInProof_520 : mvPolynomialInProof_2.evalNeEvalEval := by
  intro L _ m E G B₀ B₁ h0H1_2 B₁' hG h0 h1 h0Impl h1Impl
  obtain ⟨H, hH, logHeightLeFinrank⟩ := evalNeEvalEval hG B₀ B₁ h0H1_2 B₁' h0 h1 h0Impl h1Impl
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have hNeInProof : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (h0H1_2.eval y / B₁'.eval y) G = 0
  rw [logHeightLeFinrank x y hx hy, mul_eq_zero, or_iff_right hNeInProof]

theorem C.mvPolynomialInProof_511 : mvPolynomialInProof_2.xMemCard := by
  intro L _ m intermediateFieldInProof intermediateFieldInProof_131 prodMulDistribHprod
  obtain ⟨⟨F, hcard, hF, -, -, hcov, hPolynomialMembership⟩, ⟨S, hS, hSLeStep⟩, -⟩ := xMemCard intermediateFieldInProof_131 prodMulDistribHprod
  refine ⟨⟨F, hcard, fun z hz => ?_, fun submoduleInProof submoduleInProof_682 => ⟨(hF submoduleInProof submoduleInProof_682).2.1, fun Z hZImpl h1 h2 hc =>
    hPolynomialMembership submoduleInProof submoduleInProof_682 Z (fun z hz => hZImpl z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (hSLeStep x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ polynomialEvalEval intermediateFieldInProof from hz))
  exact ⟨f, hf, hzf⟩

end ProjectiveLineDynamics
