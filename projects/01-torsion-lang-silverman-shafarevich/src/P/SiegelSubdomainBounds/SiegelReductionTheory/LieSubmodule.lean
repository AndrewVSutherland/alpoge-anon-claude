import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.Matrix
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap
import P.SiegelSubdomainBounds.SiegelReductionTheory.MvPolynomial
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcMin
import P.SiegelSubdomainBounds.SiegelReductionTheory.MinLtMin

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma wEqZero_24 (hL3 : SubmoduleFinrankCondition) (frameInProof_10 : LieSubmoduleCondition) {𝔩 : Lie g} {τ : Pt g}
    (hN : SubSubmoduleCondition 𝔩 τ) {W : matrixSymplecticGroup g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have hYIdentity_2 : ∀ Z ∈ submoduleInProof_2 𝔩, (toR W * Z).trace = 0 := by
    intro Z hZImpl
    have hZ' : Z ∈ submoduleInProof_81 {A : matrixSymplecticGroup g ℚ | ∀ B ∈ ({W} : Set (matrixSymplecticGroup g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) hZImpl
    exact ((hL3 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (frameInProof_10 g 𝔩 τ hN).2.1 _ hR hYIdentity_2
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma mvPolynomialIdentity_65 (X : matrixSymplecticGroup g ℚ) : ∃ (B : matrixSymplecticGroup g ℤ) (k : ℤ), k ≠ 0 ∧ derivationInProof B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) (fun p => X p.1 p.2)
  choose z hz using fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [derivationInProof, this, zsmul_eq_mul]

private def derivationInProof_102 (N : ℕ) (v : DerivationConstLinOrdCases g ℤ) : Set (matrixSymplecticGroup g ℚ) :=
  {X | ∃ (B : matrixSymplecticGroup g ℤ) (k : ℤ), k ≠ 0 ∧ derivationInProof B = (k : ℚ) • X ∧ (N : ℚ) • derivationInProof B = derivationInProof (eNNRealIdentity v B)}

private lemma derivationIff_5 (hL3 : SubmoduleFinrankCondition) (frameInProof_10 : LieSubmoduleCondition) {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ)
    {N : ℕ} (inlInr : 0 < N) {v : DerivationConstLinOrdCases g ℤ}
    (hvImpl : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0) (X : matrixSymplecticGroup g ℚ) :
    X ∈ 𝔩 ↔ X ∈ derivationInProof_102 N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := mvPolynomialIdentity_65 X
    refine ⟨B, k, hk, hB, ?_⟩
    have hMatrixBound_2 : derivationInProof B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • derivationInProof B - derivationInProof (eNNRealIdentity v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ hMatrixBound_2) (hvImpl B).1
    exact sub_eq_zero.mp (wEqZero_24 hL3 frameInProof_10 hN hW (hvImpl B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (hvImpl B).1
    have hNeInProof : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast inlInr.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hNeInProof, one_smul] at h

private lemma mvPolynomialBoundedDegree (K : ℝ) : {v : DerivationConstLinOrdCases g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v hvImpl
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((hvImpl p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((hvImpl p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma lieInProof_117 (hL3 : SubmoduleFinrankCondition) (frameInProof_10 : LieSubmoduleCondition) (hS : LieDerivationCondition) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N ∧ ∃ τ, MatrixIsSymmHermiteHermiteData c τ ∧ SubSubmoduleCondition 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((mvPolynomialBoundedDegree (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, SubSubmoduleCondition 𝔩 τ ∧ ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨inlInr, τ, hN, hvImpl⟩ lieInProof_138 ⟨-, τ', hN', hv'⟩
    ext X
    rw [derivationIff_5 hL3 frameInProof_10 hN inlInr hvImpl, derivationIff_5 hL3 frameInProof_10 hN' inlInr hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, hvImpl⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, hvImpl⟩

theorem lieSubmodule : RelBoundSubmoduleSubmoduleCondition_2 := by
  intro g c N hc
  exact lieInProof_117 analyticAtValuationSubring submoduleInProof_102 (minLtMin coefficientNormInProof_2 analyticAtValuationSubring submoduleInProof_102 matrixInProof_150 kroneckerMapInProof mvPolynomialInProof_101 hcMin) g c N hc

end SiegelModularVarieties
