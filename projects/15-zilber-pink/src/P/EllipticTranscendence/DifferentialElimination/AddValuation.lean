import Mathlib
import P.EllipticTranscendence.DifferentialElimination.UntopD
import P.EllipticTranscendence.DifferentialElimination.AddValuation2
import P.EllipticTranscendence.DifferentialElimination.PolynomialIntermediateField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AddValuationMapLtSumTheory

open MvPolynomial IsogenyEstimates.E IsogenyEstimates.G

theorem lamInlInr_3 : IsogenyEstimates.X.injectiveNeSubmatrix := by
  intro F _ _ z δ ξ lam m hδ FractionRingMvPolynomialCarrier _ _ η hG w hw inlInr_2 hi'0InProof hdegImpl ht varsX_3
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have htrImpl : Transcendental (intermediateFieldInProof_26 z η) (η w) := MonMaxSynthPendingDepthTheory.transcendentalIntermediateField_2 z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier ≤ δ ^ 10 := by
    rw [MonMaxSynthPendingDepthTheory.finrankIdentity_61 z η w hw]
    simpa [matrixZMod] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier := by
    apply FiniteDimensional.of_finrank_pos
    rw [MonMaxSynthPendingDepthTheory.finrankIdentity_61 z η w hw]
    exact Module.finrank_pos
  have hVarsSubsetUniv : inlInr_2.vars ⊆ univFilter_4 z := by
    intro i hi
    have h1 := hi'0InProof.1.1 hi
    simp only [finitePlaceEqFinrank, univFilter_4, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have hInlInrDistinct_4 : inlInr_2 ≠ 0 := by
    intro h
    apply hi'0InProof.1.2
    rw [h]
    simp
  set N := aeval (MonMaxSynthPendingDepthTheory.polynomialIntermediateField z η w) inlInr_2 with hN
  have hPolynomialEqAeval : Polynomial.aeval (η w) N = aeval η inlInr_2 := MonMaxSynthPendingDepthTheory.polynomialEqAeval_13 z η w hw inlInr_2 hVarsSubsetUniv
  have hNe : aeval η inlInr_2 ≠ 0 := MonMaxSynthPendingDepthTheory.aevalNeZero_4 z η hind inlInr_2 hVarsSubsetUniv hInlInrDistinct_4
  have inlInr : N ≠ 0 := by
    intro h
    apply hNe
    rw [← hPolynomialEqAeval, h, map_zero]
  have hNdImpl : N.natDegree ≤ δ ^ 14 := (MonMaxSynthPendingDepthTheory.aevalLeTotalDegree_12 z η w inlInr_2).trans hdegImpl
  let ι := {nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ) //
    (∃ π, AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) ∧ 0 < nu (aeval η inlInr_2)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := addValuationInProof_2 (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier (η w) htrImpl hfin N (δ ^ 10) (δ ^ 14) inlInr hNdImpl hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [hPolynomialEqAeval]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have hCardEqHbound : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → FractionRingMvPolynomialCarrier := fun i => aeval η (lam i) with hx
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : aevalLamLam lam η = aeval x mvPolynomialInProof_180 := by simp [aevalLamLam, aevalLam_2, aevalLam, mvPolynomialInProof_180, mvPolynomialInProof_173, mvPolynomialInProof_74, hx]
  have hnatImpl : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : FractionRingMvPolynomialCarrier) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : intermediateFieldInProof_26 z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, hv0Impl, hc2Impl⟩ := addValuationInProof_3 FractionRingMvPolynomialCarrier ι (fun j => j.1) hnatImpl x (relInProof δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := varsX_3 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, hnatImpl j _ (Nat.factorial_ne_zero _), sub_zero, logHeightLeFinrank] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [logHeightLeFinrank]; exact hv0Impl, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := hc2Impl ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [logHeightLeFinrank, htx]
  exact ⟨h1, h2⟩

end IsogenyEstimates.X.AddValuationMapLtSumTheory

namespace IsogenyEstimates.X

theorem addValuationInProof : injectiveNeSubmatrix := AddValuationMapLtSumTheory.lamInlInr_3

end IsogenyEstimates.X
