module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure
import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateField
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory MvPolynomial Filter Topology FunInvTsumEqSingleTheory

theorem hshiftHgood : ArithmeticAbelianHeightsCondition_384 := by
  intro hshift hBInProof_4 g M hM L _ F _ _ ρ s τ σ ε m hgood hchart
  obtain ⟨hτ, hε, hkerImpl, logHeightLeNum, himage, hsep⟩ := hgood
  have hClosedBallMembership := valueNeZero_179 hM hkerImpl hε m
  set submoduleZMod_2 : F := ((m.coeff : intermediateFieldInProof_4 hM ρ) : F) with hFMemIntermediateField
  set algebraMapIdentity_13 : Fin g → F := fun j => ((m.coord j : intermediateFieldInProof_4 hM ρ) : F) with hxF
  set U := subalgebraInProof_52 s τ σ ε ρ submoduleZMod_2 ∩ ⋂ j, subalgebraInProof_52 s τ σ ε ρ (algebraMapIdentity_13 j) with hU
  set submoduleExpIdentity_4 : (Fin g → ℂ) → Fin g → ℂ := fun u j => subalgebraInProof_97 s τ σ ε ρ (algebraMapIdentity_13 j) u with hFDivisibility
  set H := subalgebraInProof_97 s τ σ ε ρ submoduleZMod_2 with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L ×
      MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : intermediateFieldInProof_4 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := hchart.2 (r : intermediateFieldInProof_4 hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have hAeAllIff : ∀ r : m.ring,
      ∀ᵐ u, u ∈ subalgebraInProof_52 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [valueNeZero_64 hτ hkerImpl hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have hDerivativeIdentity_3 : DifferentiableOn ℂ submoduleExpIdentity_4 U := differentiableOn_pi.2 fun j u hu =>
    (differentiableAtSubalgebra_2 hτ hkerImpl (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, submoduleExpIdentity_4, H, ?_, ?_, hDerivativeIdentity_3, ?_, ?_, ?_, ?_⟩
  · exact (isOpenSubalgebra hτ _).inter (isOpen_iInter_of_finite fun j => isOpenSubalgebra hτ _)
  · have hAndIdentity_3 : ∀ᵐ u, u ∈ U := by
      filter_upwards [hAeAllIff m.coeff, ae_all_iff.2 fun j => hAeAllIff (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 hAndIdentity_3)
  · exact fun u hu => (differentiableAtSubalgebra_2 hτ hkerImpl hu.1).differentiableWithinAt
  · obtain ⟨matrixInProof_56, hQf, hf⟩ := subalgebraDistinct hτ hkerImpl (hrep m.coeff)
    choose tgtInProof hQx hx using fun j => subalgebraDistinct hτ hkerImpl (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [mvPolynomialCoeff, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose mvPolynomialInProof_1037 huP hSpecEqFromSpec using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      subalgebraIdentity_8 hM hτ hshift hBInProof_4 hkerImpl logHeightLeNum himage hchart hClosedBallMembership φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ icoMatrix τ M ∧ submoduleExpIdentity_4 u = z} := fun φ =>
      ⟨mvPolynomialInProof_1037 φ, ⟨⟨(hSpecEqFromSpec φ m.coeff).1, Set.mem_iInter.2 fun j => (hSpecEqFromSpec φ (m.coord j)).1⟩, huP φ⟩,
        funext fun j => (hSpecEqFromSpec φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : mvPolynomialInProof_1037 φ₁ = mvPolynomialInProof_1037 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(hSpecEqFromSpec φ₁ r).2, (hSpecEqFromSpec φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(hSpecEqFromSpec φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.ring_fg
    have hgen : ∀ k : (T : Set (intermediateFieldInProof_4 hM ρ)),
        ∃ Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
          (∀ᵐ u, mvPolynomialEval_3 s τ σ ε Q u ≠ 0) ∧ ∀ u, mvPolynomialEval_3 s τ σ ε Q u ≠ 0 →
            u ∈ subalgebraInProof_52 s τ σ ε ρ ((k : intermediateFieldInProof_4 hM ρ) : F) := by
      intro k
      have hk : (k : intermediateFieldInProof_4 hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := hchart.2 k hk
      exact ⟨B, valueNeZero_64 hτ hkerImpl hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ negYInProof using hgen
    choose R hR sqrtCard_3 using fun c : CharZeroDerivationRankGermData g M =>
      subalgebraDistinct (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)))
        hτ hkerImpl ⟨(X c, X (arithmeticAbelianHeights_5 hM)), hClosedBallMembership, rfl⟩
    obtain ⟨Z, hZImpl, hAeAllIff_5⟩ := hsep
    have hAeAllIff_4 : ∀ᵐ u, (∀ k, mvPolynomialEval_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvPolynomialEval_3 s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, mvPolynomialEval_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvPolynomialEval_3 s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have hVolumeEqMeasureUnionNull : volume N = 0 := measure_union_null (ae_iff.1 hAeAllIff_4) hZImpl
    have hgood : ∀ u ∉ N, (∀ k, mvPolynomialEval_3 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, mvPolynomialEval_3 s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ subalgebraInProof_52 s τ σ ε ρ ((r : intermediateFieldInProof_4 hM ρ) : F) := by
      intro u hu r
      have hr : (r : intermediateFieldInProof_4 hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact uMemSubalgebra_2 hkerImpl (fun k hk => negYInProof ⟨k, hk⟩ u ((hgood u hu).1 ⟨k, hk⟩))
        hr
    have himgImpl : volume (submoduleExpIdentity_4 '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((hDerivativeIdentity_3.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left hVolumeEqMeasureUnionNull)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 himgImpl] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ icoMatrix τ M ∧ submoduleExpIdentity_4 u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ icoMatrix τ M ∧ submoduleExpIdentity_4 u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨toFunSubalgebra hkerImpl m u.1 (hreg u.1 (hnot u)),
        algebraMapEqS_2 hkerImpl m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ lamSubmodule h
      have hφ := congrArg Subtype.val h
      by_contra hNeInProof
      have hne' : u₁.1 ≠ lamSubmodule.1 := fun h' => hNeInProof (Subtype.ext h')
      obtain ⟨c, hc⟩ := hAeAllIff_5 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        lamSubmodule.1 ⟨lamSubmodule.2.1.2, fun h' => hnot lamSubmodule (Or.inr h')⟩ hne'
      apply hc
      rw [(sqrtCard_3 c u₁.1 ((hgood u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (sqrtCard_3 c lamSubmodule.1 ((hgood lamSubmodule.1 (hnot lamSubmodule)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨expInProof_10 hM ρ c, hchart.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end Arithmetic.AbelianHeights
