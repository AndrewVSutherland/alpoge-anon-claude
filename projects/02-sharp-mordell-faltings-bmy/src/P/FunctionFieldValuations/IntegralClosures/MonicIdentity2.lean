import P.FunctionFieldValuations.IntegralClosures.MonicIdentity
import P.FunctionFieldValuations.IntegralClosures.ExistsLift
import P.FunctionFieldValuations.IntegralClosures.RatioEqZero

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace PowerBasisBivariateTheory
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

theorem monicEqMinpoly_3 (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ subringInProof_23 W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (wittVector_22 W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, hAevalNeZero_5, hmapImpl⟩ := monicEqMinpoly h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := exists_liftImpl W f hm hAevalNeZero_5
  exact ⟨G₀, h1, h2.trans hmapImpl⟩

theorem genEqAeval (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W g Q) (hν : ν.ContinuousOnClosedBallCondition) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ subringInProof_23 W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := finiteDimensionalInProof ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := residueFieldEqFinrank h W hW ν hν
  obtain ⟨G, hm, hmapImpl⟩ := monicEqMinpoly_3 h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (wittVector_22 W g), hmapImpl, natDegree_map]
  have oneLeExpExp : (G.map (wittVector_22 W g)).eval z = 0 := by rw [hmapImpl, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := natDegreeEqCard_6 (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ residueEqZero_4 W hU a hg hza oneLeExpExp) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := discrEqFinrank W g B hm hmapImpl
  refine ⟨B, _, hz, ?_, (wittVectorEqAeval_3 W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem genEqAeval_3 (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f⁻¹ Q) (hν : ν.ContinuousOnClosedBallCondition) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ subringInProof_23 W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := finiteDimensionalInProof hf
  have pairIdentity : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', heImpl⟩ := genEqAeval h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := ratioEqZero h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n pairIdentity (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := genEqAlgebraMap B' c0
  have hz : B.gen ∈ subringInProof_23 W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, hmapImpl⟩ := monicEqMinpoly_3 h W hW hf hz
  obtain ⟨e, he⟩ := discrEqFinrank W f B hm hmapImpl
  rw [wittVectorEqAeval_3] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [leadEqSubmatrix hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, heImpl, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end PowerBasisBivariateTheory

theorem monicIdentity_2 (h : ContractDataContractData) : AtTopHQCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.valuationConditionIff K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, hDW, hValuationEqOne, hD⟩ := PowerBasisBivariateTheory.genEqAeval_3 h W hW ν.tr ν' hν'
  exact PowerBasisBivariateTheory.monicIdentity_4 h W hW ν hν d C hd hC k η hη B D hz hDW hValuationEqOne hD

end Arithmetic.FunctionFieldValuations
