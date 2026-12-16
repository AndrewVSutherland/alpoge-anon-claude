module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.MvPolynomialRingHom

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem aevalEqIteratedPreimage {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (unitsTensorProduct B T hy o a : T ⊗[B] submoduleLeSum B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ iteratedPreimage_2 B y o m ⟨aeval y G, degreeEqTwist.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (valInvSubtype B hy o a : submoduleLeSum B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, aevalEqAlgebraMap_3 hG, inv_pow]

private theorem linearMapIffMvPolynomial (m : ℕ) (z : T ⊗[B] submoduleLeSum B y) :
    z ∈ LinearMap.range ((iteratedPreimage_2 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (unitsTensorProduct B T hy o a : T ⊗[B] submoduleLeSum B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := degreeEqTwist.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, aevalEqIteratedPreimage hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, submoduleInProof_679⟩ := hw
      obtain ⟨G', hG', hSubmoduleEqBy_31⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, submoduleInProof_679, hSubmoduleEqBy_31, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, aevalEqIteratedPreimage hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem subalgebraAdjoinRangeEqRangeAeval_2 : LinearMapRangeCondition_4 := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨linearMapIffMvPolynomial hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (linearMapIffMvPolynomial hy o m z).1 hz
  rw [← aevalEqAlgebraMap_3 hG, subalgebraInProof_24, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end Arithmetic.AbelianHeights.MinorPatches
