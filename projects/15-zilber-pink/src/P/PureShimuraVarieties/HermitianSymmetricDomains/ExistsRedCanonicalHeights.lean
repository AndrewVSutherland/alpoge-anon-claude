import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.SiegelSetBounds (castLeMatrix subringMonoMatrix)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Dt}
variable (g : submoduleCompletion F)
include g
theorem existsRedCanonicalHeights {c : ℕ} (c1 : c ≤ A 30 R) (h : ∀ U X, SubmoduleSpanCondition U X → ∀ y, D.SubSubmoduleCondition U y → ∃ N ≤ (X + 2) ^ c, D.MatrixSubmoduleCondition U N) (red : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (s : mvPowerSeries_3 D R)
    {U V : CoeffConstantZeroCondition D.n} {y m n} (u : D.SubSubmoduleCondition U y) (v : D.SubSubmoduleCondition V y) (w : D.SubSubmoduleCondition (U ⊔ V) y)
    (m1 : m ≤ R) (d : D.MatrixSubmoduleCondition U m) (n1 : n ≤ R) (e : D.MatrixSubmoduleCondition V n) : ∃ N ≤ casesZero F R, D.MatrixSubmoduleCondition (U ⊔ V) N := by
  obtain ⟨γ, hγ, r⟩ := (red D R s).1 y u.1
  have a := fun γ h => (((canonicalHeights D 3).1 γ).1 h).1
  have tr := fun U (o : D.SubSubmoduleCondition U y) => (TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix (a γ hγ) o).1
  have k : ∀ U N, D.SubSubmoduleCondition U y → N ≤ R → D.MatrixSubmoduleCondition U N → SubmoduleSpanCondition (U.map (algebraMapIffMul γ).mulVecLin) ((monoMvPolynomial g s.1).mvPolynomialInProof_3 2 * R ^ 2) := fun U N o l d => by
    obtain ⟨p, q⟩ := PureShimura.AdelicGaloisAction.existsSingleMatrixIff (TorCondition.mulVecLinInProof (a γ hγ) d)
    refine LeAddOneMapMonoTheory.idealBound q (tr U o) fun i => Submodule.subset_span ⟨(q.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (p *ᵥ Pi.single i 1) j = p j i by simp]
    exact ((red D _ (castLeMatrix s (J.idLeG g R))).2.1 _ _ N p r (tr U o) q j i).trans
      (by exact_mod_cast Nat.mul_le_mul_left (F (F R)) (Nat.pow_le_pow_left l 2))
  obtain ⟨N, l, totalDegreeIffEval⟩ := h _ _ (FiniteDimensionalMatrixCondition.submoduleEqTop (k U m u m1 d) (k V n v n1 e)) _ (Submodule.map_sup U V (algebraMapIffMul γ).mulVecLin ▸ tr _ w)
  have : mulIdentity (monoMvPolynomial g s.1) c 4 := ⟨c1.trans (powBoundInProof_5 g (n := 4) (by omega) R)⟩
  refine ⟨N, l.trans (subgroupEquivEval (monoMvPolynomial g s.1) _ 99), ?_⟩
  have := TorCondition.mulVecLinInProof (a _ (inv_mem hγ)) totalDegreeIffEval
  rwa [← Submodule.map_sup, ← Submodule.map_comp, ← mulVecLin_mul, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, mulVecLin_one,
    Submodule.map_id] at this
end MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
