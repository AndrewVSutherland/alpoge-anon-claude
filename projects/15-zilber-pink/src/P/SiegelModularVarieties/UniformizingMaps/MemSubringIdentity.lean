import P.SiegelModularVarieties.UniformizingMaps.InlInrSymConditionCondition
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
import P.SiegelModularVarieties.UniformizingMaps.EncodeBoundElim
import P.MixedShimuraVarieties.MixedShimuraData.ContinuousOnMemBall

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.Q
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

theorem differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2 := fun _ _ f D ho hf => continuousOnMemBall f D ho hf

theorem subringAddBound : IndepCondition_2 := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := polynomialNeLeadingCoeff (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem mulIdentity_16 : IndepConditionSubfieldCondition := fun _ _ _ _ K a ha =>
  ⟨subringInProof_45 K a, fun _ => Iff.rfl, fun _ h => subringAlgebraMap h, subringMembership_41, fun _ h =>
    ⟨fderivMemSubring ha h, subringMembership_11 h, subringIffValuation_2 ha h, fderivIdentity_24 ha h⟩⟩

theorem subsingletonElimInProof_2 : SubfieldAlgebraicIndependent_3 := fun _ _ _ _ _ _ _ ω ha h => linearIndependentMemSubring ha ω h

theorem subringIffAnalyticAt {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ subringInProof_45 ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, MvPolynomialEvalCondition_11 D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem pderivDivisibility : SubfieldMatrixCondition_3 := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => existsEqPowRootMultiplicityMulAndEq ha hξ hC (subringIffAnalyticAt.2 ⟨h1, h2⟩) h3

theorem zEqMatrix {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • subringIdentity c i w = 0 ↔ matrixInProof_35 ℂ c w z = 0 := by
  have e : ∑ i, z i • subringIdentity c i w = matrixInProof_35 ℂ c w z * (c w)⁻¹ := by
    simp only [subringIdentity, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (fderivIdentity_32 (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (matrixInProof_35 ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem denseInProof_3 : SubalgebraPrimeCondition_4 := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine subgroupSubsetC ha D hK (subringIdentity c) s μ hr hμ (fun j => (zEqMatrix c h0 _).2 (hD j)) (subringIffAnalyticAt.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w k1Impl k2Impl z hz
  exact k1Impl z ((zEqMatrix c k2Impl z).1 hz)

theorem memSubringIdentity : InlInrInrCondition := by
  intro _ _ _ matrixCondition_18 d n _ _ _ _ c D a s μ ho hc ha analyticAtGtPolynomial h0 hN hr hμ hD
  obtain ⟨b1Impl, b2Impl, -⟩ := matrixCondition_18 d n c D ho analyticAtGtPolynomial h0
  have mem : ∀ w ∈ D, ∀ j, subringIdentity c j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a) := by
    intro w hw j
    refine vMemL _ _ fun ν hν => ?_
    have := valueEqZero_747 (subringIdentity c) s μ (fun l i => by
      simp only [singleIdentity_39 l (subringIdentity c i _)]
      exact sumMemSubring _ fun p => sumMemSubring _ fun q => normStrictBound_3 (subringIffAnalyticAt.2 ⟨b1Impl i p q a ha, hN i p q⟩) (subringAlgebraMap trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(analyticAtGt_3 l fun p q => b1Impl i p q y hy).differentiableAt,
        fun k => by
          rw [fderivEqMatrix l fun p q => (b1Impl k p q y hy).differentiableAt,
            fderivEqMatrix l fun p q => (b1Impl i p q y hy).differentiableAt, ← map_sub, b2Impl y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (subringIffAnalyticAt.1 h1).1 (subringIffAnalyticAt.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y k1Impl k2Impl z hz
        exact k1Impl z ((zEqMatrix c (h0 y k2Impl) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (subringIdentity c j y))
      (fun y hy => analyticAtGt_3 ν fun p q => b1Impl j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have zilberPinkConjectureEqToL : ∀ j z, matrixInProof_35 ℂ (subringIdentity c j) a z ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a) := fun j z =>
    matrixMemL _ (fun p q => (b1Impl j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * subringIdentity c j a - subringIdentity c j a * x ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => subringIdentity c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => subringIdentity c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (subringIdentity c j a) (fun i => b2Impl a ha j i ▸ sub_mem (zilberPinkConjectureEqToL _ _) (zilberPinkConjectureEqToL _ _)) x hx)
  rwa [neg_sub] at this

end OptimalSubvarieties.UniformizingMaps.Q
