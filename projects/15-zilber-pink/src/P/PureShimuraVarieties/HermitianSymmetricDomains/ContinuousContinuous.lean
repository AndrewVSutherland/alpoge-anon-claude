import P.PureShimuraVarieties.HermitianSymmetricDomains.LieEqW

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {y b : MatrixMvPolynomialCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℂ}

theorem continuousContinuous : N.EqvSymCondition := fun D => ⟨fun y h => by
  have p := yMemPts h
  have k : ∀ x ∈ D.X, ∃ b ∈ fromBlocksIdentity D.L y, primrecGtUnpair_2 D.L y b = x := fun x m => (isClosedIdentity p).1.le ((connectedComponentInEqPtsEq h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.ofRealIdentity_2 := continuousInProof_11.comp (ofRealAmToLinearMap _).continuous_of_finiteDimensional
    unfold Dt.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (detNeZero_11 p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [lieIdentity p q]
  refine ⟨wIdentity_4 (lieIdentity_2 q.1), subringLie_3 h q, detNeZero_11 p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : MatrixMvPolynomialCondition D.n ℂ) i => (ξ i).re) (𝓝 (Lie.xiImpl D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (lieEqB y b)
  filter_upwards [nhdsWithin_le_nhds (r ((continuousAtInProof_3 q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (xMembership_20 p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := lieEqW (comapIdentityMulVecMulVecEq p a3)
  exact ⟨_, s ⟨a1, (subringLie_3 h (a2 u)).1⟩, (lieIdentity p (a2 u)).trans v⟩, expMembership_2 D⟩


end PureShimura.L
