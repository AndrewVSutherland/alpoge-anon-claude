module

public import P.BinaryFormInterpolation.NodePolynomials.MulDivByMonicCancelLeftNode
public import P.BinaryFormInterpolation.NodePolynomials.Matrix
public import P.RationalPointApproximation.TruncationBounds.Matrix

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem aevalNeZero_3 (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem univEraseIdentity_4 (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.univErase v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.univErase v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [NodeInjInjectiveNodeData.metricStrictBound] using aevalNeZero_3 F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem matrixBound_252 {b : ℕ} (B : ℕ → SaturatedFamily A.M) {i : ℕ} (hi : i ∈ iccImage F.intermediateFieldFrame b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (CompXXPowCompTheory.matrixInProof_676 F q i e) ≤ F.subInProof_83 b B := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [NodeInjInjectiveNodeData.subInProof_83, SubmoduleSystem.Sub.submoduleSystemIff]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.hZModIdentity_3 v]
    simp [zMod_9, Matrix.det_fin_two]
  have hvImpl : ((B i).b e).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame) *
      polyMulMatrix (q v) i i * matrixInProof_66 (F.E.g v) i e) ≤ F.subInProof_46 b B v := by
    rw [← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity]
    refine le_trans (SubmoduleSystem.Sub.monoIdentity _ (le_trans (SubmoduleSystem.Sub.monoIdentity _
      (ZeroFreeHalfPlane.matrixBound_43 (B i) hg i e)) ((B i).chartMatrixLe hg (q v) i))) ?_
    unfold NodeInjInjectiveNodeData.subInProof_46 subInProof_93
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ iccImage F.intermediateFieldFrame b) =>
      ((B i).supportMemIdeal (F.E.g v) i).map (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame))) i hi le_rfl
  exact SubmoduleSystem.Sub.iffIffConst.1 hvImpl (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, by funext j; rfl⟩)

theorem matrixBound_152 {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) (B : ℕ → SaturatedFamily A.M) {i : ℕ}
    (hi : i ∈ iccImage F.intermediateFieldFrame b) (e : ℕ) :
    ((B i).b e).map (intMatrixCast ℚ (lift F (2 * F.intermediateFieldFrame - i) e)) ≤ (F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40) := by
  have hSMembership_4 : i ≤ 2 * F.intermediateFieldFrame := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.intermediateFieldFrame / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.intermediateFieldFrame := Nat.div_mul_cancel finiteIndexInProof_16
  choose q hq using fun v => univEraseIdentity_4 F i v
  rw [CompXXPowCompTheory.matrixIdentity_681 F hSMembership_4 q hq e, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (matrixBound_252 F B hi q e)

end ArtinLSeries.NodeInterpolation.NodeXPowCompTheory
