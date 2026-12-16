module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem isUnitIdentity_7 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hf : UnivFilterCondition_2 p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      coneAevalIdentity S n a Z s = ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) fun ω => T.mulVec (aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, hOfComplex_6, hT₂, hOfComplex_8⟩ :=
    ProjectiveLineCones.isUnitEqMatrix r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : IsUniformLocal fun ω => C *ᵥ Z ω := PrimeCharPCondition_5.submoduleIndepToFunGt hZImpl hC
  have hdetImpl : IsUnit T₂.det := PrimeCharPCondition_5.isUnitDet_7 hT₂ hOfComplex_8
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ hdetImpl
  have hBlockTriangularEqMatrix : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ hdetImpl
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hBlockTriangularEqMatrix h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => hBlockTriangularEqMatrix (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : coneAevalIdentity S n a Z s = ZeroFreeHalfPlane.Cone.lNeCard S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => aevalIdentity_6 (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [aevalIdentity_6, h1, Matrix.mulVec_mulVec]
    unfold coneAevalIdentity
    rw [e]
    exact coneIdentity_23 S ha hf hT₁ hOfComplex_6 hx
  rw [e1, PrimeCharPCondition_5.coneIdentity_18 S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((matrixInProof_53 r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ aevalIdentity_6 (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end ArtinLSeries.GaloisConjugateShifts
