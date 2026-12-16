import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

variable {R : Type} [CommRing R] {g : ℕ}

private theorem iLeIdeal_2 {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coeffIdentity_353 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (v : Fin (2 * g) → R)
    (hvImpl : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.cardLeDistBound) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.mvPolynomialEqCoeff k hk k hk]
  · intro h _ hNeInProof
    by_cases hh : h.1 ∈ C.cardLeDistBound
    · rw [hvImpl h hh, zero_mul]
    · have hLogIdentity_7 : (k : ℕ) ≠ h := fun e => hNeInProof (Fin.ext e.symm)
      simp [hC.mvPolynomialEqCoeff h hh k hk, hLogIdentity_7]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem vEqZero_46 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (v : Fin (2 * g) → R)
    (hvImpl : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.cardLeDistBound
  · exact hvImpl k hk
  · rw [← coeffIdentity_353 hC v hvImpl k hk, hsum]
    rfl

private theorem sumIdentity_601 (C : MvPolynomialPolynomialConstBallData R g) (b b' : Fin (2 * g) → R) :
    C.instMulIdentityCard b' = C.instMulIdentityCard b + ∑ h, (b' h - b h) • C.f h := by
  simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem vEqZero_37 {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (hvImpl : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) hvImpl
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem letIAlgebraMapMap : FilterConditionFreeRingCondition := by
  intro hS hSLImpl hN R _ g C C' C'' S I b b' hg finsuppSingle_53 hC hI hbb' hExtendDet cHbb
  obtain ⟨⟨hb0Impl, isAdmissibleInProof_14, hCInProof_11, Φ, hΦ, hahnSeries_8⟩, hCInProof_19, hCInProof_24⟩ := hExtendDet
  obtain ⟨⟨hMaxEqLeMaxRight, hCInProof_14, hCInProof_20, Ψ, hΨ, hAlgebraMapNeMapNeZero_11⟩, hCInProof_16, -⟩ := cHbb
  have baseChangeInProof_6 : CoeffCondition_4 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.genusInProof_2 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.genusInProof_2 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.subsemiringDep C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨baseChangeInProof_6, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have hLeSupRightIdentity_3 := hSLImpl R g C' hg finsuppSingle_53 isAdmissibleInProof_14
  obtain ⟨b'', hstr, hBCInProof⟩ := hLeSupRightIdentity_3.2 C'' (Φ.symm.trans Ψ) hCInProof_14 hiso hCInProof_16.1
  rw [hCInProof_20] at hstr
  have hfnImpl : C'.instMulIdentityCard b'' = Φ (C.instMulIdentityCard b') := by
    have h1 : Ψ (Φ.symm (C'.instMulIdentityCard b'')) = Ψ (C.instMulIdentityCard b') := by
      rw [hAlgebraMapNeMapNeZero_11]
      simpa using hBCInProof
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.instMulIdentityCard b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, hCInProof_19.1]
    rw [e1, sumIdentity_601 C b b', map_add, hahnSeries_8] at hfnImpl
    exact add_left_cancel hfnImpl
  have hBIdentity_2 : ∀ h : Fin (2 * g), h.1 ∈ C'.cardLeDistBound → b'' h = 0 := hstr.1
  have hBEqBy_2 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.cardLeDistBound
    · rw [hBIdentity_2 k hk]
      exact I.zero_mem
    · rw [← coeffIdentity_353 isAdmissibleInProof_14 b'' hBIdentity_2 k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [mapMulAlgEquivEq, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', hCInProof_17, -, hlinImpl⟩ :=
    hN R g C' I b'' hg finsuppSingle_53 isAdmissibleInProof_14 hCInProof_19.1 (iLeIdeal_2 hI) hBEqBy_2 hBIdentity_2
  rw [hCInProof_11] at hCInProof_17
  have hCIdentity_7 : C''' = C'' := (hLeSupRightIdentity_3.1 S b'' C'' hstr).2.1 C''' hCInProof_17
  subst hCIdentity_7
  have hkill : ∀ k : Fin (2 * g), k.1 ∉ C'.cardLeDistBound → ∑ h', b'' h' * C'.conjIdentity C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.cardLeDistBound := by rwa [hCInProof_20, ← hCInProof_11]
    have hmem := hlinImpl k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.existsMvPolynomialAeval_2 k.1 = 0 := hCInProof_16.2 k.1 k.2 hk''
    have e2 : C'.existsMvPolynomialAeval_2 k.1 = 0 := hCInProof_19.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have hvImpl : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.cardLeDistBound} => C'.conjIdentity C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← hkill k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.cardLeDistBound)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.cardLeDistBound}, b'' h.1 = 0 :=
      fun h => hBIdentity_2 h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have hzeroImpl := vEqZero_37 hCInProof_24 hvImpl
  have hbImpl : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.cardLeDistBound
    · exact hBIdentity_2 k hk
    · exact congrFun hzeroImpl ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, hbImpl]
    simp
  have hvb := vEqZero_46 hC (fun h => b' h - b h)
    (fun h hh => by simp [hb0Impl h hh, hMaxEqLeMaxRight h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end Arithmetic.MilnorWood.GenusImpl.NormalForms
