import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity2
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.ComplexTori.SuccNsmulTwoStepInduction

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition

open ThetaCharacteristics.K Matrix
open scoped ComplexOrder

private theorem mulIdentity_924 {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (ComplexTori.T.relIndexIdentity H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [ComplexTori.T.relIndexIdentity, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem aEqSym {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : ComplexTori.T.PeriodPairMatrixPrimData Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (ComplexTori.T.relIndexIdentity H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), subringMvPolynomial Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ mapsToIdentity Ω a ∈ Λ → ∃ l, a = weierstrassPIdentity l) ∧ (∀ l, N *ᵥ mapsToIdentity Ω (k • weierstrassPIdentity l) ∈ Λ) ∧
      ∀ a b, (ComplexTori.T.relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := evalEqN Λ hΛ.2
  have basis (a : ComplexCarrier g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : ComplexCarrier g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ := of D
  have hE (x y : ComplexCarrier g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (ComplexTori.T.relIndexIdentity H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [mulIdentity_924] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [mulIdentity_924, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [ComplexTori.T.StarDotProductStarTwoStepInductionTheory.starRingEndIdentity pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have hAlgebraMapIdentity_12 (x : ComplexCarrier g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have hjE (x y : ComplexCarrier g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (ComplexTori.T.relIndexIdentity H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, hAlgebraMapIdentity_12]
    simp [ComplexTori.T.relIndexIdentity, mulVec_smul, dotProduct_smul]
  have hreImpl (z y : Fin g → ℂ) : (ComplexTori.T.relIndexIdentity H y z).re = (ComplexTori.T.relIndexIdentity H z y).re := by
    rw [ComplexTori.T.StarDotProductStarTwoStepInductionTheory.starRingEndIdentity pos.1, Complex.conj_re]
  have matrixPosDef_10 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := hjE (Pi.single b 1) (Pi.single a 1)
      rw [hreImpl, ← hjE] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, hjE]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, hC⟩ := mulIdentity_43 hj alt matrixPosDef_10
  have det := matrixPosDef_10.det_pos.ne'
  have cast (X : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetDistinct_2 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  let T : (ComplexCarrier g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ mapsToIdentity Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, mapsToIdentity]
    congr 3 <;> exact funext fun i => by simp [T, ofRealIdentity, mulVec, dotProduct]
  have submoduleSpanInProof_52 (m : ComplexCarrier g → ℤ) : T (fun i => m i) = weierstrassPIdentity ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, weierstrassPIdentity, mulVec, dotProduct]
  have injectiveRangeInclusion_2 : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ mapsToIdentity Ω a := by rw [← hper]; rfl
  have hByIdentity_612 (m : ComplexCarrier g → ℤ) : N *ᵥ mapsToIdentity Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have gEqInl : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 hDetDistinct_2)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, mvPowerSeriesPderiv, hN, Int.natAbs_ne_zero.2 hDetDistinct_2, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (submoduleSpanInProof_52 m)⟩
    rw [hper]
    exact injectiveRangeInclusion_2 (by rw [hm, hT]; simp)
  · have h := hByIdentity_612 (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [submoduleSpanInProof_52, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show weierstrassPIdentity _ = C.det • weierstrassPIdentity l by ext <;> simp [weierstrassPIdentity], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := gEqInl a
    obtain ⟨y, rfl⟩ := gEqInl b
    rw [hT, hT, hsym, hE]

end ExplicitAbelianVarieties.ThetaHeights.RealCondition
