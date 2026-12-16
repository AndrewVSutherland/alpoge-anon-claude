import P.PureShimuraVarieties.ProjectiveEmbeddings.ReplicateColNormSumLeOfForallLeOfNonneg

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages
open Matrix PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction

theorem denIdentityRankMulEqLeftOfIsUnit (lv : F.CanonicalHeightsImpl) (fn : YUCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) : MatrixCastCondition_6 := fun D D₁ C C₁ f ι Ω σ y u v b m m' N q => by
  refine ⟨?_, tendstoGtAtTop_2 _ _ _ _ _ _ m' Ω b.cenImpl N q⟩
  obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := fn _ _ C C₁ σ _ _ _ _ _ _ b.hom m m'
  obtain ⟨w, -, wittVector, c, -⟩ := C.wf _ _ _ _ m
  obtain ⟨w', -, v3, c', -⟩ := C₁.wf _ _ _ _ m'
  obtain ⟨u', i, j⟩ := C.inv _ _ _ _ m
  rw [idealSpanIff c c'] at b2Impl
  obtain ⟨B, rfl⟩ := existsNumMatrix ((ExpSymMatrixCondition.mul c' (.const ι)).mul (C.wf _ _ _ _ i).2.2.2.1) (β := β) (by
    rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, b2Impl, Matrix.mul_assoc, ← mulEqSurjective, mapMatrixEqMul fun N p => expSym_9 (j N p), submonoidDepCondition, Matrix.mul_one])
  rw [← ofRealHomInProof, ← ofRealHomInProof, ← mulEqSurjective, ← mulEqSurjective, ← subalgebraIffIdeal (ExpSymMatrixCondition.mul c' (.const ι)) ((ExpSymMatrixCondition.const B).mul c)] at b2Impl
  suffices B = ι from this ▸ b2Impl N q
  let Ψ := fun X : PrimrecConstCondition D₁.n D.n ℤ => ∑ k : Fin f.natDegree, (Ω ^ (k : ℕ) * X).mulVecLin ∘ₗ
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin f.natDegree => MatrixMvPolynomialCondition D.n ℤ) k
  have ψ : ∀ X a, Ψ X a = ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ X *ᵥ a k := fun X a => by simp [Ψ]
  let E := LinearEquiv.ofBijective (Ψ ι) ((funext (ψ ι) : ⇑(Ψ ι) = _) ▸ b.bas)
  obtain ⟨g, hg⟩ : ∃ g : FlipCondition D₁.n ℤ, ∀ a, g *ᵥ Ψ ι a = Ψ B a :=
    ⟨LinearMap.toMatrix' (Ψ B ∘ₗ E.symm), fun a => (LinearMap.toMatrix'_mulVec _ _).trans (congrArg (Ψ B) (E.symm_apply_apply a))⟩
  have g1 : ∀ (r : ℕ) a, g *ᵥ Ω ^ r *ᵥ ι *ᵥ a = Ω ^ r *ᵥ B *ᵥ a := fun r a => by
    have e := (Polynomial.aeval_modByMonic_eq_self_of_root (p := .X ^ r) b.rel.2).symm
    rw [← Polynomial.sum_modByMonic_coeff b.rel.1 Polynomial.degree_le_natDegree, map_pow, Polynomial.aeval_X, map_sum] at e
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def] at e
    simpa only [ψ, e, sum_mulVec, smul_mulVec, mulVec_smul] using hg fun k => (Polynomial.X ^ r %ₘ f).coeff k • a
  have o : ∀ (r : ℕ) x z, ad D₁.L ℤ x *ᵥ Ω ^ r *ᵥ z = Ω ^ r *ᵥ ad D₁.L ℤ x *ᵥ z := fun r x z => by
    rw [mulVec_mulVec, mulVec_mulVec, (Commute.pow_left (b.cenImpl x) r).eq]
  have h0 : ∀ {X : PrimrecConstCondition D₁.n D.n ℤ}, D.Hom D₁ (isAlgebraicIff X) → ∀ (r t : ℕ) a c, ad D₁.L ℤ (Ω ^ r *ᵥ X *ᵥ a) *ᵥ Ω ^ t *ᵥ X *ᵥ c =
      Ω ^ (t + r) *ᵥ X *ᵥ ad D.L ℤ a *ᵥ c := fun {X} h r t a c => by
    have : X * ad D.L ℤ a = ad D₁.L ℤ (X *ᵥ a) * X := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
      simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity]; exact h.1 (Int.castRingHom ℚ ∘ a))
    rw [o, L.mulVecDotProductEq, o, L.mulVecDotProductEq (X *ᵥ c), mulVec_neg, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec c,
      ← this, ← mulVec_mulVec, pow_add, ← mulVec_mulVec]
  have g2 : L.MvPolynomialIsHomogeneousCondition D₁.L g := fun x => ext_iff_mulVec.2 fun z => by
    obtain ⟨a, rfl⟩ := b.bas.2 x
    obtain ⟨c, rfl⟩ := b.bas.2 z
    simp only [← mulVec_mulVec, L.matrixIdentity_13, map_sum, mulVec_sum, sum_mulVec, g1]
    simp only [← L.matrixIdentity_13, h0 b.hom, h0 b1Impl, g1]
  have continuousLinearMapInProof : expSym 3 g 1 := fun i j => by
    obtain ⟨a, e⟩ := b.bas.2 (Pi.single j 1)
    have t : expSym 3 B ι := by
      have := expSym_2 (isSymmInProof (expSym_5 expSym_3 wittVector)) (expSym_2 (isSymmInProof (b2Impl 3 three_pos)) (expSym_5 v3 expSym_3))
      rwa [Matrix.mul_one, Matrix.one_mul] at this
    rw [show (g - 1) i j = ((g - 1) *ᵥ Pi.single j 1) i by simp, ← e, mulVec_sum, Finset.sum_apply]
    refine Finset.dvd_sum fun k _ => ?_
    rw [sub_mulVec, one_mulVec, g1, mulVec_mulVec, mulVec_mulVec]
    exact subDivisibility (expSym_5 expSym_3 t) _ i
  have subgroupInProof_2 : g * ι = B := ext_iff_mulVec.2 fun a => by simpa using g1 0 a
  have decayLog : matrixInProof_4 (isAlgebraicIff g) *ᵥ matrixInProof_4 (isAlgebraicIff ι) *ᵥ y = matrixInProof_4 (isAlgebraicIff ι) *ᵥ y := by
    rw [mulVec_mulVec, ← mulIdentity_4, ← mulIdentity_7, subgroupInProof_2]
    exact b3Impl.symm
  obtain ⟨γ, t, rfl⟩ := (subtypeSubring lv D₁).1 g ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    have := congrArg det (expSymIffCastRingHom.1 continuousLinearMapInProof)
    rw [← Int.cast_det, Int.cast_eq_zero] at z
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact absurd this (by decide)), mapMatrixInProof (Int.castRingHom ℚ) g2⟩ _ w' (decayLog.symm ▸ w')
  rw [← subgroupInProof_2, (subtypeSubring lv D₁).2 γ (((lv D₁ 3).1 γ).2 ⟨subgroupEquiv_2 lv t, continuousLinearMapInProof⟩) _ w' (TorCondition.matrixEqArithmeticAction γ ▸ decayLog), Units.val_one, Matrix.one_mul]

end PureShimura.AdicGaloisImages
