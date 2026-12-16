import P.MumfordTateHeights.EffectiveLieBounds.NatAddEqAddNatNatAdd
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem prodIdentity_33 : ExtSubmoduleConditionCondition := by
  rintro ⟨fr, -, -, ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, -⟩, -, ⟨-, b1Impl, -⟩, -⟩ hCardBound_3 prodIdentity_2 - g₀ g₁ r
  have subIsSymm := fun {g} {T : Pt (g + r)} h => ((maxLeMaxRightMap g r).1 T h).2.1
  have sg : ∀ T₀ ∈ detEqUniv g₀ r, ∀ T₁ ∈ detEqUniv g₁ r, bbImpl (rankLeMinpoly T₀) (rankLeMinpoly T₁) ∈ pNeEval (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    submatrixIdentityEq T₀ T₁ ▸ (((hCardBound_3 g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := (maxLeMaxRightMap _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (evalEqZero_2 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * morGt T₀ + evalEqZero_2 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * morGt T₁) _ ((subIsSymm h₀).add (subIsSymm h₁))
    rw [← castAddMorGt h₀ h₁] at a1 a2 a3 a4Impl ackBound_2
    have ackBound_3 := (congrArg ofRealIdentity a2).trans (castAddIdentity_7 (τ₀ := rankLeMinpoly T₀) (τ₁ := rankLeMinpoly T₁) h₀.2 h₁.2)
    refine ⟨a1, ackBound_3, a3, a4Impl, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), matrixInProof_12 (A + B) = matrixInProof_12 A + matrixInProof_12 B := fun A B => by ext; simp [matrixInProof_12]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : matrixSymplecticGroup a ℝ), matrixInProof_12 (up f A) = up f (matrixInProof_12 A) := fun f => mapMatrixIdentity_4 ofRealHom
      have addBound : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : OptimalSubvarieties.subringInProof_9 a r ℝ), matrixInProof_12 (evalEqZero_2 ℝ f * A) = evalEqZero_2 ℂ f * matrixInProof_12 A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [oneApplyApplyIteEq]; rfl)
      have zMod_4 : OptimalSubvarieties.toC (submatrixIdentity_2 (g₀ + g₁) r) = analyticAtIdentity 1 0 0 0 := (mulIdentitySurjectiveEq _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(modelInProof _ r _ a1).2.2.1, (modelInProof _ r _ h₀).2.2.1, (modelInProof _ r _ h₁).2.2.1, ackBound_3, a3, a4Impl, castAddNatAdd_3, mulEqAdd_29, mulIdentity_155, mulIdentity_155, zMod_4,
        PolynomialBounds.addIdentity_33 (m1 := m1), PolynomialBounds.mulIdentity_42 (m1 := m1), PolynomialBounds.existsAevalCompAevalApply (m1 := m1)]
      simp only [r1, r2, addBound]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap _ r).2.1 (rankLeMinpoly T₀) h₀.2 (morGt T₀) _ ((subIsSymm h₀).add hS)
      obtain ⟨d1, d2, d3, mulLePow, -⟩ := (maxLeMaxRightMap _ r).2.1 (rankLeMinpoly T₁) h₁.2 (morGt T₁) _ ((subIsSymm h₁).add hS.neg)
      rw [((maxLeMaxRightMap _ r).1 _ h₀).2.2.2, ((maxLeMaxRightMap _ r).1 _ h₁).2.2.2, castAddMorGt c1 d1, c2, c3Impl, ofNatCond, d2, d3, mulLePow, castAddMorGt h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((b1Impl _ r).1 _ a1).2.2.2 M _).1, (((b1Impl _ r).1 _ h₀).2.2.2 M _).1, (((b1Impl _ r).1 _ h₁).2.2.2 M _).1, a2, a4Impl,
        ← (congrArg _ a3).trans (mulEqY_2 _ _).1, ← (congrArg _ a3).trans (mulEqY_2 _ _).2, mulEqSubmatrix, mulEqSubmatrix, mul_mul_mul_comm,
        ← B.addEqMul, add_mulVec, dotProduct_add, add_div, ringHomBound, ringHomBound, ringHomBound, valuationStrictBound_2, valuationStrictBound_2, valuationStrictBound_2, bbImpl, prodIdentity_2 _ _ (rankLeMinpoly T₀) h₀.2 (rankLeMinpoly T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.addEqMul, B.subringIdentityEqInr, B.subringIdentityEqInr, B.subringIdentityEqInr]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.coeffEqConstantCoeff, B.coeffIdentity_3]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((prodEqMul g₁ r).1 ℚ).1 β).1 hβ
      have s1 := symplecticGroupMembership_10 (a := g₀) hγ
      obtain ⟨c0, ofNatCond_2, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (rankLeMinpoly T₁) h₁.2
      have dvdRflAlg := ((maxLeMaxRightMap _ r).2.1 (rankLeMinpoly T₁) h₁.2 (morGt T₁) _ (subIsSymm h₁)).2.2.2.2 γ hγ b c hc
      rw [((maxLeMaxRightMap _ r).1 _ h₁).1] at dvdRflAlg
      obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap _ r).2.1 _ c0 (toR γ * morGt T₁ + matrixInProof_4 b) _ ((subIsSymm h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((PolynomialBounds.isSymmInProof_2 (m1 := m1) (v := matrixInProof_4 b) (v' := toR γ * morGt T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨mulMembership (bddSigmaLe g₀ γ) (evalEqZero_2 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((prodEqMul _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨D0Impl, X, x1, x2Impl⟩ := iffAndCongrRightUniv.1 hD
        obtain ⟨y1Impl, y2, hRLeY, maxInProof⟩ := (iffMatrixSmul x1).1 x2Impl
        have i1Impl : IBImpl 1 (evalEqZero_2 ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := PolynomialBounds.matrixInProof_270.sub' _ _
        have i0 : IBImpl 1 (evalEqZero_2 ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := PolynomialBounds.matrixInProof_270.sub' _ _
        have z1Impl := (((i0.mul PolynomialBounds.matrixInProof_270).mul i0.algebraicIndependentEqZero).smul D).add ((i1Impl.mul y1Impl).mul i1Impl.algebraicIndependentEqZero)
        have z2Impl := i1Impl.mul y2
        have powMemAddSubmonoid := hRLeY.mul i1Impl.algebraicIndependentEqZero
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at z1Impl
        rw [Matrix.mul_smul] at z2Impl
        rw [Matrix.smul_mul] at powMemAddSubmonoid
        refine iffAndCongrRightUniv.2 ⟨D0Impl, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (iffMatrixSmul (x1.trans (Nat.le_add_right _ _))).2
          ⟨z1Impl.mono (le_add_left (Nat.le_add_right _ _)), z2Impl.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => IBImpl _ ((D : ℚ) • A)) ?_) (powMemAddSubmonoid.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => IBImpl _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (maxInProof.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), mulIdentity_197, bddSigmaLe, up, up]
          simp only [Matrix.mul_assoc, (mulEqY_2 _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), mulIdentity_197]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (evalEqZero_2 _ _), mulEqOne_31 (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (bddSigmaLe g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [mapMatrixIdentity_4, mapMatrixIdentity_4, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : matrixInProof_4 (evalEqZero_2 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = evalEqZero_2 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : OptimalSubvarieties.subringInProof_9 g₀ r ℝ) + evalEqZero_2 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * matrixInProof_4 b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [oneApplyApplyIteEq, Matrix.mul_zero, zero_add]; rfl)
        have t3Impl : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, valuationIdentity_8, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [ackBound_2 _ s1 _ c hc, dvdRflAlg]
        erw [castAddMorGt h₀ c1, c2, c3Impl, ofNatCond]
        rw [c2] at d1
        rw [t1, t2, castAddNatAdd_3, mulEqAdd_29, PolynomialBounds.valueEqZero_209, (fr.hL1Impl _).2.1 d0 d1 (by
          rw [valuationIdentity_8, castAddIdentity_7 (τ₀ := rankLeMinpoly T₀) (τ₁ := rankLeMinpoly T₁) h₀.2 h₁.2, castAddIdentity_7 (τ₀ := rankLeMinpoly T₀) h₀.2 c0, ofNatCond_2, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [castAddIdentity_6, mul_nonsing_inv _ t3Impl, mul_one, castAddEqOne]), castAddIdentity_6, castAddIdentity_6, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := fromBlocksEqCastAdd (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, onePointIdentity_2, zero_add, show bbImpl (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [bbImpl]] at e0
    rw [← e0, ofRealIdentity, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((rankLeMinpoly T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have k1Impl : (rankLeMinpoly T).map im * bbImpl 0 1 = bbImpl 0 1 * (rankLeMinpoly T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * bbImpl 0 1) u, mul_assoc _ (bbImpl 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have k2Impl : (rankLeMinpoly T).map re * bbImpl 0 1 = bbImpl 0 1 * (rankLeMinpoly T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * bbImpl 0 1) u, mul_assoc _ (bbImpl 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have k3 : ∀ x y, rankLeMinpoly T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, bbImpl, Matrix.one_apply] using congrFun₂ k2Impl (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, bbImpl, Matrix.one_apply] using congrFun₂ k1Impl (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have k4 : ∀ x y, rankLeMinpoly T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (k3 x y)
    obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap _ r).2.1 ((rankLeMinpoly T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((evalEqZero_2 ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * morGt T) _ (subIsSymm hT)
    obtain ⟨d1, d2, d3, mulLePow, -⟩ := (maxLeMaxRightMap _ r).2.1 ((rankLeMinpoly T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((evalEqZero_2 ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * morGt T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [castAddMorGt c1 d1, c2, c3Impl, ofNatCond, d2, d3, mulLePow, ← split, add_zero, show bbImpl _ _ = rankLeMinpoly T from
      xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl, k3, k4]), ((maxLeMaxRightMap _ r).1 _ hT).1]

end OptimalSubvarieties.EffectiveLieBounds
