import P.MumfordTateHeights.EffectiveLieBounds.SubringSubalgebra
import P.MumfordTateHeights.EffectiveLieBounds.Submodule
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : matrixSymplecticGroup g R) (M : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R)
theorem mulIdentity_71 : valuationLePow (Fin r) (A * B) = valuationLePow (Fin r) A * valuationLePow (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem blockDiagonalTransposeBlockEq : (valuationLePow (Fin r) A)ᵀ = valuationLePow (Fin r) Aᵀ := blockDiagonal_transpose _
theorem mvPolynomialIdentity_94 : valuationLePow (Fin r) (1 : matrixSymplecticGroup g R) = 1 := blockDiagonal_one
theorem blockDiagonalNegBlockDiagonalMapEq : valuationLePow (Fin r) (-A) = -valuationLePow (Fin r) A := blockDiagonal_neg fun _ => A
theorem mvPolynomialIdentity_43 {S : Type} [CommRing S] (φ : R →+* S) : (valuationLePow (Fin r) A).map φ = valuationLePow (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem mulIdentity_685 (w : OptimalSubvarieties.subringInProof_9 g r R) : valuationLePow (Fin r) A *ᵥ comapIffValuation_3 w = comapIffValuation_3 (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, comapIffValuation_3, Matrix.mul_apply]
theorem mulIffSubmatrix : valuationLePow (Fin r) A * M = M * valuationLePow (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (valuationLePow (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * valuationLePow (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem finrankEqA_2 {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem arithmeticActionSubtype (l2Impl : TendstoFilterCondition) {τ : Pt g} (hτ : τ ∈ pNeEval g) {D P} (h : SubalgebraEndMatrixCondition (r := r) τ D P) (γ : submoduleAddSubmonoid g) :
    SubalgebraEndMatrixCondition (arithmeticActionImpl γ.1 τ) D (valuationLePow (Fin r) γ.1 * P * valuationLePow (Fin r) γ⁻¹.1) := by
  have i1Impl : ∀ γ : submoduleAddSubmonoid g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have i2Impl : valuationLePow (Fin r) γ⁻¹.1 * valuationLePow (Fin r) γ.1 = 1 := by
    rw [← mulIdentity_71, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), mvPolynomialIdentity_94]
  have i3Impl : ∀ γ : submoduleAddSubmonoid g, (valuationLePow (Fin r) γ.1)ᵀ * valuationLePow (Fin r) (J _ ℤ) = valuationLePow (Fin r) (J _ ℤ) * valuationLePow (Fin r) γ⁻¹.1 := fun γ => by
    rw [blockDiagonalTransposeBlockEq, ← mulIdentity_71, ← mulIdentity_71, ← mul_one (_ * J _ ℤ), ← i1Impl γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, i2Impl, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, i3Impl, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, i3Impl, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : valuationLePow (Fin r) (ofRealIdentity τ) * P.map φ = P.map φ * valuationLePow (Fin r) (ofRealIdentity τ) := h.2.2.2
    have i4Impl := congrArg (·.map φ) i2Impl
    simp only [Matrix.map_mul, mvPolynomialIdentity_43, Matrix.map_one _ (map_zero φ) (map_one φ)] at i4Impl
    show valuationLePow (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * valuationLePow (Fin r) _
    rw [(l2Impl g).1, (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 γ).1).2 τ hτ).2.1, show toR (derivationInProof γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, i1Impl, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, mvPolynomialIdentity_43, mvPolynomialIdentity_43, mulIdentity_71, mulIdentity_71]
    simp only [mul_assoc]
    rw [← mul_assoc (valuationLePow _ (γ⁻¹.1.map φ)), ← mul_assoc (valuationLePow _ (γ⁻¹.1.map φ)), i4Impl, one_mul, one_mul, ← mul_assoc (valuationLePow _ (ofRealIdentity τ)), h4,
      mul_assoc]

theorem existsPoly_2 (fr : MumfordTateBounds.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, PolynomialBounds.Poly f ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c₀ τ →
    ∀ D P, SubalgebraEndMatrixCondition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', s4Impl⟩ := fr.mvPolynomialInProof_11 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, cardGt⟩ := fr.frameInProof_12 (idealMvPowerSeries_2 g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (PolynomialBounds.Poly.const ⌈C⌉₊).mul ((PolynomialBounds.Poly.idImpl.mul (PolynomialBounds.Poly.idImpl.mul (.const (Fintype.card (idealMvPowerSeries_2 g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.frameInProof_2 _ (Fin r) _ _ _ hc ((fr.frameInProof_2 _ (Fin r) _ _ _ hc' (s4Impl τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (matrixInProof_17 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = valuationLePow (Fin r) (matrixInProof_17 τ) from kronecker_one _] at w
  have u : IsUnit (valuationLePow (Fin r) (matrixInProof_17 τ)).det := isUnit_det_of_right_inverse (B := valuationLePow (Fin r) (matrixInProof_17 τ)⁻¹) (by
    rw [← mulIdentity_71, mul_nonsing_inv _ (by rw [((fr.hL1Impl g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), mvPolynomialIdentity_94])
  have tm : ∀ A B : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, matrixInProof_33 (A * B) = matrixInProof_33 A * matrixInProof_33 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixInProof_33 h.2.1
  have h3 := congrArg matrixInProof_33 h.2.2.1
  have h4 : valuationLePow (Fin r) (ofRealIdentity τ) * ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) = ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) * valuationLePow (Fin r) (ofRealIdentity τ) := h.2.2.2
  rw [show ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P) = matrixInProof_33 P by ext; simp [ThetaFunctions.matrixInProof_4, ThetaFunctions.isAlgebraicIff, matrixInProof_33]] at h4
  rw [tm, show matrixInProof_33 ((D : ℤ) • P) = (D : ℝ) • matrixInProof_33 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixInProof_33 (valuationLePow (Fin r) (J (Fin g) ℤ)) = valuationLePow (Fin r) (J (Fin g) ℝ) from (mvPolynomialIdentity_43 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixInProof_33 Pᵀ = (matrixInProof_33 P)ᵀ from rfl] at h3
  have h5 : (matrixInProof_33 P)ᵀ * valuationLePow (Fin r) (matrixInProof_17 τ) = valuationLePow (Fin r) (matrixInProof_17 τ) * matrixInProof_33 P := by
    rw [matrixInProof_17, blockDiagonalNegBlockDiagonalMapEq, mulIdentity_71, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have D0Impl : (0 : ℝ) < D := by exact_mod_cast h.1
  have h6Impl := finrankEqA_2 (e := (D : ℝ)⁻¹ • matrixInProof_33 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ D0Impl.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D0Impl] at h6Impl
  have := cardGt _ _ (D * (D * Fintype.card (idealMvPowerSeries_2 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h6Impl D0Impl.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem redExistsPoly : ExtMatrixConditionCondition := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.frameInProof_46 g
  obtain ⟨f, hf, H⟩ := existsPoly_2 fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, logLeMul, -⟩ := fr.frameInProof_5 g
  obtain ⟨f', hf', H'⟩ := PolynomialBounds.existsPoly 𝔰.toSubmodule
  have k := PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((PolynomialBounds.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((PolynomialBounds.polyCardFactorial (idealMvPowerSeries_2 g × Fin r)).comp (hf.add (PolynomialBounds.Poly.idImpl.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := arithmeticActionSubtype fr.hL2 hτ h γ
  have idealEqTop : ∀ A B : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, ThetaFunctions.isAlgebraicIff (A * B) = ThetaFunctions.isAlgebraicIff A * ThetaFunctions.isAlgebraicIff B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have subringInProof_19 : ∀ A : matrixSymplecticGroup g ℤ, ThetaFunctions.isAlgebraicIff (valuationLePow (Fin r) A) = valuationLePow (Fin r) (derivationInProof A) := fun A => mvPolynomialIdentity_43 A (Int.castRingHom ℚ)
  have i1Impl : valuationLePow (Fin r) (derivationInProof γ⁻¹.1) * valuationLePow (Fin r) (derivationInProof γ.1) = 1 := by
    rw [← mulIdentity_71, ← PolynomialBounds.mulEqOne_9, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), mvPolynomialIdentity_94]
  have i2Impl : ∀ w, subgroupRingAut D (valuationLePow (Fin r) γ.1 * P * valuationLePow (Fin r) γ⁻¹.1) (derivationInProof γ.1 * w) ↔ subgroupRingAut D P w := fun w => by
    rw [subgroupRingAut, subgroupRingAut, ← mulIdentity_685, mulVec_mulVec, idealEqTop, idealEqTop, subringInProof_19, subringInProof_19, mul_assoc, i1Impl, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (valuationLePow (Fin r) (derivationInProof γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (valuationLePow (Fin r) (derivationInProof γ⁻¹.1)), i1Impl, one_mulVec] using this
  generalize valuationLePow (Fin r) γ.1 * P * valuationLePow (Fin r) γ⁻¹.1 = P' at h' i2Impl
  have ib : IBImpl (f D) (ThetaFunctions.isAlgebraicIff P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := logLeMul (Set.range fun p : Fin r × Fin r => (ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at z1Impl z2Impl
  let ψ : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] (idealMvPowerSeries_2 g × Fin r → ℚ) := toLin' (ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) ∘ₗ (matrixInProof_208 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ subgroupRingAut D P' w := fun w => by
    show (ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) *ᵥ comapIffValuation_3 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, subgroupRingAut]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    PolynomialBounds.wordInProof (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : idealMvPowerSeries_2 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((ThetaFunctions.isAlgebraicIff P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (z1Impl A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    PolynomialBounds.wordInProof (PolynomialBounds.cardFactorial_7 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (i2Impl w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(z2Impl _).2 ((mulIffSubmatrix _ (ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff P'))).1 h'.2.2.2), (s2 _).2 ((fr.hL1Impl g).1 _ hγ.1).2.1⟩
  · rw [subgroupRingAut, ← mulIdentity_685, mulVec_mulVec, ← (mulIffSubmatrix _ _).2 ((z1Impl a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact PolynomialBounds.iffMatrixMono.2 fun i j => PolynomialBounds.iffMatrixMono.1 (((PolynomialBounds.singleInProof_9 i j).mul (ib.sub' (·, p.1) (·, p.2))).intermediateFieldGt
      ((ib.sub' (·, p.1) (·, p.2)).mul (PolynomialBounds.singleInProof_9 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine PolynomialBounds.iffMatrixMono.2 fun i j => (PolynomialBounds.iffMatrixMono.1 (ib.intermediateFieldGt (PolynomialBounds.matrixInProof_270.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((ThetaFunctions.isAlgebraicIff P' - (D : ℚ) • 1) *ᵥ comapIffValuation_3 (single i j 1)) p
    rw [show comapIffValuation_3 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [comapIffValuation_3, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end OptimalSubvarieties.EffectiveLieBounds
