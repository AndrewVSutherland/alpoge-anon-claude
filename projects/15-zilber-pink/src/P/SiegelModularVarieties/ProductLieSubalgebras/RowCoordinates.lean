import P.SiegelThetaBounds.ThetaCharacteristics.LinearMapMulRight
import P.SiegelModularVarieties.ProductLieSubalgebras.SubmatrixMulKroneckerMul
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.CastAddAddCases
import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (Bd)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (matrixInProof_44 LieSubmoduleCondition_3 CharZeroIsAlgClosedCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 aMemU matrixIdentity_79 injectiveMatrix_2 matrixIdentity_96)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem tracePos_5 (l1 : coefficientNormImpl) {τ : Pt g} (hτ : τ ∈ pNeEval g) {z : matrixSymplecticGroup g ℝ} (h : z * ofRealIdentity τ = ofRealIdentity τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := SiegelModularVarieties.GaloisOrbitLemmas.G.tracePos a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have hJImpl := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(ofRealIdentity τ * J (Fin g) ℝ)) (by
    unfold matrixInProof_17; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - hJImpl), transpose_transpose,
    show zᵀ * matrixInProof_17 τ * z * -(ofRealIdentity τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold matrixInProof_17
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * ofRealIdentity τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem castRingHomMapMatrix (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (pairIdentity : ThetaFunctions.subfieldInProof_4) : CharZeroIsAlgClosedCondition := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g ℝ := (Int.castRingHom ℝ).mapMatrix
  have mvPolynomialElimInr_13 : ∀ z, toR (derivationInProof z) = φ z := fun z => by ext i j; simp [toR, derivationInProof, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, colIdentityMemValuationSubring.mulEqOne_16, map_one]
  let A : AddSubgroup (matrixSymplecticGroup g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * ofRealIdentity τ = ofRealIdentity τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(l2Impl g).1, (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, mvPolynomialElimInr_13, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * ofRealIdentity τ * e1
      + e1 * (ofRealIdentity τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := colIdentityMemValuationSubring.integrableGtMeasure x
  have key := pairIdentity A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, colIdentityMemValuationSubring.mulEqOne_26, mul_one] using this
    have a2 := congrArg derivationInProof a1
    rw [colIdentityMemValuationSubring.mulIdentity_12, colIdentityMemValuationSubring.mulIdentity_12, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := tracePos_5 l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← colIdentityMemValuationSubring.mapMatrixIdentity_13 (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := colIdentityMemValuationSubring.mulEqOne_16 γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← mvPolynomialElimInr_13, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def rowCoordinates (g r : ℕ) (R : Type) [CommRing R] : (idealMvPowerSeries_2 g × Fin r → R) ≃ₗ[R] OptimalSubvarieties.subringInProof_9 g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem rowCoordinatesIdentity_2 (x : idealMvPowerSeries_2 g × Fin r → R) (p j) : rowCoordinates g r R x p j = x (p, j) := rfl
theorem rowCoordinatesIdentity (A : matrixSymplecticGroup g R) (x : idealMvPowerSeries_2 g × Fin r → R) :
    rowCoordinates g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * rowCoordinates g r R x := by
  ext p j
  simp [rowCoordinatesIdentity_2, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := idealMvPowerSeries_2 g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem matrixEqRowCoordinates (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (x : idealMvPowerSeries_2 g × Fin r → R) :
    matrixInProof_44 (fun j k => of fun p q => P (p, j) (q, k)) (rowCoordinates g r R x) = rowCoordinates g r R (P *ᵥ x) := by
  ext p j
  simp [matrixInProof_44, rowCoordinatesIdentity_2, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := idealMvPowerSeries_2 g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem matrixIdentity_773 (A : matrixSymplecticGroup g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem matrixEqMul_37 (A B : matrixSymplecticGroup g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem matrixIdentity_839 (A : matrixSymplecticGroup g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem castIdentity_13 {R' : Type} [CommRing R'] (f : R →+* R') (A : matrixSymplecticGroup g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem matrixJSquared (l1 : coefficientNormImpl) (e1 : ThetaFunctions.E1Impl) : LieSubmoduleCondition_3 := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (idealMvPowerSeries_2 g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX hLowIff hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ hLowIff.1
  have EEImpl : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [matrixEqMul_37, J_squared, matrixIdentity_773, one_kronecker_one]
  have matrixInProof_97 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (castIdentity_13 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have hSubmoduleIdentity : ∀ (A : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℝ) x y,
      ThetaFunctions.subringIdentity (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [ThetaFunctions.subringIdentity, matrixInProof_97, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have q1Impl : (ofRealIdentity τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = matrixInProof_17 τ ⊗ₖ 1 := by
    rw [matrixIdentity_839, matrixEqMul_37, eq_neg_of_add_eq_zero_left a2]; rfl
  have q2Impl := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ submoduleInProof_2 𝔥, ∀ y ∈ submoduleMatrix_6 ℝ B, Y * y ∈ submoduleMatrix_6 ℝ B := fun Y hY y hy =>
    SiegelModularVarieties.InrInlCondition.submoduleIdentity_11 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : matrixSymplecticGroup g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact vMembership_3 ⟨⟨(matrixInProof_23 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrixIdentity_79 (K := ℝ) A b).subst (motive := (· ∈ submoduleMatrix_6 ℝ B)) (submoduleMatrixMembership (hB A hA b hb))) y hy)
  have keep' : ∀ Y ∈ submoduleInProof_2 𝔥, ∀ x ∈ (submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap := fun Y hY x hx => by
    show rowCoordinates g r ℝ _ ∈ submoduleMatrix_6 ℝ B
    rw [rowCoordinatesIdentity]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, p3Impl, -, primrecGt⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (ofRealIdentity τ ⊗ₖ 1) ((submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap) X
    ⟨by rw [matrixIdentity_839, J_transpose, matrixIdentity_773], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, EEImpl, neg_neg]),
      by rw [matrixEqMul_37, a1, matrixIdentity_773, one_kronecker_one], fun x y => by
        rw [hSubmoduleIdentity, hSubmoduleIdentity, q1Impl, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 q2Impl.1).eq, dotProduct_comm],
      fun x hx => by rw [ThetaFunctions.detIdentity, hSubmoduleIdentity, q1Impl]; simpa using q2Impl.dotProduct_mulVec_pos hx⟩
    ⟨EEImpl ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => vMembership_3 (rowCoordinates g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := colIdentityMemValuationSubring.cardIdentityEqSingle fun p : idealMvPowerSeries_2 g × Fin r => b p.1 p.2
      have e : ThetaFunctions.toSubmoduleInProof z = (F : ℝ) • (rowCoordinates g r ℝ).symm (matrixInProof_23 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (submoduleMatrixMembership (K := ℝ) hb)) _ hx) (keep' _ hLowIff.2.2)
  have cast : ∀ x : OptimalSubvarieties.subringInProof_9 g r ℚ, matrixInProof_23 ℝ (matrixInProof_44 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      rowCoordinates g r ℝ (ThetaFunctions.matrixInProof_4 P *ᵥ (rowCoordinates g r ℝ).symm (matrixInProof_23 ℝ x)) := fun x => by
    rw [show x = rowCoordinates g r ℚ ((rowCoordinates g r ℚ).symm x) from rfl, matrixEqRowCoordinates]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => aMemU (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => injectiveMatrix_2 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (submoduleMatrixMembership (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (primrecGt _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (ThetaFunctions.matrixInProof_4 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← hSubmoduleIdentity, p3Impl, ThetaFunctions.subringIdentity, matrixInProof_97, mulVec_mulVec, dotProduct_comm]
  have s2 : (matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * matrixInProof_23 ℝ A ⊗ₖ 1) := by
    have := congrArg (matrixInProof_23 ℝ) (eq_neg_of_add_eq_zero_left (hLowIff.2.1 A hA))
    rw [← neg_mul, matrixIdentity_79, matrixIdentity_79, ← J_transpose, matrixInProof_23, matrixInProof_23, matrixInProof_23, transpose_map, transpose_map] at this
    rw [matrixIdentity_839, matrixEqMul_37, matrixEqMul_37, ← matrixIdentity_773, ← neg_mul, ← J_transpose, ← matrixIdentity_96 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have s3Impl : ThetaFunctions.matrixInProof_4 P * (matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P) = matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (keep' _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have s4Impl := congrArg transpose s3Impl
  have cardGt := EEImpl ℝ
  simp only [transpose_mul] at s4Impl
  have synthInstanceCheckSynthOrder : matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P = ThetaFunctions.matrixInProof_4 P * matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize ThetaFunctions.matrixInProof_4 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(s4Impl * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [s3Impl] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + cardGt * (a * p) - cardGt * (p * a)
  refine injectiveMatrix_2 (K := ℝ) ?_
  rw [matrixIdentity_79, matrixIdentity_79]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := idealMvPowerSeries_2 g), Matrix.one_apply, ThetaFunctions.matrixInProof_4, -Fintype.sum_sum_type] using
    congrFun (congrFun synthInstanceCheckSynthOrder (p, j)) (q, k)

end OptimalSubvarieties.ThetaGaloisOrbits
