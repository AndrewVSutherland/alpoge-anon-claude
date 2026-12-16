import P.SiegelModularVarieties.UniformizingMaps.ProductSubmodules
import P.MixedShimuraVarieties.MixedLieSubalgebras.Chart
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR
import P.SiegelSubdomainBounds.SubdomainZilberPink.Nonnegative

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura PureShimura.SubmoduleCondition_4 Filter Topology
section
variable {D : Dt} {y₀ y : MatrixMvPolynomialCondition D.n ℝ} (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition)
theorem comapIdentityEqZero_5 : D.pm y *ᵥ comapIdentity y = 0 := (submoduleComapIdentity y).pm (by simp)
theorem valueEqZero_208 : D.co y y = 0 := by rw [Dt.co, comapIdentityEqZero_5, mulVec_zero, smul_zero]
theorem convexInProof_3 (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (cardEqMinpoly h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.xiImpl, Lie.colIdentity, comapIdentity, mulVec_add, mulVec_smul] <;> ring
include ch
theorem eventuallyNhdsWithinIffSelfMemNhds (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include auImpl
theorem injOnInProof (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((auImpl D).2.2 y h).2.2.2 _ u (chartImpl ch auImpl h b).2.1 (chartImpl ch auImpl h b).2.2).1 _ (e ▸ (chartImpl ch auImpl h a).2.2)
theorem matrixLinearMapGt (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → MatrixMvPolynomialCondition D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : ConstAlgebraMapMemCondition (totalDegreeEqAeval S c) fun z => D.co y₀ (p z)) : ConstAlgebraMapMemCondition (totalDegreeEqAeval S c) fun z => D.co y (p z) := by
  have r1 : ConstAlgebraMapMemCondition (totalDegreeEqAeval S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.natDegreeNeEval (matrixInProof_14 D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : ConstAlgebraMapMemCondition (totalDegreeEqAeval S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [Dt.e2, sq]
    exact ((ConstAlgebraMapMemCondition.const 1).add r1).add ((r1.singleIdentity_8 r1 (LinearMap.mul ℂ _)).natDegreeNeEval ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.natDegreeNeEval (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.singleIdentity_8 (.const (comapIdentity y)) toLin'.toLinearMap).natDegreeNeEval (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨w1Impl, a1, t1⟩ := chartImpl ch auImpl h₀ a
  obtain ⟨w2Impl, -, t2⟩ := chartImpl ch auImpl h a
  obtain ⟨f1, f2⟩ := zMembership h₀ w1Impl a1 t1
  have i0 := (L.mulIdentity_159 h₀).1
  have i := (L.mulIdentity_159 h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ comapIdentity y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ submoduleInProof_178 a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ submoduleInProof_178 a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (comapIdentity y₀), (mulEqOne_11 h₀ w1Impl).1, one_mulVec, mulVec_sub, comapIdentityEqZero_5, sub_zero] at e1
    rw [comapIdentityIdentity_22 w2Impl, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (eventuallyNhdsWithinIffSelfMemNhds ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval matrixInProof_37 grpOver ofRealIdentity toC)
open AdelicGaloisAction.arithmeticActionSubring
variable {g : ℕ} {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π : Pt g → MatrixMvPolynomialCondition D.n ℝ} (h : AlgebraicNumbersMatrixIntermediate D b π) {τ τ' Y : Pt g} {a : MatrixMvPolynomialCondition D.n ℂ} {c : ℂ}
include h
theorem toCEqRangeInclusion (t : τ ∈ pNeEval g) : toC (ofRealIdentity τ) = (2 : ℂ) • rangeInclusion ℂ b (comapIdentity (π τ)) := by
  rw [h.ofRealIdentity τ t, ← map_smul, ← map_smul, toC]
  exact (rangeInclusionIdentity_2 ofRealHom _).trans (congrArg _ (funext fun i => by simp [comapIdentity]))
theorem aevalElim (l1 : SiegelModularVarieties.coefficientNormImpl) (t : τ ∈ pNeEval g) (w : submoduleInProof_3 (π τ) c a) {B : Matrix (SiegelModularVarieties.idealMvPowerSeries_2 g) (Fin g) ℂ} (e : toC (ofRealIdentity τ) * B = c • B)
    (c2 : c * c = -1) : rangeInclusion ℂ b a * B = 0 := by
  have j : toC (ofRealIdentity τ) * toC (ofRealIdentity τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (ofRealIdentity τ) * rangeInclusion ℂ b a = rangeInclusion ℂ b a * toC (ofRealIdentity τ) + (2 * c) • rangeInclusion ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, Dt.ofRealIdentity_2, h.toLtImpl.colIdentity, toCEqRangeInclusion h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (ofRealIdentity τ) * (rangeInclusion ℂ b a * B) = (3 * c) • (rangeInclusion ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (ofRealIdentity τ) * (toC (ofRealIdentity τ) * (rangeInclusion ℂ b a * B)) = (3 * c) • (3 * c) • (rangeInclusion ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem subfieldIff (l1 : SiegelModularVarieties.coefficientNormImpl) (addLePow_2 : SiegelModularVarieties.GrpOverDetCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (t : τ ∈ pNeEval g) : ∃ Λ : Pt g →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ,
    ∀ τ' ∈ pNeEval g, ∀ Y, τ' * (1 + Y) = τ + grpOver τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := SubdomainZilberPink.submoduleInProof_10.toCEqMatrix t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.ofRealIdentity_2 (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (matrixInProof_37 τ) ∘ₗ rangeInclusion ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.toLtImpl.injectiveRangeInclusion (by
      have e' := aevalElim h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change rangeInclusion ℂ b a * matrixInProof_37 τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := addLePow_2 g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (rangeInclusion ℂ b a)] at e e' ⊢
      rw [matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (rangeInclusion ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (matrixInProof_37 (grpOver τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := chartImpl ch auImpl (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := aevalElim h l1 t' (s.2 ▸ submoduleInProof_178 s.1 _) (SubdomainZilberPink.submoduleInProof_10.toCEqMatrix t').1 I_mul_I
  have o : matrixInProof_37 τ' * (1 + Y) = matrixInProof_37 τ + matrixInProof_37 (grpOver τ) * Y := by
    rw [matrixInProof_37, matrixInProof_37, matrixInProof_37, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (SiegelModularVarieties.idealMvPowerSeries_2 g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [comapIdentityIdentity_22 w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← toCEqRangeInclusion h t, ← toCEqRangeInclusion h t'] at k
  rw [Matrix.sub_mul, (SubdomainZilberPink.submoduleInProof_10.toCEqMatrix t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, aevalElim h l1 t w e2 c2, Matrix.zero_mul] at k
  change rangeInclusion ℂ b (D.co (π τ) (π τ')) * matrixInProof_37 τ = matrixInProof_37 (grpOver τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end MixedShimura.ModelSequenceOfBlowupsCondition
