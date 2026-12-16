import P.SpecialClosureComplexity.HilbertFunctionBounds.MvPolynomial
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FractionRingMvPolynomialCarrier
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubmoduleConditionCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial NumberField
open E (snocLast)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2)
open InvariantKernel (matrixInProof_8)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem mulMemZmultiples [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : MatrixCastCondition p A) (y : MatrixCastCondition q B) : MatrixCastCondition (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem matrixMapIntCastEq {A : Matrix a b ℂ} (x : MatrixCastCondition q A) (σ : valuationSubringArithmeticAction) : MatrixCastCondition q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem sumMembership_40 {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, MatrixCastCondition q (A i)) : MatrixCastCondition q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem existsEvalIdentityMatrix {A : FlipCondition n ℚ} (x : MatrixCastCondition q (matrixInProof_8 A)) : ∃ B, SubgroupZModCondition.isAlgebraicIff B = (q : ℚ) • A := by
  choose B h using fun i j => evalIdentity_110 (r := q * A i j) (by simpa [matrixInProof_8] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem aevalIffIdentity (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : MatrixMvPolynomialCondition k ℝ) : aevalIff_2 A (aevalIff_2 B y) = aevalIff_2 (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (ofRealIdentity_4 (Rat.castHom ℝ) A B).symm)
theorem castHomIff {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℚ} : Rat.castHom ℂ ∘ x ∈ integralBound U ↔ x ∈ U :=
  ⟨fun h => PureShimura.L.submoduleIff_8.1 (PureShimura.L.toRMemSubmodule.2 fun φ => by
    simpa [Function.comp_def, isAdicCompleteIdeal] using PureShimura.L.toCMemIntegralBound.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem integralBoundLeLinearMap {U : CoeffConstantZeroCondition n} {V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : integralBound U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem lieSub_10 {D : Dt} {U : CoeffConstantZeroCondition D.n} (h : D.Sub U) : Lie.Sub D.L (integralBound U) := fun x p y r => by
  rw [Lie.colIdentity, PureShimura.L.mulVecDotProductEq]
  refine neg_mem (integralBoundLeLinearMap (V := (integralBound U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ integralBound U from ?_) p)
  rw [PureShimura.L.mulVecDotProductEq]
  refine neg_mem (integralBoundLeLinearMap (V := (integralBound U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ integralBound U from ?_) r)
  rw [← subIff_2, ← valuationStrictBound]; exact castHomIff.2 (h x p y r)
end

variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)
theorem mulIdentity_23 (σ : valuationSubringArithmeticAction) : b.J'.map σ * matrixInProof_8 (idealEqTop ℚ b.ι) = ε.map σ := by
  rw [← matrixIdentity_80 σ, ← ofRealIdentity_4, show matrixInProof_8 (idealEqTop ℚ b.ι) = idealEqTop ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.jjImpl.2.2.2.1
  simp only [← Matrix.mul_assoc, b.jjImpl.1, b.jjImpl.2.2.1] at this
  rw [this]
theorem mulEqA_2 {A : subalgebraInProof_2 D₁.n} {t : GL (Fin D.n) ℂ} (u : b.mvPolynomialInProof_6 A t.1) {p : ℕ} (p0 : 0 < p) (x : MatrixCastCondition p t.1) (y : MatrixCastCondition p t⁻¹.1) :
    MvPolynomialIsHomogeneousCondition_2 (q * (p * q)) A.1 := by
  have H {B : FlipCondition D₁.n ℚ} {s} (e : b.J' * matrixInProof_8 B = s * b.J') (x : MatrixCastCondition p s) := existsEvalIdentityMatrix (A := B) (q := q * (p * q)) (by
    rw [aEqSum b (matrixInProof_8 B)]
    exact sumMembership_40 fun σ _ => mulMemZmultiples (matrixMapIntCastEq b.rat.2.2.1 σ) (by rw [← matrixIdentity_80 σ, ← ofRealIdentity_4, e]; exact matrixMapIntCastEq (mulMemZmultiples x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show matrixInProof_8 A.1 * matrixInProof_8 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.toAffinePoint.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem evalIdentityIdentity_2 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : FlipCondition D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [Bc.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, ofRealIdentity_4, ofRealIdentity_4]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem subMembershipMembership_2 (hE : PtsMatrixCondition) (hA : SubsemiringDepAevalIffCondition) (hε : ε ∈ cenImpl D.L ℂ) (M : ℕ) (M0 : 0 < M) (M3Impl : 3 ∣ M) :
    ∀ γ ∈ D.subMembership M, ∃ β ∈ D₁.subMembership M, idealEqTop ℚ b.ι * SubgroupZModCondition.isAlgebraicIff γ.1 = SubgroupZModCondition.isAlgebraicIff β.1 * idealEqTop ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 M3Impl).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 M3Impl).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.toAffinePoint.2.2.1.2.2.2.1 _ y0Impl, by
    rw [aevalIffIdentity, e, ← aevalIffIdentity]; exact b.toAffinePoint.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ y0Impl)⟩, fun l => by
      have H (k : G D.L ℚ) (h : matrixInProof_25 (subIffIdeal l) 1 (existsCastSubmatrix l k.1).1 ∧ matrixInProof_25 (subIffIdeal l) |‖(M : ℚ_[l])‖| ((existsCastSubmatrix l k.1).1 - 1)) :
          matrixInProof_25 (subIffIdeal l) 1 (existsCastSubmatrix l (Φ k).1).1 ∧ matrixInProof_25 (subIffIdeal l) |‖(M : ℚ_[l])‖| ((existsCastSubmatrix l (Φ k).1).1 - 1) := by
        rw [show (existsCastSubmatrix l (Φ k).1).1 = b.ext _ (existsCastSubmatrix l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (evalIdentityIdentity_2 b _ _), subIdentity_90]
        exact ⟨matrixInProof_331 b one_pos.le h.1, matrixInProof_331 b (abs_nonneg _) h.2⟩
      refine mvPolynomialIffMatrix_3.2 ⟨generalLinearGroupMembership _ (Φ _).2, H _ (mvPolynomialIffMatrix_3.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (mvPolynomialIffMatrix_3.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem gamMatrix_2 (fx : ∀ (F : snocLast) [FiniteDimensional ℚ F] z, (∀ σ : valuationSubringArithmeticAction, ValuationAlgebraMapCondition F σ (.refl ℂ) → σ z = z) → z ∈ F) : SpecialClosureComplexity.SubmoduleConditionSubmoduleCondition_3 := by
  intro hC hO hT hR hD hB hE hA D sD
  obtain ⟨gam_2, hT⟩ := hT D
  obtain ⟨matrixInProof_11, hR⟩ := hR D sD
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨continuousGtFderiv, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨cBImpl, hB⟩ := hB D sD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨cBImpl, (((gam_2 + 2) * matrixInProof_11 + 2) * continuousGtFderiv + 2) * cBImpl + ((gam_2 + 2) * matrixInProof_11 + (((gam_2 + 2) * matrixInProof_11 + 2) * continuousGtFderiv + 2) * cBImpl) + 1, fun y U B am totalDegreeIffEval valuationBound => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am totalDegreeIffEval valuationBound
  obtain ⟨R, q, hq, rtImpl, dg, submoduleInProof_2⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := powNeRootSet (minpoly.ne_zero_of_finite ℚ δ) q0 submoduleInProof_2
  obtain ⟨M, mulBoundInProof_3⟩ : ∃ M : snocLast, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, eSImpl, hS⟩, fd, rk, cm⟩ := detIdentity_2 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) rtImpl.pt.2.1 r2 mulBoundInProof_3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have hMulBoundIdentity_2 : ζ ∈ M := mulBoundInProof_3 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have hMulBoundIdentity_14 (j) : IntegralBoundLieCondition M (R.π j) := fun a c => mulBoundInProof_3 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((rtImpl.pr j).2.2.1 a c)
  have naturalInProof_46 := hζ.ne_zero q0.ne'
  have hIsIntegralIdentity_35 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, hAddIdentity_93, mF⟩ : ∃ F : snocLast, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ mvPolynomialInProof_96, inf_le_left, fun _ => Iff.rfl⟩
  have subalgebraGt_2 {A : FlipCondition D.n ℂ} (p : IntegralBoundLieCondition M A) (r : A.map (starRingAut : valuationSubringArithmeticAction) = A) : IntegralBoundLieCondition F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion hAddIdentity_93).toLinearMap (IntermediateField.inclusion hAddIdentity_93).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : valuationSubringArithmeticAction) = R.π (R.valuationSubringInProof_2 j) := (rtImpl.pr j).2.2.2.2.1
  have IsCMConditionUniformBoundsCondition : integralBound 𝔱 ≤ integralBound U := Submodule.span_mono (Set.image_mono le)
  have constantCoeffEqAdd {a} (m : a ∈ integralBound U) := aevalIdentityAevalMem R (fun s p => lieSub_10 am.2.1 s (IsCMConditionUniformBoundsCondition p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => sD.1 (subMemSubmodule_2 Complex.ofRealHom (((PureShimura.L.xEqZero_2 D.mem
    (aEqB_2 fun a => ((R.mulEqDiagonal_2 _ (algLeCard R le_rfl e.elim)).1 _ (algLeCard R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (valueEqZero_36 _).symm))
  obtain ⟨ε, hε, e1, e2, e3Impl⟩ := mulIdentity_401 R D.mem i
  have hMapRingHomIdentity_2 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := aEqB_2 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have e4 (σ : valuationSubringArithmeticAction) (g : ValuationAlgebraMapCondition F σ (.refl ℂ)) : ε * ε.map σ = ε := (e3Impl _ (aevalGtEval σ hε) 1 (by
    have p : (R.π i + R.π (R.valuationSubringInProof_2 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.continuousLinearMapProj i).2.1, (R.continuousLinearMapProj i).2.2.1 _ fun e => by have := valuationSubringIdentity_15 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.valuationSubringInProof_2 i)).map σ = R.π i + R.π (R.valuationSubringInProof_2 i) := matrixReflEq (subalgebraGt_2 (A := R.π i + R.π (R.valuationSubringInProof_2 i)) (fun a c => add_mem (hMulBoundIdentity_14 _ a c) (hMulBoundIdentity_14 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, involutiveValuationSubring R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← ofRealIdentity_4, mul_add, hMapRingHomIdentity_2 e1, hMapRingHomIdentity_2 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (hAddIdentity_93 m) σ).1, by
      rw [← (cm z (hAddIdentity_93 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hAddIdentity_93).toLinearMap) (IntermediateField.inclusion hAddIdentity_93).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← e4 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, ofRealIdentity_4, existsPolyLie, mulIdentity_123 D (aevalGtEval σ hε) hε, e4 σ g,
        e4 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (e4 _ reflSymmApplyEq)
    (fun z => (R.continuousLinearMapProj i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (mulIdentity_511 R (fun s _ => c s) i).2.imp (e3Impl ω c)
  have valuationSubringValuation {A : FlipCondition D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ integralBound 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : MatrixCastCondition q A := fun a c => by
    rw [aEqSum_2 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (sumMembership_40 (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((hIsIntegralIdentity_35 _).sub isIntegral_one).mul ((rtImpl.pr j).2.1 a c)
  have : ∀ j, ∃ A : subalgebraInProof_2 D₁.n, (D₁.Hom D₁ A.1 ∧ MvPolynomialIsHomogeneousCondition_2 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ idealEqTop ℚ b.ι *ᵥ a = idealEqTop ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ idealEqTop ℚ b.ι *ᵥ a = idealEqTop ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ integralBound U) := fun j => by
    obtain ⟨ν, n1, n2Impl⟩ : ∃ ν, (R.z j ∉ integralBound U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ integralBound U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ integralBound U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (nBound_3 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lieSub_10 am.2.1)
          (fun k m => (constantCoeffEqAdd (integralBoundBound starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← valuationStrictBound, (R.continuousLinearMapProj k).2.1, ← valueEqZero_36 (starRingAut : valuationSubringArithmeticAction)]; exact mt (subMemSubmodule_2 _) (R.continuousLinearMapProj k).1
    obtain ⟨t, g, t1, t2⟩ := powIdentity_190 R ν naturalInProof_46
    have nInProof_4 : ∀ s ∈ integralBound U, t.1 *ᵥ s = s := fun s m => algLeCard R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (constantCoeffEqAdd m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (n2Impl k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [aEqSum_2 R t1 t2]
      refine subalgebraGt_2 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem hMulBoundIdentity_2 _) (one_mem _)) (hMulBoundIdentity_14 k a c)
      · rw [Matrix.map_add _ (map_add _), matrixEqOne_4]
        refine congrArg _ ((map_sum (starRingAut : valuationSubringArithmeticAction).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (involutiveValuationSubring R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, valuationSubringIdentity_15, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ integralBound U, matrixInProof_8 A.1 *ᵥ matrixInProof_8 (idealEqTop ℚ b.ι) *ᵥ s = matrixInProof_8 (idealEqTop ℚ b.ι) *ᵥ s := fun s m => xEqY_39 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mulIdentity_23, ← ofRealIdentity_4, ← (iffSubmoduleMemIInf.1 g).2 _ hε, ← xIdentity_60 σ s, ← valuationStrictBound, ← valuationStrictBound,
        ← mulVec_mulVec, nInProof_4 _ (integralBoundBound σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aevalIff_2 C w = matrixInProof_8 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (valuationStrictBound _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have mLeN := b.toAffinePoint.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, mLeN, ?_⟩)).2.2, mulEqA_2 b u rtImpl.pt.2.1 (valuationSubringValuation t1 t2)
      (valuationSubringValuation (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => aIdentity_7.1 (inv_mem (aIdentity_7.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => subMemSubmodule_2 (Rat.castHom ℂ) (by rw [valuationStrictBound, valuationStrictBound]; exact fU _ (castHomIff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [subMemSubmodule_2 Complex.ofRealHom (x := aevalIff_2 A.1 (aevalIff_2 _ y)) (y := aevalIff_2 _ y) (by
        rw [rc, rc]
        exact fU _ (PureShimura.L.toCMemIntegralBound.2 fun φ => PureShimura.L.toRMemSubmodule.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ naturalInProof_46), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * matrixInProof_8 (idealEqTop ℚ b.ι) = ε := mulIdentity_23 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [valuationStrictBound] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (mulIdentity_511 R (fun s m => by rw [(iffSubmoduleMemIInf.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have toAffinePoint := b.toAffinePoint.2.2.1
  have h1 := finrankEqSubmodule le_rfl hq
  have ContainsSpecialLinearPtsCondition := b.toAffinePoint.2.1
  refine ⟨D₁, idealEqTop ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.toAffinePoint.1, n1, ⟨toAffinePoint.1.imp fun _ p => ⟨p.1, p.2.1.trans ContainsSpecialLinearPtsCondition, p.2.2⟩, toAffinePoint.2⟩,
    subInProof_43 h1 (finrankEqSubmodule (finrankEqSubmodule h1 (hD M F S q rk eSImpl hAddIdentity_93 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => castHomIff.1 ?_⟩,
    subMembershipMembership_2 b hE hA hε⟩
  have m := algLeCard R IsCMConditionUniformBoundsCondition fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := mulEqOne_8 toAffinePoint.2.1
  refine algLeCard R IsCMConditionUniformBoundsCondition fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← matrixEqOne_4 (Rat.castHom ℂ), ← hI, ofRealIdentity_4, ← mulVec_mulVec]
  refine (congrArg _ (xEqY_39 b fun σ => ?_)).trans (mulVec_zero _)
  have := (constantCoeffEqAdd (integralBoundBound σ m) j).resolve_right n
  rw [valuationStrictBound, mulVec_mulVec, ← (mulIdentity_511 R (fun s _ => aevalGtEval σ hε s) j).1, ← mulIdentity_23 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
