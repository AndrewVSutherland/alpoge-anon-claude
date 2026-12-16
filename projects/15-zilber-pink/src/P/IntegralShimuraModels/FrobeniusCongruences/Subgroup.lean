import P.IntegralShimuraModels.FrobeniusCongruences.MatMemZpowers
import P.IntegralShimuraModels.AutomorphicGradedModel.DvdThreePos

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.FrobeniusCongruences
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.Q PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open PureShimura.AdelicGaloisAction hiding k
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl algebraicIndependentEqZero idealEqFinrank)
open LT.A (injectiveComapIdentity comapIdentityIdentity_3 fderivIdentityEvalEq)
variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {δ : FlipCondition D.n ℚ}

theorem aIdentity_69 {a : ℂ} (h : IsAlgebraic ℚ a) : expAevalIdentity fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine impMulPos (maxGt_2 (isFractionRingIsAlgebraicIffMem_2 h) (ofFiniteProdPosGt fun b : P.rootSet ℂ => isFractionRingIsAlgebraicIffMem_2 (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := isLocalRingIffValuation hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (valuationEqOne_14 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (valuationEqOne_14 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := maximalIdealIff.2 ((maximalIdealIff.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((maximalIdealIff.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem aIdentity_16 (K : dualNumber) [FiniteDimensional ℚ K] : FiniteDimensionalValuationSubring fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := impValuationSubring (maxGt (onePosMatrixGt K) (primeImp (ofFiniteProdPosGt fun i => aIdentity_69
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem wittVector_3 (b : ContainsSpecialLinearImpl D c 𝔱) {A A' : FlipCondition D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := ProdInductionNonemptyIsAlgebraicTheory.wbImpl b.1 b.2.1
  have k : ∀ A : FlipCondition D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = idealEqFinrank A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((integralBoundLeLinearMap (V := LinearMap.ker (idealEqFinrank A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.coeffMemE β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (ProdInductionNonemptyIsAlgebraicTheory.addIdentity_11 β (e t) (by
        rw [← mulVec_smul, ← e, fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((integralBoundLeLinearMap (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (idealEqFinrank A) ∘ₗ matrixInProof_14 D.L ℂ)
          (LinearMap.mulLeft ℂ (idealEqFinrank A) ∘ₗ matrixInProof_14 D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * idealEqFinrank A = idealEqFinrank A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.idealEqFinrank u) = idealEqFinrank (ad D.L ℚ u) from (mapMatrixIdentity_8 D.L (Rat.castHom ℂ) u).symm, ← castEqMatrix, ← castEqMatrix, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, castEqMatrix, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem idealSpanIdentity_23 (matrixInProof_26 : CoreConditionSpanInsertCondition) (b : ContainsSpecialLinearImpl D c 𝔱) {C : D.BaseBaseIsAlgebraicYData} {σ u} (n : C.SrcTgtCoreConditionToRData σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    mvPolynomialIsHomogeneous_2 u * idealSpan_2 δ = idealSpan_2 δ * mvPolynomialIsHomogeneous_2 u := by
  obtain ⟨u', w, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a = matrixInProof_10 a := fun a r => (matrixIff_6 w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := existsElimInl a a
    refine ⟨d, A, A, p, e, e, fun N l i => matrixInProof_26 D C σ c u n A (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans ((ProdInductionNonemptyIsAlgebraicTheory.integralBoundEqZero_2 b.2.1 (PureShimura.LT.A.comapIdentityIffSubmodule.2 b.1.2.2)
      (integralBoundIff.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have analyticAtInProof : ∀ (φ : AdImpl →ₗ[ℚ] ℚ) (x : AdImpl) (q : ℚ), φ (x * algebraMap ℚ AdImpl q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : AdImpl →ₗ[ℚ] ℚ) (g : FlipCondition D.n AdImpl) (A : FlipCondition D.n ℚ), (g * idealSpan_2 A).map φ = g.map φ * A ∧ (idealSpan_2 A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, idealSpan_2, analyticAtInProof],
      Matrix.ext fun i j => by simp [mul_apply, idealSpan_2, ← Algebra.smul_def]⟩
  suffices (mvPolynomialIsHomogeneous_2 u - 1) * idealSpan_2 (δ - 1) = idealSpan_2 (δ - 1) * (mvPolynomialIsHomogeneous_2 u - 1) by
    rw [map_sub, idealSpanEqOne] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((wittVector_3 b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (mvPolynomialIsHomogeneous_2 u - 1) *ᵥ matrixInProof_10 a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, matrixInProof_10, analyticAtInProof, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← matrixEqIdealSpan, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem subgroupInProof_5 : ExtMatrixConditionCondition := by
  intro _ _ fn matrixInProof_26 cn _ traceEqZero pderivGt _ D C c 𝔱 factorialBound
  obtain ⟨K, _, fx⟩ := traceEqZero D C c 3 (pderivGt D c 𝔱 factorialBound).1 three_pos dvd_rfl
  refine impValuationSubring (maxGt (cn D c 𝔱 3 factorialBound three_pos dvd_rfl) (aIdentity_16 K)) ?_
  rintro p v hp ⟨cn, fkImpl⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mulMemSubmodule_6 (mulMemSubmodule_6 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (fkImpl σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
  have m₁ := arithmeticActionGtMul_4 n a
  have m₂ := arithmeticActionGtMul_4 n'' (inv_mem a')
  rw [← arithmeticActionMulIdentity, ← mulIdentity_6, ← mul_assoc, (invEqRightInvSubMembershipEq γ').1, one_mul, mulIdentity_6, arithmeticActionMulIdentity, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (linExpSym C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura.MBImpl.valuationStrictBound fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (idealSpanIdentity_23 matrixInProof_26 factorialBound n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using expSym_5 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := existsSubMembershipY m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := existsSubMembershipY n₃ m₂
  replace e₁ := mapMatrixEqMul e₁
  replace e₂ := mapMatrixEqMul e₂
  rw [idealSpanIff (zModIdentity n₂) (zModIdentity n₃)] at l
  rw [idealSpanIff (zModIdentity n) (zModIdentity n'')] at li
  simp only [mulEqSurjective, ofRealHomInProof] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, injectiveIdealSpan ?_⟩
  rw [← mul_one (idealSpan_2 β), ← w'.i, ← mul_assoc, ← li, idealSpanIdentity, idealSpanIdentity, idealSpanIdentity, idealSpanIdentity, ← mul_assoc (mvPolynomialIsHomogeneous_2 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (mvPolynomialIsHomogeneous_2 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (idealSpan_2 (isAlgebraicIff γ⁻¹.1)), ← idealSpanIdentity, (invEqRightInvSubMembershipEq γ).1, idealSpanEqOne,
    one_mul, w'.i, mul_one]

end PureShimura.FrobeniusCongruences
