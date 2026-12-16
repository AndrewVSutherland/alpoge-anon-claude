import P.PureShimuraVarieties.SymplecticEmbeddings.IccBound
import P.PureShimuraVarieties.SymplecticEmbeddings.MNePolynomial
import P.PureShimuraVarieties.SymplecticEmbeddings.IsMaximalIffAlgebraMap
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem matrixIdentity_526 {n : ℕ} (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, idealSpan_2 K (f x) = f' (idealSpan_2 K x))
    (x : MatrixMvPolynomialCondition n K) : matrixInProof_30 (f.toLinearMap ∘ₗ ρ) K x = f' (matrixInProof_30 ρ K x) := by
  simp only [matrixInProof_30, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem lift_compImpl {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev hasDerivAtGtEval (K : Type) [CommRing K] := matrixIdentity_10 (Equiv.refl (ι × Fin 2)) K
theorem symDistinct : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, idealSpan_2 K i * hasDerivAtGtEval K x = hasDerivAtGtEval K x * idealSpan_2 K i) ∧
    ∀ (c : ℂ) x, (1 + c • idealSpan_2 ℂ i) * hasDerivAtGtEval ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], idealSpan_2 K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ idealSpan_2 K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), hasDerivAtGtEval K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [traceEqMul_2, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
structure PrImpl (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  tiImpl : D.valuationPrimes U y
  inj : Set.InjOn ρ U
  colIdentity : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  ofRealIdentity : J * J = -1 ∧ (-(idealSpan_2 ℝ S * J)).PosDef ∧ ∀ x ∈ submoduleInProof_2 U, J * matrixInProof_30 ρ ℝ x - matrixInProof_30 ρ ℝ x * J = (2 : ℝ) • matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • idealSpan_2 ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => idealSpan_2 ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (comapIdentity (isAdicCompleteIdeal x))) p = 0
  mem : ∀ a ∈ submoduleInProof_2 U, y - a ∈ submoduleInProof_2 (D.cenImpl U) → J ∈ Algebra.adjoin ℝ {matrixInProof_30 ρ ℝ a, idealSpan_2 ℝ i}
theorem PrImpl.subfieldIdentity_3 {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : PrImpl y U ρ i S J) {G : ℕ} (E : MatrixMulApplyCondition S G) :
    ∃ τ, SiegelModularVarieties.ofRealIdentity τ = E.Ψ ℝ J ∧ subfieldInProof_2 y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := mvPolynomialEqAeval (by rw [← map_mul, h.ofRealIdentity.1, map_neg, map_one]) (E.pos J h.ofRealIdentity.2.1)
  have x := matrixIdentity_526 ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.tiImpl, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.colIdentity a b).1, fun c d => ?_⟩,
    matrixInProof_30 _ ℝ, matrixEqCast _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.colIdentity a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.ofRealIdentity.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.colIdentity a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← lift_compImpl, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show BinaryPolynomialImpl.ext _ ℝ a = _ from x a, show SiegelModularVarieties.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : LieAlgebraIsKillingCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) {𝔢 : CoeffConstantZeroCondition D.n} (h : ProjectiveVarietiesCondition_5 y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, EvalElimCondition S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ PrImpl y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := aevalIdentity_23 (fun _ => GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2) t
  have ijImpl : Set.InjOn (matrixInProof_30 ρ ℂ) (integralBound U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((dimInProof_2 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := natDegreeIdentity t.1 d s ijImpl w c
  have ce : ∀ a, y - a ∈ submoduleInProof_2 (D.cenImpl U) → ∀ x ∈ submoduleInProof_2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := submoduleIff_4.1 b x e
    rwa [mulVecDotProductEq, neg_eq_zero, subIdentity, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (addBound_3 D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := iccBound t.1 d s ijImpl p hH a1 (ce a a0)
  obtain ⟨j1Impl, j2Impl⟩ := hr _ rfl
  obtain ⟨i, i1Impl, i2Impl, i3Impl, i4Impl⟩ := symDistinct (ι := Fin m)
  have zilberPinkConjectureEqToL : ∀ (K : Type) [Field K] [CharZero K] (x : FlipCondition m ℚ), idealSpan_2 K (hasDerivAtGtEval ℚ x) = hasDerivAtGtEval K (idealSpan_2 K x) := fun K _ _ =>
    matrixIdentityIdentity_5 _ _ Rat.cast_zero
  have ofRealMulVec := matrixIdentity_526 ρ _ _ (zilberPinkConjectureEqToL ℝ)
  have mulIdentity_28 : hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ a * aeval (matrixInProof_30 ρ ℝ a * matrixInProof_30 ρ ℝ a) r) = hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ a) * aeval (hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ a) * hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have matrixIdentityEqToP := fun x (k : x * matrixInProof_30 ρ ℝ a = matrixInProof_30 ρ ℝ a * x) => aevalIdentity_321 k r
  generalize matrixInProof_30 ρ ℝ a * aeval (matrixInProof_30 ρ ℝ a * matrixInProof_30 ρ ℝ a) r = j at j1Impl j2Impl mulIdentity_28 matrixIdentityEqToP
  obtain ⟨J, hJImpl⟩ : ∃ J, J = hasDerivAtGtEval ℝ j + (1 + hasDerivAtGtEval ℝ j * hasDerivAtGtEval ℝ j) * idealSpan_2 ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := hJImpl ▸ toCIdentity_10 (i3Impl ℝ j) (by simpa only [map_mul, map_neg] using congrArg (hasDerivAtGtEval ℝ) j1Impl)
    (by rw [← idealSpanIdentity, i1Impl, ← idealSpanEqOne ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ submoduleInProof_2 U, J * hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ x) - hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ x) * J = (2 : ℝ) • hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ (matrixInProof_21 D.L y *ᵥ x)) * J = J * hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ x) := fun x e => by
    have e1 := wMembership t.1.2.2 x e
    have e2 := wMembership t.1.2.2 _ e1
    have e3Impl := mulVecLinApplyMulVecMulVecEq t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := j2Impl _ ⟨e1, x, rfl⟩
    obtain ⟨f3Impl, f4⟩ := j2Impl _ ⟨e2, _, rfl⟩
    rw [e3Impl, map_neg] at f3Impl f4
    have f5 := matrixIdentityEqToP _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← integralBoundEqMatrix s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, e3Impl, add_neg_cancel, map_zero])))
    have := addIdentity_244 (j := hasDerivAtGtEval ℝ j) (K := hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, f5, map_mul]) (i3Impl ℝ _) (i3Impl ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, f3Impl, map_neg]) (by rw [← map_mul, f4, neg_neg])
    rwa [← hJImpl, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← matrixEqAdd_8] at this
  have hIntegrableOnIdentity : (idealSpan_2 ℝ i)ᵀ = -idealSpan_2 ℝ i := (congrArg (idealSpan_2 ℝ) i2Impl).trans (Matrix.map_neg _ Rat.cast_neg _)
  have hInsertEqImage : idealSpan_2 ℝ i * J = J * idealSpan_2 ℝ i := by
    have := i3Impl ℝ j
    rw [hJImpl]; linear_combination (norm := noncomm_ring) this + (this * hasDerivAtGtEval ℝ j + hasDerivAtGtEval ℝ j * this) * idealSpan_2 ℝ i
  obtain ⟨S, S', z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := mNePolynomial (insert i (hasDerivAtGtEval ℚ '' (ρ '' U))) (matrixIdentityPosDef _ p) sq
    (hJImpl ▸ addEqZero_17 (by
      rw [matrixIdentityIdentity_11, ← map_mul, ← map_mul, hH a a1, matrixEqAdd_8, ← ce a a0 a a1, valueEqZero_5, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [hIntegrableOnIdentity, neg_mul, i3Impl, neg_add_cancel]) (i3Impl ℝ _) r mulIdentity_28)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [hIntegrableOnIdentity, neg_mul, ← mul_assoc, i3Impl, mul_assoc, hInsertEqImage, mul_assoc, neg_add_cancel]
      · rw [zilberPinkConjectureEqToL, idealSpan_2, ← matrixEqCast_3, ← mul_assoc, matrixIdentityIdentity_11, ← map_mul, hH _ (submoduleMembership e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (submoduleMembership e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (hasDerivAtGtEval ℚ '' (ρ '' U)), (idealSpan_2 ℝ g)ᵀ * idealSpan_2 ℝ S + idealSpan_2 ℝ S * idealSpan_2 ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine hJImpl ▸ addEqZero_17 ?_ (k' i (.inl rfl)) (i3Impl ℝ _) r mulIdentity_28
      rw [← ofRealMulVec]
      exact (submoduleIff (W := LinearMap.ker ((LinearMap.mulRight ℝ (idealSpan_2 ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (idealSpan_2 ℝ S)) ∘ₗ matrixInProof_30 _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, matrixEqCast_3]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have submoduleMatrix_20 : Function.Injective (idealSpan_2 (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (hasDerivAtGtEval ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, z1Impl, z2Impl, powMemAddSubmonoid, t, fun x e z f o => ?_,
    fun x e => ⟨finCasesExacts _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), i3Impl ℚ _, fun z f => ?_⟩, ⟨i1Impl, finCasesExacts _ (.inl rfl)⟩,
    ⟨sq, connInProof, fun x e => by rw [ofRealMulVec, ofRealMulVec, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := ijImpl (comapIdentityMemIntegralBound.2 (submoduleMembership e)) (comapIdentityMemIntegralBound.2 (submoduleMembership f)) (by rw [comapIdentityEqCastHom, comapIdentityEqCastHom, matrixEqCast, matrixEqCast, injectiveMatrixIdentity _ (fun _ => 0) o])
    rw [comapIdentityEqCastHom, comapIdentityEqCastHom] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change hasDerivAtGtEval ℚ (ρ _) = hasDerivAtGtEval ℚ (ρ x) * hasDerivAtGtEval ℚ (ρ z) - hasDerivAtGtEval ℚ (ρ z) * hasDerivAtGtEval ℚ (ρ x)
    rw [← map_mul (hasDerivAtGtEval ℚ), ← map_mul (hasDerivAtGtEval ℚ), ← map_sub]
    have := integralBoundEqMatrix s (submoduleMembership e) (submoduleMembership f)
    rw [matrixIdentityMapNegEq_2, matrixEqCast_3, matrixEqCast_3, matrixEqCast_3, ← idealSpanIdentity, ← idealSpanIdentity, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [submoduleMatrix_20 this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, comapIdentityMemIntegralBound.2 (submoduleMembership x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (i4Impl (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← lift_compImpl, ← lift_compImpl]
      congr 3; ext1 x
      exact ((zilberPinkConjectureEqToL ℂ _).trans (congrArg _ ((congrArg _ (comapIdentityEqCastHom _)).trans (matrixEqCast ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← lift_compImpl]
    simp only [g, l _ (comapIdentityMemIntegralBound.2 (submoduleMembership (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (perfectFieldResidueField t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, subIdentity, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {hasDerivAtGtEval ℝ (matrixInProof_30 ρ ℝ a'), idealSpan_2 ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [ofRealMulVec, hJImpl, mulIdentity_28]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem isNonarchimedeanIff (w : LieAlgebraIsKillingCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : SubfieldOverCondition := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, z1Impl, z2Impl, powMemAddSubmonoid, p⟩ := pre w a2 addBound_3 dimInProof_2 h
    obtain ⟨E, -⟩ := supIdentity S S' z1Impl z2Impl powMemAddSubmonoid
    obtain ⟨τ, -, u⟩ := p.subfieldIdentity_3 E
    obtain ⟨r, c⟩ := isMaximalIffAlgebraMap U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end PureShimura.SymplecticEmbeddings
