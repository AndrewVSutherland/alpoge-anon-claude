import P.SpecialClosureComplexity.AdicGaloisRepresentations.FactorialBoundFactorial
import P.SpecialClosureComplexity.AuxiliaryModularForms.KTor

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory B Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition SubalgebraNumberFieldCondition ModelSequenceOfBlowupsCondition_2)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open SpecialClosureComplexity.R (valuationLeOne_6 normLeHeight coeffLeCard integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94)
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open PureShimura.LT (linearMapCompLeft algebraMapIdentity_14 algebraMapMapMulVecEq)
open InvariantKernel (matrixInProof_8)
open scoped IntermediateField
section
variable {n m : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime]
theorem powEqU_2 {R : Type} [CommRing R] {g : FlipCondition n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem valueEqZero_205 {g : FlipCondition n ℚ_[l]} {a b} (h : submoduleInProof_23 L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, powEqU_2 e])
theorem mapRatCastMapEqZeroEq (κ : ℚ_[l] →+* ℂ) (a : MatrixMvPolynomialCondition n ℚ) : κ ∘ submoduleMatrixProjectiveVarieties a = linearMapCompLeft n a := funext fun _ => map_ratCast κ _
theorem iffMapEqZeroMapZero (κ : ℚ_[l] →+* ℂ) {a b : MatrixMvPolynomialCondition n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← algebraMapIdentity_2, ← AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mapMatrixIdentity_10]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem bMemIntegralBound {t : MatrixMvPolynomialCondition n ℚ} {b} (h : ad L ℂ (linearMapCompLeft n t) *ᵥ b = 0) : b ∈ integralBound (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  toCMemIntegralBound.2 fun φ => funext fun i => by
    simpa [algebraMapIdentity_14, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem integralBoundEqZero_6 {V W : CoeffConstantZeroCondition n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ integralBound V, ∀ b ∈ integralBound W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (integralBoundLeLinearMap (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (integralBoundMembership (W' := ⊥) h a u b v)
end
theorem logLePow_5 {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (b0Impl : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact addLePow_6 x p q
theorem logLePow_17 {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (powBoundInProof_41 x c)
theorem valuationEqOne_3 {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : Dt} {S : EvenAevalIdentityValuationData}
theorem idealMemAdjoin (inrEqPow : ValuationPrimesAevalIdentity) (commuteRefl : ValuationConditionLieCondition) {y U t B} (g : subgroupInProof_4 D y U t B) (m : CoreConditionGeneralPosition D (aevalIdentity_2 D U)) {A a b : MatrixMvPolynomialCondition D.n ℂ} (r : subringPadicAlgCl D (aevalIdentity_2 D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (linearMapCompLeft _ (zeroLocusGt t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := commuteRefl D U y g.evalInProof_2.1.1
  obtain ⟨z1Impl, z2Impl⟩ := inrEqPow D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (z2Impl a (z1Impl a p))
  rw [mulVec_add, mulVecDotProductEq, integralBoundEqZero_6 (fun a u b v => cenIff.1 v a u) s hs.1 _ (qParamIff (s2.ge g.fullEqSingle.1.1)), neg_zero, zero_add] at p'
  rw [addIdentity_2, add_mulVec, z1Impl b q s hs, zero_add]
  exact integralBoundEqZero_6 g.fullEqSingle.2.2 c (integralBoundIdentity.ge ⟨s2 ▸ hc, bMemIntegralBound p'⟩) b (bMemIntegralBound q')
theorem denDvdQ {U : CoeffConstantZeroCondition D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', zeroLocusGt b' = q • zeroLocusGt b ∧ zeroLocusGt b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - zeroLocusGt b) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) : D.MatrixSubmoduleCondition U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem factorialBoundCut (gen : SubfieldSubringCondition) (inrEqPow : ValuationPrimesAevalIdentity) (coeffIffRange : PrimeCanonicalHeightsCondition) (log : EncArrCondition) (fullCondition_65 : NumberFieldMatrixCondition) (commuteRefl : ValuationConditionLieCondition) (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) : CasesZeroCondition S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, factorialBound⟩ := x.prodEqZero.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, prodEqZero⟩ := x.prodEqZero.2.2.1 x.ar.1 D (topInProof_11 s) ⟨by_contra fun e => d.cut.existsMvPolynomialIdeal.1.1 (funext fun i => absurd i.pos e),
    d.cut.existsMvPolynomialIdeal.1.2⟩ r₀ r2
  obtain ⟨b, genIdentity⟩ := gen D
  obtain ⟨w⟩ := (pxImpl r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.evalInProof_2.1).1
  obtain ⟨g1, ⟨N, n1, n2Impl⟩, -⟩ := genIdentity y U t B g m
  have n0 := n2Impl.1
  obtain ⟨r, k₁, _, tendstoGtAtTop, mulMemToSubmodule, fkImpl, derivationMvPolynomial, h⟩ := prodEqZero y k η _ t ((B + 1) * N) (factorialBound y i.1 hy) i o g1 (denDvdQ (by positivity) (B + 1) (by simp) fun a =>
    (n2Impl.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [zeroLocusGt], h⟩) fun j => (g.fullEqSingle.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have hValuePos_3 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have x2Impl : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    powMulPowLePowLeft (le_of_eq_of_le (by push_cast; ring) (addLePow_6 (x2Impl p q) (valuationEqOne_3 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (powAddMulLeMul (x2Impl p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (powMulPowLePowLeft (valuationEqOne_3 (a := B + 2) (by simp only [X]; linarith)) b))
        (valuationEqOne_3 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := x2Impl 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, logLePow_5 x0 tendstoGtAtTop (by omega) (mulMemToSubmodule.trans h0) (logLePow_17 x0 _), inferInstance,
    fkImpl.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (fullCondition_65 k₁).2 q O σ p fun e => n ((derivationMvPolynomial q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn subringInProof_24 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (isNonarchimedeanFactorial R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ matrixIff_2.1 σ.2 a (l j)) (e ▸ hγ)
    ((expSymIff (by omega) hγ).1 cn) (coeffIffRange D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (iffMapEqZeroMapZero w.κ).1 (idealMemAdjoin inrEqPow commuteRefl g m ((subringInProof_24.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.evalInProof_2.1)
        ((iffMapEqZeroMapZero _).2 (valueEqZero_205 hA p)) ((iffMapEqZeroMapZero _).2 (valueEqZero_205 hA q)) (mapRatCastMapEqZeroEq w.κ (zeroLocusGt t) ▸ (iffMapEqZeroMapZero _).2 p') (mapRatCastMapEqZeroEq w.κ (zeroLocusGt t) ▸ (iffMapEqZeroMapZero _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨cLtP v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (x2Impl p p.cast_nonneg)) (by omega))⟩
end PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition
