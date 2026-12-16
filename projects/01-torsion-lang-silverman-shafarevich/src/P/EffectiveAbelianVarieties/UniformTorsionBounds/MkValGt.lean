import P.EffectiveAbelianVarieties.UniformTorsionBounds.MulVecSingleOneOfReal
import P.EffectiveAbelianVarieties.UniformTorsionBounds.AlgebraicClosureToRatAlgHom
import P.EffectiveAbelianVarieties.UniformTorsionBounds.CoreNum
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.StarInj
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.TransposeMulTraceMulCycleTheory
open Matrix ChartsAndUniformization ThetaCharacteristics.K subgroupInProof_3 TorsionPoints.P.TransposeMulSingleOneDotProductTheory
open TorsionPoints (adjoinEqA mulIdentity_14 addIdentity_158)
open SiegelModularVarieties (idealMvPowerSeries_2 pNeEval matrixInProof_36 matrixInProof_17)
open AlgebraicNumberSetting (AlgebraicNumbers)
variable {h : ℕ} {W : SiegelModularVarieties.Pt h}

theorem subMemSubmodule_2 {e : AlgebraicNumbers →+* ℂ} {ε θ c} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e W c ε θ) {a b : ZmultiplesCarrier (Fin h)} (q : subIffIdeal 4 ε θ a = subIffIdeal 4 ε θ b) :
    a - b ∈ submoduleInProof_19 (Fin h) := by
  have v : ∀ a, ThetaCharacteristics.K.inlIdentity 4 W (existsEncArr a) = c • (e ∘ subIffIdeal 4 ε θ a) := fun a => by
    rw [← ComplexTori.T.RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity]
    funext i
    simp only [subIffIdeal, minpolyIdentity.polynomialMvPolynomial, ← minpolyIdentity.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.inj minpolyIdentity.sg (a := existsEncArr a) (a' := existsEncArr b) (c := 1) (by rw [one_smul, v, v, q])
  refine PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (existsEncArr b) (weierstrassPIdentity l), ← hl]
  ext <;> simp [existsEncArr]

theorem submoduleMembership_172 {N N' : ℕ} (d : N ∣ N') {a : ZmultiplesCarrier (Fin h)} (ha : N • a ∈ submoduleInProof_19 (Fin h)) : N' • a ∈ submoduleInProof_19 (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem elimBound_3 {e : AlgebraicNumbers →+* ℂ} {ε θ c} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e W c ε θ) (k : IntermediateField ℚ AlgebraicNumbers)
    (H : ∀ (s : AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) (N : ℕ), N ≠ 0 → ∃ U, ComplexTori.SubmoduleCondition_5 ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ submoduleInProof_19 (Fin h) → s ∘ subIffIdeal 4 ε θ a = subIffIdeal 4 ε θ (U a)) : TorsionPoints.Over (k.map e.toRatAlgHom) W := by
  refine ⟨minpolyIdentity.sg, fun σ hσ => ?_⟩
  choose! U hU using H (TorsionPoints.P.MeasureSubgroupEquivCondition.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := logLeLogHeight minpolyIdentity (σ := σ) (fun x => TorsionPoints.P.MeasureSubgroupEquivCondition.torsionPointsEq_2 e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (submoduleMembership_172 (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (submoduleMembership_172 (d N) ha)).2 b (submoduleMembership_172 (d N) hb)⟩⟩)
    fun N N' n' ddImpl a ha => subMemSubmodule_2 minpolyIdentity (((hU N (ne_zero_of_dvd_ne_zero n' ddImpl)).2 a ha).symm.trans ((hU N' n').2 a (submoduleMembership_172 ddImpl ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : SiegelModularVarieties.derivationInProof (1 : SiegelModularVarieties.submoduleAddSubmonoid h).1 = 1 := by
    ext i l
    simp [SiegelModularVarieties.derivationInProof, one_apply]
  rw [(SiegelModularVarieties.zmultiplesInProof h).1, o]
  exact ((SiegelModularVarieties.zmultiplesInProof h).2.2.1 W).1

def fderivEqZero (y : idealMvPowerSeries_2 h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem aIdentity_178 (a : V (Fin h)) : ∃ y, fderivEqZero y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [fderivEqZero]⟩
theorem mulVecDotProductGt_4 (W : SiegelModularVarieties.Pt h) (y : idealMvPowerSeries_2 h → ℝ) : mapsToIdentity W (fderivEqZero y) = matrixInProof_36 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [mapsToIdentity, fderivEqZero, matrixInProof_36, ThetaCharacteristics.K.ofRealIdentity, mulVec, dotProduct, one_apply, add_comm]
theorem symIdentity_53 (x y : idealMvPowerSeries_2 h → ℝ) : sym (fderivEqZero x) (fderivEqZero y) = x ⬝ᵥ adjoinEqA ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, fderivEqZero, J, dotProduct, mulVec, one_apply, add_comm]
theorem injectiveInProof_74 (s : W ∈ pNeEval h) : Function.Injective fun x : idealMvPowerSeries_2 h → ℝ => matrixInProof_36 W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := ComplexTori.T.aEqB_30 s ((mulVecDotProductGt_4 W x).trans (e.trans (mulVecDotProductGt_4 W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem fromRowsEqOne_2 : matrixInProof_36 W * (fromRows 1 0 : Matrix (idealMvPowerSeries_2 h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [matrixInProof_36, mul_apply, one_apply, apply_ite Complex.ofReal]

def valGt (b : SiegelModularVarieties.matrixSymplecticGroup h ℤ) : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h) := co.toLinearMap ∘ₗ (adjoinEqA ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem valGtIdentity (b : SiegelModularVarieties.matrixSymplecticGroup h ℤ) (y : idealMvPowerSeries_2 h → ℚ) : valGt b (co y) = co (adjoinEqA ℚ b *ᵥ y) := by simp [valGt]
def mkValGt : SiegelModularVarieties.matrixSymplecticGroup h ℤ →+ (ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h)) := .mk' valGt fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, valGtIdentity, valGtIdentity, valGtIdentity, addIdentity_158, add_mulVec, map_add]
theorem valGtMemSubmodule (b : SiegelModularVarieties.matrixSymplecticGroup h ℤ) : ∀ l ∈ submoduleInProof_19 (Fin h), valGt b l ∈ submoduleInProof_19 (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := iffSubmodule.1 m
  rw [valGtIdentity]
  exact iffSubmodule.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem valGtEqY (y : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h)) (hy : ∀ l ∈ submoduleInProof_19 (Fin h), y l ∈ submoduleInProof_19 (Fin h)) : ∃ a, valGt a = y := by
  choose m hm using fun k : idealMvPowerSeries_2 h => iffSubmodule.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (iffSubmodule.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : adjoinEqA ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [valGtIdentity, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem specIdentity_2 (s : W ∈ pNeEval h) {a : SiegelModularVarieties.matrixSymplecticGroup h ℤ} (l : MatrixCondition_7 W W (valGt a)) : adjoinEqA ℝ a * -SiegelModularVarieties.ofRealIdentity W = -SiegelModularVarieties.ofRealIdentity W * adjoinEqA ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact natDegreeNeEval s (matrixIdentity_225 s) (injectiveInProof_74 s) (N := N) (D := 1) fun x => by rw [one_smul, ← matrixIdentity_279, ← matrixIdentity_279, ← valGtIdentity, hN]

theorem matrixIdentity_466 (s : W ∈ pNeEval h) {b : SiegelModularVarieties.matrixSymplecticGroup h ℤ} (c : adjoinEqA ℝ b * -SiegelModularVarieties.ofRealIdentity W = -SiegelModularVarieties.ofRealIdentity W * adjoinEqA ℝ b) :
    (adjoinEqA ℝ b)ᵀ * matrixInProof_17 W * adjoinEqA ℝ b = matrixInProof_17 W * adjoinEqA ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← TorsionPoints.P.BinaryPolynomialSourceConditionSub.matrixEqFromBlocks s, Matrix.mul_assoc (-SiegelModularVarieties.ofRealIdentity W)ᵀ, ← mulIdentity_14, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    mulIdentity_14, mulIdentity_14, ← Matrix.mul_assoc (adjoinEqA ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem cardDistinct (s : W ∈ pNeEval h) {b : SiegelModularVarieties.matrixSymplecticGroup h ℤ} {N : SiegelModularVarieties.Pt h} {C : ℝ} (c : adjoinEqA ℝ b * -SiegelModularVarieties.ofRealIdentity W = -SiegelModularVarieties.ofRealIdentity W * adjoinEqA ℝ b)
    (hN : ∀ x : idealMvPowerSeries_2 h → ℝ, (matrixInProof_36 W *ᵥ fun i => ((adjoinEqA ℝ b *ᵥ x) i : ℂ)) = N *ᵥ matrixInProof_36 W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (adjoinEqA ℝ b *ᵥ x) ⬝ᵥ matrixInProof_17 W *ᵥ (adjoinEqA ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ matrixInProof_17 W *ᵥ x)) :
    (∀ a, mapsToIdentity W (existsEncArr (valGt b a)) = N *ᵥ mapsToIdentity W (existsEncArr a)) ∧ ∀ a a' v v', mapsToIdentity W a' = Complex.I • mapsToIdentity W a →
      mapsToIdentity W v = N *ᵥ mapsToIdentity W a → mapsToIdentity W v' = N *ᵥ mapsToIdentity W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 e3Impl => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [valGtIdentity, matrixIdentity_279, matrixIdentity_279]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := aIdentity_178 a
  obtain ⟨x', rfl⟩ := aIdentity_178 a'
  obtain ⟨w, rfl⟩ := aIdentity_178 v
  obtain ⟨w', rfl⟩ := aIdentity_178 v'
  rw [mulVecDotProductGt_4, mulVecDotProductGt_4] at e1 e2 e3Impl
  obtain rfl : x' = (-SiegelModularVarieties.ofRealIdentity W) *ᵥ x := injectiveInProof_74 s (e1.trans (by
    rw [← smul_mulVec, ← matrixIdentity_225 s, ← mulVec_mulVec]
    refine congrArg (matrixInProof_36 W *ᵥ ·) (funext fun i => ?_)
    generalize -SiegelModularVarieties.ofRealIdentity W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = adjoinEqA ℝ b *ᵥ x := injectiveInProof_74 s (e2.trans (hN x).symm)
  obtain rfl : w' = adjoinEqA ℝ b *ᵥ (-SiegelModularVarieties.ofRealIdentity W) *ᵥ x := injectiveInProof_74 s (e3Impl.trans (hN _).symm)
  have q : ∀ z, sym (fderivEqZero ((-SiegelModularVarieties.ofRealIdentity W) *ᵥ z)) (fderivEqZero z) = z ⬝ᵥ matrixInProof_17 W *ᵥ z := fun z => by
    rw [symIdentity_53, ← TorsionPoints.P.BinaryPolynomialSourceConditionSub.matrixEqFromBlocks s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end CanonicalHeights.P.TransposeMulTraceMulCycleTheory
