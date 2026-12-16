import P.MixedShimuraVarieties.MixedSiegelBounds.RecThreePos
import P.MixedShimuraVarieties.MixedSiegelBounds.SubmoduleSpanCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.AckBound

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.OfNotNotOfModuleFiniteTheory
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.NumberFieldFinrankCondition_4
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2 isHomogeneousIdentity ClosedConditionDimCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 NotInPrimeSubalgebraCondition submoduleInProof_3 MvPolynomialAevalCondition LieTCondition SubValuationSubringCondition DimFinrankCondition numberFieldHeight IsAlgebraicValuationCondition mvPolynomialInProof_7 mulDivMulLeftEq simpAllOneNeZero subNeIffGt valueNonneg_2 logIdentity_2 adjoinIffMvPolynomial numberFieldIntermediateField)
open MixedSiegelBounds (NumberFieldFinrankCondition_4 MatrixAttributeFromColsData ZModTailDistSigData)
open MixedSiegelBounds.P (prodMemF matrixLeT sumLeCardNsmulNsmulEqMul heightLogHeight_6 subgroupEquivIdentity_2)
open SiegelOptimalBounds (E Le integralBoundEqMin)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : SubmoduleFinAttributeCandData g} (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (C : B.D.BaseBaseIsAlgebraicYData) (C' : B.E.BaseBaseIsAlgebraicYData)

structure ArithmeticAbelianHeightsDualData (U c c1 commuteInProof_2 : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  factorialBound : SiegelOptimalBounds.ContainsSpecialLinearImpl U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log commuteInProof_2 ≤ U ∧ 0 < commuteInProof_2 ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : snocLast, (∀ k : snocLast, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ intermediateFieldAlgebraicNumbers_2 𝒟 C C' K
  ar : NumberFieldFinrankCondition_4 (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (intermediateFieldIdentity 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) (aevalIdentity_2 M 𝔲) V q →
    q' ∈ V ∧ SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ (C.θ M))) (aevalIdentity_2 M 𝔲 q') = SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ (C.θ M))) (aevalIdentity_2 M 𝔲 q) ∧ ¬ ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) (aevalIdentity_2 M 𝔲) V q'
  li : ∀ p ∈ OptimalSubvarieties.detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) p, OptimalSubvarieties.ThetaGaloisOrbits.matrixInProof_2 M 𝔲 T ∧ ∀ (k : snocLast) [NumberField k], mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ (numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T))).ncard ≤ U
  idealMembership : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', MvPolynomialAevalCondition M T k y → MvPolynomialAevalCondition M T' k y' →
    (submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c1) ∨ LieTCondition 𝔲 (A ^ c1) T T') ∧
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧
      (T' ∉ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T) ∨ DimFinrankCondition M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ SubValuationSubringCondition 𝔲 (E 170 R') T')
  expIdentity_23 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : snocLast) [NumberField k] ξ, SubalgebraNumberFieldCondition_2 C y k ξ → C.subalgebraInProof k y' → PureShimura.H.MatrixDerivationCondition B.D y (A ^ c) ∨
    submoduleInProof_3 k (fun O => PureShimura.H.notInPrime C y O ∨ (NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y')) O ∧ y' ∉ PureShimura.fixedFieldMemIcc (B.D.subMembership 3) {y})) (ht ξ / A + A ^ c)
  addBound_54 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : snocLast) [NumberField k₀] [NumberField k], C'.subalgebraInProof k₀ y → k₀ ≤ k → C'.subalgebraInProof k y' →
    mulIdentity B.E (A ^ c) y y' ∨ submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (C'.θ 3 y)) (rtImpl (C'.θ 3 y'))) (logDiscr_2 k₀ / A + (A + finrank ℚ k) ^ c)
  hyperfilterInProof_2 : ∀ y (k : snocLast) [NumberField k] ξ (t : ℝ), SubalgebraNumberFieldCondition_2 C y k ξ → submoduleInProof_3 k (PureShimura.H.notInPrime C y) t → ht ξ ≤ c * (logDiscr_2 k + t + (finrank ℚ k : ℝ) ^ 2)
  subMembershipBound : ∀ y ∈ B.D.X, ∀ (k : snocLast) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = rtImpl (C.θ M y) i) → (∃ ξ, SubalgebraNumberFieldCondition_2 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (commuteInProof_2 : ℂ) = 1 → NotInPrimeSubalgebraCondition (rtImpl (C.θ M y)) (rtImpl (C.θ M y')) O → NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y')) O ∧
        (¬ PureShimura.H.notInPrime C y O → y' ∈ PureShimura.fixedFieldMemIcc (B.D.subMembership 3) {y} → y' ∈ PureShimura.fixedFieldMemIcc (B.D.subMembership M) {y})
  cutHsPolynomialIdentity : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ (C.θ M))) (aevalIdentity_2 M 𝔲 p) = k ∧ LieTCondition 𝔲 N s.1 p.1 ∧ mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s)) →
    (∀ p ∈ T, ∀ q ∈ T, IdealIndRenameBindData ((intermediateFieldIdentity 𝒟.θ (C.θ M)) p) ((intermediateFieldIdentity 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) (aevalIdentity_2 M 𝔲) V p
  hb : ∀ x ∈ V, ¬ ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) (aevalIdentity_2 M 𝔲) V x → ∀ (k k₁ : snocLast) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = rtImpl (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → mvPolynomialInProof_7 M ∈ k →
      (∀ i, rtImpl (𝒟.θ x.1) i ∈ k) → MvPolynomialAevalCondition M x.1 k₁ y → OptimalSubvarieties.ThetaGaloisOrbits.matrixInProof_2 M 𝔲 x.1 → submoduleInProof_3 k (DimFinrankCondition M 𝔲 x.1) t →
        ht y ≤ U * (logDiscr_2 k + t + finrank ℚ k + (ht α' + ht ω))

theorem subMembership {U c β : ℕ} (containsSpecialLinear_16 : SiegelOptimalBounds.ContainsSpecialLinearImpl U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_⟩ <;>
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem addEqOne_16 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) {k : snocLast} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : prodMemF (x * y) ≤ prodMemF x + prodMemF y := by
  have e := subgroupEquivIdentity_2 h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show prodMemF (x * y) = _ from e, show prodMemF x = _ from subgroupEquivIdentity_2 h0 k ⟨x, a⟩, show prodMemF y = _ from subgroupEquivIdentity_2 h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem logDiscrNonneg_4 (k : snocLast) [NumberField k] : 0 ≤ logDiscr_2 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] SiegelOptimalBounds.E in
theorem sMemEval (a : SubmoduleFrameSubalgebraEmbGraphData) {U c c1 commuteInProof_2 μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : ArithmeticAbelianHeightsDualData 𝒟 C C' U c c1 commuteInProof_2 α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : NumberFieldFinrankCondition_4 α d H) (A2 : NumberFieldFinrankCondition_4 (Sum.elim α (rtImpl ((intermediateFieldIdentity 𝒟.θ (C.θ M)) p))) d t) (matrixCons : ¬ ClosedConditionDimCondition (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) (aevalIdentity_2 M 𝔲) V p) :
    NumberFieldFinrankCondition_4 (Sum.elim α (rtImpl ((intermediateFieldIdentity 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) σ p p' ∧ (SubValuationSubringCondition 𝔲 (E 170 (E 1 U)) p'.1 ∨ PureShimura.H.MatrixDerivationCondition B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨containsSpecialLinear_16, ⟨l1, cUImpl, hUBound, hLNonneg, logDetGt, q5⟩, ⟨K, subalgebraInProof_15, submoduleZMod_8, F⟩, hMetricContinuousIff, ne, cf, li, idealMembership, expIdentity_23, addBound_54, hyperfilterInProof_2, subMembershipBound, cutHsPolynomialIdentity, hb⟩ := J
  have A := SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff a.G.f.coeffX_5
  have h0 := a.h0
  obtain ⟨q0, q6, q1Impl, q2Impl, q3Impl⟩ := subMembership containsSpecialLinear_16 cUImpl rfl
  have bQ := containsSpecialLinear_16.E 1
  generalize E 1 U = Q at *
  have U1Impl : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) containsSpecialLinear_16)
  obtain ⟨β, hβ, q0, q6, q1Impl⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast q6, by exact_mod_cast q1Impl⟩
  have B2Impl : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have A0Impl : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [B2Impl]
  have hIdealMembershipIdentity := idealMembership _ A0Impl Q (by omega) q0
  have lL := Real.log_natCast_nonneg commuteInProof_2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have submoduleInProof_24 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at q1Impl
  refine or_iff_not_imp_right.2 fun hGt_20 => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, subgroupInProof, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have inlInProof : x ∈ B.X r := ⟨subgroupInProof.1, ex ▸ pm.2⟩
  have ratFuncEqTop : ∀ {κ : Type} (v : κ → ℂ), IdealIndRenameBindData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have idealMvPolynomial_4 : IdealIndRenameBindData ((intermediateFieldIdentity 𝒟.θ (C.θ M)) p) ((intermediateFieldIdentity 𝒟.θ (C.θ M)) x) := neIffMulNeZeroIff ((𝒟.sep _ pm.1 _ subgroupInProof.1).2 (OptimalSubvarieties.xMembership _ subgroupInProof)) (ex ▸ ratFuncEqTop _)
  obtain ⟨IsCMConditionUniformBoundsCondition, -, ballInProof⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, inlInProof, idealMvPolynomial_4⟩ hp matrixCons
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have hRec : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) σ x x' →
      ¬ SubValuationSubringCondition 𝔲 (E 170 Q) x'.1 ∧ ¬ PureShimura.H.MatrixDerivationCondition B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s cjImpl => not_or.1 fun u =>
    hGt_20 ⟨σ, x', fun i => s (some i), ⟨pm, cjImpl.2.1, simpAllOneNeZero (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [subNeIffGt cjImpl, mulDivMulLeftEq idealMvPolynomial_4]; ext i; simp [rtImpl])⟩, u.imp_right fun ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ => ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow.trans q6⟩⟩
  obtain ⟨subringInProof_24, evalEqOne⟩ := hRec (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨inlInProof, inlInProof, ratFuncEqTop _⟩
  clear hGt_20
  obtain ⟨dg, -, -⟩ := matrixLeT h0 A2
  obtain ⟨-, Ha, H0⟩ := matrixLeT h0 A1
  obtain ⟨hFinrankEqDiscr, hWithReducible_12, -⟩ := matrixLeT h0 hMetricContinuousIff
  rw [← mulDivMulLeftEq idealMvPolynomial_4] at dg ⊢
  have hAddEqBy_73 : ∀ o, prodMemF (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(hWithReducible_12 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (rtImpl ((intermediateFieldIdentity 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : snocLast) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, derivationMvPolynomial⟩ : ∃ (k : snocLast) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := hFinrankEqDiscr.elim dg
    have hOneIdentity_16 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, numberFieldIntermediateField ⊥ fun i => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k₀ (hOneIdentity_16 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hOneIdentity_16)))).trans d0⟩
  have aIdentity_10 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → IsAlgebraicValuationCondition O σ → ∀ a ∈ (⊥ : snocLast), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjoinIffMvPolynomial ⊥ ξ i
  replace subalgebraInProof_15 := subalgebraInProof_15 k (mk (.inl none))
  obtain ⟨m1, prodEqMul⟩ := F.zModIff a inlInProof subalgebraInProof_15 fun i => mk (.inr i)
  obtain ⟨isAlgebraicInProof_151, natAddEqOne⟩ := hn k (subalgebraInProof_15 F.z) m1
  replace isAlgebraicInProof_151 : ∀ i, IsAlgebraic ℚ (etaleLam 𝒟 C C' x i) := Sum.rec isAlgebraicInProof_151 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, prodEqMul i⟩ : k))
  obtain ⟨k₁, _, hSnocLastNumberField_2, hHMembership, natAddEqOne, hSnocLastNumberField⟩ : ∃ (k₁ : snocLast) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, etaleLam 𝒟 C C' x i ∈ k₁) ∧
      (numberFieldHeight k (etaleLam 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := numberFieldIntermediateField k isAlgebraicInProof_151
    have u : (numberFieldHeight k (etaleLam 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (prodEqMul i)).trans (s' _ (prodEqMul i)).symm))
      (OptimalSubvarieties.ThetaGaloisOrbits.ncardLeFinrank k _ fun i => adjoinIffMvPolynomial k (etaleLam 𝒟 C C' x) (Sum.inl i)).1).trans natAddEqOne
    exact ⟨_, this, le_sup_left, adjoinIffMvPolynomial k _, u, OptimalSubvarieties.ThetaGaloisOrbits.valuationIffTotalDegree A k isAlgebraicInProof_151 u⟩
  obtain ⟨y, pts⟩ : ∃ y, MvPolynomialAevalCondition M x.1 k₁ y := ⟨_, (F.pts inlInProof (subalgebraInProof_15.trans hSnocLastNumberField_2) hHMembership).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = rtImpl (C.θ M x.2) i := ⟨fun i => ⟨_, prodEqMul (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, primrecGtEncode, e4⟩, lv⟩ := subMembershipBound _ inlInProof.2 k ω (subalgebraInProof_15 F.powMemAddSubmonoid) (subalgebraInProof_15 F.wittVectorLow) hω
  obtain ⟨integerInProof_28, hInl⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ncardLeFinrank ⊥ k mk
  obtain ⟨𝒮, hMem_30, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = numberFieldHeight ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨integerInProof_28.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ integerInProof_28.diff]; exact (Set.ncard_le_ncard Set.diff_subset integerInProof_28).trans hInl⟩
  have naturalInProof_38 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, SubDegCondition, countInProof⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := OptimalSubvarieties.ThetaGaloisOrbits.oneLeLam_3 𝒮 (fun i finiteIndexInProof => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (rtImpl ((intermediateFieldIdentity 𝒟.θ (C.θ M)) x')) = finiteIndexInProof ∧
      LieTCondition 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ mulIdentity B.E (((β * 2 ^ i) ^ 2) ^ c) (B.filterInProof_4 x') (B.filterInProof_4 x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have logLeSubmodule : 2 ≤ β * 2 ^ i := B2Impl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine mvPolynomialLeFinrank logLeSubmodule (fun f => cutHsPolynomialIdentity x inlInProof (SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ (C.θ M))) (aevalIdentity_2 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans logLeSubmodule)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, cjImpl⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' cjImpl IsCMConditionUniformBoundsCondition ballInProof
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (SubDegCondition.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have y0Impl := valueNonneg_2 y
  have z0 := valueNonneg_2 z
  have mulMemToSubmodule := logDiscrNonneg_4 k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + logDiscr_2 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w1Impl w2Impl submoduleExpSym => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w1Impl (sq_nonneg _)) ((aevalEqPolynomial_2 B2Impl countInProof u v).2.2.2 s w2Impl submoduleExpSym)
  have aMemIntermediateField_2 := fun i u c' v w w1Impl => le i u c' v w 0 w1Impl le_rfl (sq_nonneg _)
  simp only [add_zero] at aMemIntermediateField_2
  obtain ⟨lamIdentity, hl⟩ : ∃ lamIdentity, lamIdentity = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.logDiscrLeLog a.G.f.coeffX_5 ⊥ 1 one_pos aIdentity_10 _ ξ k 𝒮
    (fun t => lamIdentity + U ^ 3 * ((ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log commuteInProof_2 + Y))) hk hMem_30 fun finiteIndexInProof h' k' _ kkImpl transApply => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := hMem_30.le h'
      obtain ⟨j1Impl, j2Impl⟩ := hj fun i => σ₀ (ξ i)
      show submoduleInProof_3 k' _ (lamIdentity + U ^ 3 * ((ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log commuteInProof_2 + Y)))
      generalize j _ = i at j1Impl j2Impl ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (OptimalSubvarieties.ThetaGaloisOrbits.submoduleEqAdd_4 a.wt h0 k' (kkImpl (mk (.inl o))) (transApply (.inl o)) ho (hAddEqBy_73 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (OptimalSubvarieties.ThetaGaloisOrbits.submoduleGtLog A a.wt ⊥ k k' hk one_pos aIdentity_10 isAlgebraicInProof_151 natAddEqOne s0 kkImpl transApply
        (t := (ht y + ht z + logDiscr_2 k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log commuteInProof_2 + Y)) (by positivity) fun σ s3Impl s2 k₃ _ hAbsLeIdentity_2 maxLeMaxRightMap modelInProof => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have s4Impl : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := submoduleZMod_8 σ (s4Impl none)
      obtain ⟨x', cjImpl, e⟩ := F.cjImpl a s1 inlInProof
      have e' : Sum.elim a' (rtImpl ((intermediateFieldIdentity 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (subNeIffGt cjImpl) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.pts inlInProof (subalgebraInProof_15.trans hAbsLeIdentity_2) maxLeMaxRightMap
      obtain ⟨p2, r2⟩ := F.pts cjImpl.2.1 (subalgebraInProof_15.trans hAbsLeIdentity_2) (e ▸ modelInProof)
      have hy := (logIdentity_2 h0 fun i => (p1.2.2 i).trans (pts.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + logDiscr_2 k by linarith only [z0, mulMemToSubmodule])
      have hz := (logIdentity_2 h0 fun i => (r1.2 i).trans (primrecGtEncode.2 i).symm).trans_le (show ht z ≤ ht y + ht z + logDiscr_2 k by linarith only [y0Impl, mulMemToSubmodule])
      have A2 := (aevalEqPolynomial_2 B2Impl countInProof j1Impl l1).2.1.trans' B2Impl
      rw [← e]
      rcases j2Impl with rfl | instValuationSubringMax
      · by_cases o : x'.1 ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) x.1)
        · refine OptimalSubvarieties.ThetaGaloisOrbits.submoduleInProof_3.mono (submoduleLog a.wt hLNonneg ((expIdentity_23 _ A0Impl _ _ k₃ _ r1 r2.1).resolve_left evalEqOne) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.signIdentity inlInProof cjImpl.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ cjImpl.2.1.2 O v (valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [aMemIntermediateField_2 0 j1Impl _ le_rfl _ hz]
        · exact ((hIdealMembershipIdentity _ _ k₃ _ _ p1 p2).2.resolve_right (hRec _ _ s4Impl cjImpl).1).mono (fun O m => ⟨valuationSubringSymmApplyApply m .inl, .inl o⟩)
            (by linarith only [lL, aMemIntermediateField_2 0 j1Impl _ l1 _ hy])
      rcases (idealMembership _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, w1Impl, w⟩
      · exact w.mono (fun O m => valuationSubringSymmApplyApply m .inl) (by linarith only [lL, aMemIntermediateField_2 i j1Impl _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, f3Impl, f4⟩ := logDiscrIdentity σ hk (k₃ := k₃) (fun t u => (s3Impl t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (s4Impl o) (hAbsLeIdentity_2 (mk (.inl o)))) fun i => modelInProof (.inr (.inl i)))
      rcases addBound_54 _ A2 _ _ k₀ (k ⊔ k₀) ⟨filterMembership_2 cjImpl.2.1, inferInstance, s1 _ F.hEMembership_4 ▸ f3Impl _ (subalgebraInProof_15 F.hEMembership_4), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.subalgebraMatrixOfReal s1 cjImpl) (s, t)) (f3Impl _ (prodEqMul (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨filterMembership_2 inlInProof, inferInstance,
          le_sup_left (a := k) (subalgebraInProof_15 F.hEMembership_4), fun s t => le_sup_left (a := k) (prodEqMul (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (instValuationSubringMax ⟨x', ⟨σ, s4Impl, cjImpl⟩, e', ⟨𝔮, N₁, w1Impl.trans (aevalEqPolynomial_2 B2Impl countInProof j1Impl l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hAbsLeIdentity_2 f4)).1 v).mono (fun O m => symmApplyApplySurjective (valuationSubringSymmApplyApply m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i j1Impl _ le_rfl (logDiscr_2 k₀) _ (by linarith only [f1, y0Impl, z0]) (Nat.cast_nonneg _) f2])
  have le1Impl : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + logDiscr_2 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + logDiscr_2 k) / β + Y :=
    fun c' v u w => (aMemIntermediateField_2 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le B2Impl) (aevalEqPolynomial_2 B2Impl countInProof (Nat.zero_le _) v).2.1) le_rfl)
  have hValuePos_27 := two_pos.trans_le B2Impl
  have e2 := (hyperfilterInProof_2 _ k z _ primrecGtEncode (((expIdentity_23 _ A0Impl _ _ k z primrecGtEncode primrecGtEncode.1).resolve_left evalEqOne).mono (fun _ => .inl)
    (le1Impl _ le_rfl _ (by linarith only [y0Impl, mulMemToSubmodule])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUImpl) (by positivity))
  have e3Impl := hb x IsCMConditionUniformBoundsCondition ballInProof k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + logDiscr_2 k) / β + Y)) (by positivity) (subalgebraInProof_15 F.z) m1 pts nm
    (((a.wt k).2.2.2 k₁ _ _ U hSnocLastNumberField_2).2 hSnocLastNumberField (((hIdealMembershipIdentity _ _ k₁ y y pts pts).2.resolve_right subringInProof_24).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (le1Impl _ l1 _ (by linarith only [z0, mulMemToSubmodule]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (logIdentity_2 h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have hAddIdentity_87 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast q3Impl
  obtain ⟨e5, e6⟩ := ackBound (X := d + H + 2) y0Impl z0 mulMemToSubmodule U1Impl submoduleInProof_24 H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 naturalInProof_38)
    (le_trans (by exact_mod_cast derivationMvPolynomial) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) hUBound (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj q1Impl q2Impl hAddIdentity_87 e1 e2
    (e4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUImpl) (by positivity))) e3Impl
  have logLeSubmodule : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have submoduleZModIdentity : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at logLeSubmodule submoduleZModIdentity e5 e6 ⊢
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q := by linarith only [hAddIdentity_87, U1Impl]
  have hPowEqLeMulOfOneLeLeft_3 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [logLeSubmodule]) IsNoetherianRingIsAlgebraicCondition).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le IsNoetherianRingIsAlgebraicCondition (by linarith only [logLeSubmodule])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, n2Impl⟩ := OptimalSubvarieties.ThetaGaloisOrbits.matrixInProof_498 h0 𝒟.α (x := SiegelModularVarieties.F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => hHMembership (.inl (i, _))⟩
    (fun i => ((matrixLeT h0 ⟨k₁, inferInstance, y, le_rfl, pts.2.2, e5⟩).2.1 (i, _) :)) (y0Impl.trans e5) logDetGt
  have toNNRealSubmodule := heightLogHeight_6 h0 n1 n2Impl
  rw [OptimalSubvarieties.ThetaGaloisOrbits.degreeFinsuppEq 𝒟 (MixedSiegelBounds.P.invNeZeroDivEqInvMul n0)] at toNNRealSubmodule
  have powBoundInProof_3 := (matrixLeT h0 ⟨k, inferInstance, ω, le_rfl, hω, e6⟩).2.1
  have SubalgebraAddBoundMatrixIdentityData := y0Impl.trans e5
  have addLePow := mul_le_mul_of_nonneg_right hAddIdentity_87 SubalgebraAddBoundMatrixIdentityData
  have mulLePow_4 := le_mul_of_one_le_left SubalgebraAddBoundMatrixIdentityData IsNoetherianRingIsAlgebraicCondition
  obtain ⟨k₂, n₂, w, b1Impl, b2Impl, b3Impl⟩ := sumLeCardNsmulNsmulEqMul h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [submoduleZModIdentity, hPowEqLeMulOfOneLeLeft_3, mulLePow_4, SubalgebraAddBoundMatrixIdentityData])
    · exact (congrArg prodMemF (mul_div_mul_comm _ _ _ _)).trans_le ((addEqOne_16 h0 (m1 (i.1.1, i.2.1)) (prodEqMul (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (toNNRealSubmodule _) (powBoundInProof_3 (i.1.2, i.2.2))).trans (by linarith only [addLePow, SubalgebraAddBoundMatrixIdentityData])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, b1Impl, b2Impl, b3Impl.trans (MixedSiegelBounds.P.ackBound bQ logLeSubmodule (by linarith only [IsNoetherianRingIsAlgebraicCondition]))⟩
end MixedShimuraBounds.OfNotNotOfModuleFiniteTheory
