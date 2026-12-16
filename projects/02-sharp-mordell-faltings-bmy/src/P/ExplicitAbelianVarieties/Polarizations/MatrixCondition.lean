import P.ExplicitAbelianVarieties.Polarizations.NumberFieldExpCondition3Mono
import P.ExplicitAbelianVarieties.Polarizations.ExpKerCondition
import P.ExplicitAbelianVarieties.Polarizations.NumberFieldDiscrDivisibility
import P.ExplicitAbelianVarieties.Polarizations.IsForm
import P.ExplicitAbelianVarieties.Polarizations.LeSupMemRangeSuccIffNe
import P.ExplicitAbelianVarieties.Polarizations.BoundedDegree

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties.AckCondition

section
open Matrix Module Height

theorem logHeightBound_5 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → IsSymmPosDefCondition W →
      NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → logHeight z.y ≤ ackCondition n := by
  unfold ackCondition
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.isOfFinOrderEqSum k₀ hM z.pNeEval hW
  obtain ⟨μ, μ₀, hμ⟩ := z.addSubgroupInProof_4
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => intermediateFieldNeZero_4 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [intermediateFieldEqExp hW, e, q, Pi.zero_apply, mul_zero])
  have infinitePlaceInProof := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeightLeCard (δ := FactorialCarrier (Fin h) 2) (ε := FactorialCarrier (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • intermediateFieldInProof_3 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinitePlaceInProof) (intermediateFieldNeZero_4 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := isOfFinOrderEqIntermediateField hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (FactorialCarrier (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem numberFieldMatrix : ∀ (g h k n : ℕ) (L : intermediateFieldInProof_5) [NumberField L]
    (z : MatrixRootIntermediateFieldData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      IsSymmPosDefCondition W →
    NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → NumberFieldExpCondition_3 (ackCondition_7 n) z.Ω := by
  have bound := logHeightBound_5
  unfold ackCondition_7
  generalize ackCondition = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.ltPowSelf (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def MatrixCondition_6 (β n S : ℕ) : Prop :=
  NumberFieldDimCondition_5 β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  MatrixAddSubgroupCondition Λ Ω ∧ NumberFieldExpCondition_3 S Ω ∧ BijectiveCondition (matrixInProof_84 Ω) j ∧ SubringMatrixAddSubgroupCondition j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem submoduleMvPolynomial_4 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : ComputableCondition_2 M C) (level : ∀ g,
    factorialInProof_6 g ∣ M g) {E : ℕ}
    (p : factorialRange_2 M C β ≤ E) : MatrixCondition_6 β n (towerConstFactorial β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [factorialRange_2, towerConstFactorial] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : BotLtDvdMulTheory.factorialInProof_4 (factorialInProof_21 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : BotLtDvdMulTheory.towerConstImpl D ≤ BotLtDvdMulTheory.towerConstImpl E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold BotLtDvdMulTheory.towerConstImpl
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : BotLtDvdMulTheory.towerConstImpl E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * topologicalKrullDimUnbotD A ≤ 32 * β := by omega
  have g₄ : 8 * topologicalKrullDimUnbotD A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrixNumberField β n K A σ U t u hb hA hK good x
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal factor.1
  refine ⟨Ω, j, factor, ?_, mapsToIdentity, ?_⟩
  · obtain ⟨M₀, h8Impl, θ⟩ := h (8 * topologicalKrullDimUnbotD A)
    obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := own _ (factorialInProof_21 β + m) M₀ h8Impl
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg metricStrictBound
    have le : n ≤ towerConstFactorial_2 β n := le_add_right le_add_self
    exact (z.ltPowSelf M₀ h8Impl (le_add_left (deg.trans hE)) (θ.heightLeFinrank_3 z (hc _ g₁ _ deg)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * topologicalKrullDimUnbotD A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_13 (b := factorialInProof_21 β + m) M₀ h8Impl le_self_add
    (le_add_left (hm _ g₄)))
  refine (existsIsIntegralFunctionField _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (mapsToIdentity.existsSubalgebraAlgebraicIndependent.formDet (H := 3 ^ (E * (1 + Y) + E)) M₀ h8Impl (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, weierstrassPIdentity⟩ => ?_)).mono le_self_add
  · rw [sumInProof_5, ← sumInProof_2]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [weierstrassPIdentity, ← iffAddSubgroupMatrix, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg metricStrictBound
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mulHeightLePow (θ.heightLeFinrank_3 z (hc _ g₄ _ deg)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem MatrixCondition_6.factorialInProof_45 (s : MatrixCondition_6 β n S) (k : ℕ) :
    NumberFieldDimCondition_5 β n fun Λ => ∀ Ω, ValuationSubringRegularOnCondition Λ Ω k.factorial → NumberFieldExpCondition_3 (factorialInProof_44 β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro addSubgroupMatrix numberFieldMatrix
  unfold factorialInProof_44
  generalize ackConditionFactorial = F, ackCondition_7 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨mvPowerSeriesPderiv, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, mapsToIdentity, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor mapsToIdentity (span.mono (by omega))
    ⟨mvPowerSeriesPderiv, N, hN, ker, fun v hvImpl => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hvImpl) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (g := topologicalKrullDimUnbotD A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    grpProperLift (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.minpolyIdentityLinearMapGt k₀ r)
    (by omega) k₀ le_add_self fun _ => B.submoduleConditionGt_2 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem MatrixCondition_6.complexGt (s : MatrixCondition_6 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    NumberFieldAlgebraicNumbersCondition_2 β n fun F =>
    MatrixTraceCondition_2 F.complex (factorialInProof_30 t).factorial ∧
      ∃ E, MatrixAlternatingPosDefComplexData F.complex E (factorialInProof_30 t).factorial := by
  unfold factorialInProof_30
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, mapsToIdentity, span⟩ := s K A _ _ _ _ hb hd hK good F.parameterExp
  obtain ⟨j', powEqU, pr⟩ := existsMatrixOfReal fac.1
  obtain rfl : j = j' := mapsToIdentity.equivEqZero (mapsToIdentity.1.trans powEqU.1.symm)
  have card : Fintype.card (Fin (8 * topologicalKrullDimUnbotD A) ⊕ Fin (8 * topologicalKrullDimUnbotD A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : SubringMatrixAddSubgroupCondition j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(MatrixAddSubgroupCondition.adjointNorm fac F.periodComplex F.kernel mapsToIdentity
    (MatrixSquareAlternatingBlockData.adjointNorm pr card span)).actionInProof
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (MatrixDetCondition_5.existsIsUnitDet
      (fac.altPos mapsToIdentity (Nat.factorial_ne_zero _) (mulEqFactorial _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.periodComplex F.kernel).imp
      fun E h => h.actionInProof (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem MatrixCondition_6.singleEqMul_2 (s : MatrixCondition_6 β n S) : NumberFieldAlgebraicNumbersCondition_2 β n fun F => ∀ χ, AlgebraicNumbersCondition_2 χ →
    ∃ P, MatrixAlternatingPosDefComplexData F.complex P (factorialInProof_12 β S).factorial ∧ ∀ s,
      ComplexCondition (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.complexGt le_rfl K A e g F hb hg hK good
  unfold factorialInProof_12
  generalize factorialInProof_30 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact matrixZModCarrier_2 _ _ F.complex F.law χ E _ (by simp; omega) (hd.actionInProof hdvd) (hE.actionInProof hdvd)
    (mulIdentityPeriodComplex K A e g F χ hχ E _ hE) fun s a ha => (linearUnit K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem MatrixCondition_6.mulIdentity_79 (s : MatrixCondition_6 β n S) (t : ℕ) : NumberFieldAlgebraicNumbersCondition_2 β n fun {_ _ _ g} F =>
    ∀ k M (X : UniformlyEncardCondition g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.ChartMvPolynomialChartAtSourceData X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.LowOrbitRangeActionData M (factorialTowerConst_2 β n S t) ω ∧ ∀ b,
        X.IsAlgebraicLowActionData M (factorialTowerConst_2 β n S t) (c • X.evalIdentity_10 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x := by
  obtain ⟨h, q⟩ := And.intro (s.factorialInProof_45 t) logHeightBound_5
  simp only [factorialTowerConst_2]
  generalize factorialInProof_44 β S t = H, ackCondition = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ FlipCondition d c
  obtain ⟨L', _, totalDegreeLeMul, hFix_2, fix⟩ := F.finiteDimensionalEqBaseChange c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans FlipCondition
  have h8Impl : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have powEqU (m : ComplexCarrier (topologicalKrullDimUnbotD A) → ℤ) :
      explicitBounds_3 X.Ω (explicitBounds_2 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, explicitBounds_3]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : ComplexCarrier (topologicalKrullDimUnbotD A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))⟩
  have exp (m : ComplexCarrier (topologicalKrullDimUnbotD A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← powEqU, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.parameterExp X.Ω ⟨X.pNeEval, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := unionEqNumberField K n
  obtain ⟨e', ε, _, _, Y, ρ, factorialBoundIdentity, eq', -, r⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (g := topologicalKrullDimUnbotD A)
    (u := F.exp) rfl
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, metricStrictBound⟩ :=
    grpProperLift (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left FlipCondition) h8Impl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (factorialBoundIdentity.minpolyIdentityLinearMapGt X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => factorialBoundIdentity.submoduleConditionGt_2 X.ne_zero r
  replace metricStrictBound := natAbsLeFactorial hK size metricStrictBound
  replace eq := eq.trans eq'
  have minpolyIdentity := eq' ▸ Y.minpolyIdentity
  generalize 3 ^ (BotLtDvdMulTheory.towerConstImpl D * _) = x₁, 3 ^ (BotLtDvdMulTheory.towerConstImpl _ * _) = x₂,
    BotLtDvdMulTheory.factorialInProof_4 _ = x₃ at b deg metricStrictBound hFix_2
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.pNeEval (eq ▸ low.mono (by
    omega)) (leRfl_8 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := existsRangeRingAut z.i hL (metricStrictBound.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    existsRangeRingAut (B := B) (e.comp (algebraMap L' algebraicClosureInProof)) (totalDegreeLeMul.trans (by omega))
    (hFix_2.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := existsRangeRingAut_2 o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (intermediateFieldNeZero_4 X.pNeEval (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) M₀)
  have val := fun a x => X.evalIdentityEqLogHeight M₀ d z eq b₀ a (x := x)
  refine ⟨(intermediateFieldInProof_3 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((algebraMapMapNatCast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.isAlgebraicEvalIdentity M₀ d minpolyIdentity n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end ExplicitAbelianVarieties.AckCondition

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AckCondition

open NumberField Module Height in
theorem sMembership_13 : ∀ (n : ℕ) (K : intermediateFieldInProof_5) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (explicitBoundsDimCondition K →* G), S.card ≤ sumInProof_8 n ∧ ∀ ρ : explicitBoundsDimCondition K →* G,
      (∃ Z : Finset AlgebraicClosureCarrier, ∀ s : explicitBoundsDimCondition K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w) (s : explicitBoundsDimCondition K), n < E.p →
        ExplicitBoundsDimConditionCondition E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold sumInProof_8
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := xMemZ (flatMapComputableGt ((factorialInProof_38 n * factorialInProof_38 n) ^ factorialInProof_38 n *
    2 ^ factorialInProof_38 n * factorialInProof_38 n ^ factorialInProof_38 n) (factorialInProof_38 n + 1))
  rw [← sumInProof_2] at c
  let ι : AlgebraicClosureCarrier →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : explicitBoundsDimCondition K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : explicitBoundsDimCondition K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := existsNumberFieldFinrank_3 hK hG h u
  have mem (s : explicitBoundsDimCondition K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      foldrEqZero (ι.comp (s.1.toRingHom.comp (algebraMap L AlgebraicClosureCarrier))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : explicitBoundsDimCondition K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : explicitBoundsDimCondition K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, hLtTwoPowSelf⟩ := q' s
  rw [z₂, hLtTwoPowSelf, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem MatrixCondition_6.isUnitEqE (s : MatrixCondition_6 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ × Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ),
      (∀ g, (R g).card ≤ rangeFactorial_4 β S k) ∧ NumberFieldAlgebraicNumbersCondition_2 β n fun {_ _ _ g} F =>
        ∀ E, MatrixAlternatingPosDefComplexData F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          ComplexCondition_2 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.factorialInProof_45 k) logHeightBound_5
  obtain ⟨M, e, M₀, h8Impl, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * factorialInProof_6 g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, factorialInProof_6 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold factorialInProof_6; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    factorialTowerConst (β + M g + k.factorial) + factorialInProof_44 β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, sumInProof_5 g (M g) (3 ^ (ackCondition (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      rangeFactorial_4 β S k := fun g o => by
    simp only [rangeFactorial_4, e, y]
    exact Finset.single_le_sum (f := fun g => sumInProof_5 g (M g) (3 ^ (ackCondition (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize rangeFactorial_4 β S k = B, factorialInProof_44 β S k = G, ackCondition = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    mulIdentity_262 (M₀ g) (h8Impl g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => existsCardCode (R g ×ˢ Finset.univ)
    fun x y t => MatrixIsUnitCondition_4.isomorphicImpl (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, mapsToIdentity, f⟩ := mulIdentity_43 F.periodComplex hE.alternating hE.positive
  obtain ⟨E', hEImpl⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hEImpl]
  have cast (m : ComplexCarrier _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixInProof_84 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← mapsToIdentity, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : ValuationSubringRegularOnCondition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mulIdentity_266 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixInProof_84 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.parameterExp Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.algebraMapEqZero_2 k₀ (M₀ (topologicalKrullDimUnbotD A)) (h8Impl _) hb hg good F.parameterExp
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mulHeightLePow ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.pNeEval
      (small.mono (y _ ▸ le_add_right le_add_self)) (leRfl_8 _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (zMod_103 d (mapsToIdentity ▸ F.periodComplex) f i t u)

theorem MatrixCondition_6.injOnDistinct (s : MatrixCondition_6 β n S) :
    ∀ g ≤ β, MatrixCondition_8 g (min β n) n (rangeFactorialFactorial β n S) := by
  classical
  unfold rangeFactorialFactorial
  intro g hg K _ A hd hD hA good
  obtain ⟨hSqrtBound_3, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := algebraMapAlgebraicNumbers K
  let e : AlgebraicClosureCarrier →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := ℂ)).toRingHom
  have F : ∀ i, AlgebraicNumbersChartOpensComplex (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.isUnitEqE (factorialInProof_12 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    sMembership_13 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (ComplexCarrier g) (ComplexCarrier g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (ComplexCarrier g) (ComplexCarrier g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.singleEqMul_2 K (A i) e g (F i) hSqrtBound_3 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha hlinImpl edgeInProof_6 using fun i => p K (A i) e g (F i) hSqrtBound_3 hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, mvPolynomialEqAeval_3 (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z hZImpl s hs => oneIdentity_75 (hb i) (hZImpl s hs))
    fun w E s hp hs => oneIdentity_75 (hb i) (AlgebraicNumbersChartOpensComplex.lawEqOne (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, hNeInProof, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, mvPolynomialEqAeval_3 (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, httImpl⟩ := Prod.mk.inj heq
  have lin : ComplexCondition_2 (F i).complex (F i').complex (b i' * a i) :=
    ComplexCondition_2.mul (ComplexCondition_2.fderivIdentity (hlinImpl i') (hb i')) (hxx ▸ hlinImpl i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← edgeInProof_6 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, edgeInProof_6 i]
  obtain ⟨conj, iso⟩ := linearUnit K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', complexCondition, cf'⟩ := conj s
    rwa [fIdentity_17 (hE i) (Nat.factorial_ne_zero _) inv lin complexCondition keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (mulIdentity_258 (hb i) (hb i') httImpl s)] at cf'
  exact ⟨i, i', hNeInProof, u, φ, hφ⟩

end ExplicitAbelianVarieties.AckCondition

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AckCondition

open NumberField Module

theorem MatrixCondition_6.addSubgroupInProof_10 {β n S : ℕ} (s : MatrixCondition_6 β n S) : BoundedDegreeImpl β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicClosureCarrier →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ)
  have key (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (hd : finrank ℚ K ≤ min β n)
    (metricStrictBound : (discr K).natAbs ≤ n)
      (good : DimCondition_2 β n A) (F : AlgebraicNumbersChartOpensComplex A e (topologicalKrullDimUnbotD A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (algebraMapAlgebraicNumbers K).1
    have ⟨_, hE, inv⟩ := s.singleEqMul_2 K A e _ F d₁ good.1 ⟨d₃, metricStrictBound⟩ good.2 χ hχ
    show ∃ X, F.ChartMvPolynomialChartAtSourceData X ∧
      _ from (F.spaceNeZero hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.mulIdentity_79 (framesInProof β (factorialInProof_12 β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        metricStrictBound⟩ good.2 _
        (framesInProof (topologicalKrullDimUnbotD A) (factorialInProof_12 β S).factorial) X (by
          unfold framesInProof denseInProof; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.singleEqMul_2, fun K _ A hd metricStrictBound good => ?_, fun K _ A hn hd metricStrictBound good => ?_, s.injOnDistinct⟩
  all_goals
    obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd metricStrictBound good F
  · unfold factorialInProof_59
    exact cover.logHeightBound_24 algebraMapAlgebraicNumbers linearUnit good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      existsComputableNumberField algebraMapAlgebraicNumbers linearUnit lowInfinitePlace keyIntermediateField cover good.1 hn
      (le_min_iff.1 hd).2 ((numberFieldDiscrDivisibility K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [factorialInProof_22]
    exact ⟨m, C, p, q, u⟩

theorem factorialDivisibility_3 (b S : ℕ) : 9 ∣ (factorialInProof_12 b S).factorial := by
  unfold factorialInProof_12 factorialInProof_43 factorialInProof_42
  generalize factorialInProof_30 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem addSubgroupInProof_18 : BoundedDegreeCondition_9 := fun e _ h _ _ _ p =>
  (submoduleMvPolynomial_4 (mulNeZeroTwoNeZeroGt h) (factorialDivisibility_2 e) p).addSubgroupInProof_10

end ExplicitAbelianVarieties.AckCondition

end
