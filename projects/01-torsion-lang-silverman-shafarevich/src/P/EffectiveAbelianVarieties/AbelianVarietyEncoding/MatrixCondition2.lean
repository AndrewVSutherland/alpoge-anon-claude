import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MatrixZModCarrier

namespace ExplicitAbelianVarieties.AckCondition

section
open ThetaCharacteristics.K Matrix Module Height

theorem logHeightBound_5 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : MatrixRootIntermediateFieldData g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → subringMvPolynomial W →
      NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → logHeight z.y ≤ ackCondition n := by
  unfold ackCondition
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.isOfFinOrderEqSum k₀ hM z.pNeEval hW
  obtain ⟨μ, μ₀, hμ⟩ := z.addSubgroupInProof_4
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => intermediateFieldNeZero_4 hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [intermediateFieldEqExp hW, e, q, Pi.zero_apply, mul_zero])
  have infinitePlaceInProof := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeightLeCard (δ := toLexInProof (Fin h) 2) (ε := toLexInProof (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • intermediateFieldInProof_3 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinitePlaceInProof) (intermediateFieldNeZero_4 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := isOfFinOrderEqIntermediateField hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (toLexInProof (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem numberFieldMatrix : ∀ (g h k n : ℕ) (L : GaloisIsCommMonObjOfIsProperOfTheory.snocLast) [NumberField L]
    (z : MatrixRootIntermediateFieldData g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → subringMvPolynomial W →
    NumberFieldExpCondition_3 n W → MatrixCondition_14 z.Ω W k → NumberFieldExpCondition_3 (factorialInProof_29 n) z.Ω := by
  have bound := logHeightBound_5
  unfold factorialInProof_29
  generalize ackCondition = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.ltPowSelf (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def MatrixCondition_6 (β n S : ℕ) : Prop := NumberFieldDimCondition_5 β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  MatrixAddSubgroupCondition Λ Ω ∧ NumberFieldExpCondition_3 S Ω ∧ BijectiveCondition (matrixInProof_84 Ω) j ∧ SubringMatrixAddSubgroupCondition j (-J _ ℤ) S

section
open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem submoduleMvPolynomial_4 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : ComputableCondition_2 M C) (level : ∀ g, factorialInProof_6 g ∣ M g) {E : ℕ}
    (p : factorialRange_2 M C β ≤ E) : MatrixCondition_6 β n (towerConstFactorial β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [factorialRange_2, towerConstFactorial] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : factorialInProof_4 (factorialInProof_21 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : towerConstImpl D ≤ towerConstImpl E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold towerConstImpl
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : towerConstImpl E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ 32 * β := by omega
  have g₄ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrixNumberField β n K A σ U t u hb hA hK good x
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal factor.1
  refine ⟨Ω, j, factor, ?_, mapsToIdentity, ?_⟩
  · obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)
    obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := own _ (factorialInProof_21 β + m) M₀ h8Impl
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg metricStrictBound
    have le : n ≤ towerConstFactorial_2 β n := le_add_right le_add_self
    exact (z.ltPowSelf M₀ h8Impl (le_add_left (deg.trans hE)) (θ.heightLeFinrank_3 z (hc _ g₁ _ deg)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_13 (b := factorialInProof_21 β + m) M₀ h8Impl le_self_add
    (le_add_left (hm _ g₄)))
  refine (existsIsIntegralFunctionField _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (mapsToIdentity.existsSubalgebraAlgebraicIndependent.formDet (H := 3 ^ (E * (1 + Y) + E)) M₀ h8Impl (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, weierstrassPIdentity⟩ => ?_)).mono le_self_add
  · rw [sumInProof_5, ← sumInProof_2]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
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
  generalize ackConditionFactorial = F, factorialInProof_29 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨mvPowerSeriesPderiv, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, mapsToIdentity, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor mapsToIdentity (span.mono (by omega))
    ⟨mvPowerSeriesPderiv, N, hN, ker, fun v hvImpl => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hvImpl) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix GaloisIsCommMonObjOfIsProperOfTheory
open private MatrixSquareAlternatingBlockData.adjointNorm MatrixAddSubgroupCondition.adjointNorm MatrixDetCondition_5.existsIsUnitDet from P.EffectiveAbelianVarieties.RiemannForms.ComputableFunProp

theorem MatrixCondition_6.complexGt (s : MatrixCondition_6 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : NumberFieldAlgebraicNumbersCondition_2 β n fun F =>
    MatrixTraceCondition_2 F.complex (factorialInProof_30 t).factorial ∧
      ∃ E, MatrixAlternatingPosDefComplexData F.complex E (factorialInProof_30 t).factorial := by
  unfold factorialInProof_30
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, mapsToIdentity, span⟩ := s K A _ _ _ _ hb hd hK good F.parameterExp
  obtain ⟨j', powEqU, pr⟩ := existsMatrixOfReal fac.1
  obtain rfl : j = j' := mapsToIdentity.equivEqZero (mapsToIdentity.1.trans powEqU.1.symm)
  have card : Fintype.card (Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A) ⊕ Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : SubringMatrixAddSubgroupCondition j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(MatrixAddSubgroupCondition.adjointNorm fac F.periodComplex F.kernel mapsToIdentity (MatrixSquareAlternatingBlockData.adjointNorm pr card span)).actionInProof
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (MatrixDetCondition_5.existsIsUnitDet
      (fac.altPos mapsToIdentity (Nat.factorial_ne_zero _) (mulEqFactorial _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.periodComplex F.kernel).imp
      fun E h => h.actionInProof (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem MatrixCondition_6.singleEqMul_2 (s : MatrixCondition_6 β n S) : NumberFieldAlgebraicNumbersCondition_2 β n fun F => ∀ χ, AlgebraicNumbersCondition_2 χ →
    ∃ P, MatrixAlternatingPosDefComplexData F.complex P (factorialInProof_12 β S).factorial ∧ ∀ s, ComplexCondition (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.complexGt le_rfl K A e g F hb hg hK good
  unfold factorialInProof_12
  generalize factorialInProof_30 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact matrixZModCarrier_2 _ _ F.complex F.law χ E _ (by simp; omega) (hd.actionInProof hdvd) (hE.actionInProof hdvd)
    (mulIdentityPeriodComplex K A e g F χ hχ E _ hE) fun s a ha => (linearUnit K A A e g F F a ha).1 s

end

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField Height

theorem MatrixCondition_6.mulIdentity_79 (s : MatrixCondition_6 β n S) (t : ℕ) : NumberFieldAlgebraicNumbersCondition_2 β n fun {_ _ _ g} F =>
    ∀ k M (X : UniformlyEncardCondition g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.ChartMvPolynomialChartAtSourceData X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.LowOrbitRangeActionData M (factorialTowerConst_2 β n S t) ω ∧ ∀ b, X.IsAlgebraicLowActionData M (factorialTowerConst_2 β n S t) (c • X.evalIdentity_10 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x := by
  obtain ⟨h, q⟩ := And.intro (s.factorialInProof_45 t) logHeightBound_5
  simp only [factorialTowerConst_2]
  generalize factorialInProof_44 β S t = H, ackCondition = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ FlipCondition d c
  obtain ⟨L', _, totalDegreeLeMul, hFix_2, fix⟩ := F.finiteDimensionalEqBaseChange c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans FlipCondition
  have h8Impl : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have powEqU (m : ComplexCarrier (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → ℤ) :
      mapsToIdentity X.Ω (weierstrassPIdentity (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : ComplexCarrier (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))⟩
  have exp (m : ComplexCarrier (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← powEqU, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.parameterExp X.Ω ⟨X.pNeEval, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := unionEqNumberField K n
  obtain ⟨e', ε, _, _, Y, ρ, factorialBoundIdentity, eq', -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := F.exp) rfl
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, metricStrictBound⟩ := liftNumberField (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left FlipCondition) h8Impl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (factorialBoundIdentity.detNeAlgebraMap X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => factorialBoundIdentity.natDegreeEqQ X.ne_zero r
  replace metricStrictBound := natAbsLeFactorial hK size metricStrictBound
  replace eq := eq.trans eq'
  have minpolyIdentity := eq' ▸ Y.minpolyIdentity
  generalize 3 ^ (towerConstImpl D * _) = x₁, 3 ^ (towerConstImpl _ * _) = x₂, factorialInProof_4 _ = x₃ at b deg metricStrictBound hFix_2
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.pNeEval (eq ▸ low.mono (by omega)) (leRfl_8 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := existsRangeRingAut z.i hL (metricStrictBound.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := existsRangeRingAut (B := B) (e.comp (algebraMap L' AlgebraicNumbers)) (totalDegreeLeMul.trans (by omega))
    (hFix_2.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := existsRangeRingAut_2 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (intermediateFieldNeZero_4 X.pNeEval (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) M₀)
  have val := fun a x => X.evalIdentityEqLogHeight M₀ d z eq b₀ a (x := x)
  refine ⟨(intermediateFieldInProof_3 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((algebraMapMapNatCast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.isAlgebraicEvalIdentity M₀ d minpolyIdentity n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end ExplicitAbelianVarieties.AckCondition
