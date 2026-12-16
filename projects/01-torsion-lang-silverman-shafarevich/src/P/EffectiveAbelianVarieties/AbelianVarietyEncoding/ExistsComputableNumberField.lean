import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldBGt

namespace ExplicitAbelianVarieties

variable {β : ℕ → ℕ}

section
open Matrix GaloisIsCommMonObjOfIsProperOfTheory
open private MatrixTraceCondition_2.actionInProof MatrixAlternatingPosDefComplexData.actionInProof MatrixSquareAlternatingBlockData.adjointNorm MatrixAddSubgroupCondition.adjointNorm
  MatrixDetCondition_5.existsIsUnitDet from P.EffectiveAbelianVarieties.RiemannForms.ComputableFunProp

theorem computableFunProp_2 (hβ : ∀ n, β n ≤ n) (s : ComputableMatrixCondition_2 β) : ComputableComplexCondition β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := mulEqFactorial
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := ComputableAlgebraicNumbers.affineHeightIdeal.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax hs)
      (ComputableAlgebraicNumbers.affineHeightIdeal.pow (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul hs hs) (.const 1)) hs)) (ComputableAlgebraicNumbers.affineHeightIdeal.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, mapsToIdentity, span⟩ := s n K A _ _ _ _ hb hd hK good F.parameterExp
  replace hd := hd.trans (hβ n)
  obtain ⟨j', powEqU, pr⟩ := existsMatrixOfReal fac.1
  obtain rfl : j = j' := mapsToIdentity.equivEqZero (mapsToIdentity.1.trans powEqU.1.symm)
  have card : Fintype.card (Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A) ⊕ Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : SubringMatrixAddSubgroupCondition j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨MatrixTraceCondition_2.actionInProof (MatrixAddSubgroupCondition.adjointNorm fac F.periodComplex F.kernel mapsToIdentity (MatrixSquareAlternatingBlockData.adjointNorm pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (MatrixDetCondition_5.existsIsUnitDet
      (fac.altPos mapsToIdentity (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.periodComplex F.kernel).imp
      fun E h => MatrixAlternatingPosDefComplexData.actionInProof h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem funPropGood_4 (hβ : ∀ n, β n ≤ n) (l : NumberFieldAlgebraicNumbersCondition) (c : NumberFieldAlgebraicNumbersCondition_10)
    (b : ComputableComplexCondition β) (i : ComputableMatrixCondition_3) : ComputableComplexCondition_2 β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (MatrixTraceCondition_2.actionInProof hd hdvd) (MatrixAlternatingPosDefComplexData.actionInProof hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem computableComputable (hβ : ∀ n, β n ≤ n) (f : ComputableAddSubgroupCondition_2) (q : ComputableNumberFieldCondition_8) (s : ComputableMatrixCondition_2 β) :
    ComputableFactorialCondition_3 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computableInProof_2
  have hH : Computable fun x : ℕ × ℕ => Q (factorialTowerConst (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize factorialTowerConst = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (factorialTowerConst (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨mvPowerSeriesPderiv, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, mapsToIdentity, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor mapsToIdentity (span.mono (by omega))
    ⟨mvPowerSeriesPderiv, N, hN, ker, fun v hvImpl => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hvImpl) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField Height

attribute [local irreducible] Computable in
theorem computableFactorial_24 (hβ : ∀ n, β n ≤ n) (h : ComputableFactorialCondition_3 β) : ComputableEvalIdentityCondition β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := logHeightBound_5
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConstImpl D * (n * n.factorial + n + 1)) + (factorialInProof_4 (n + t) + 3 ^
        (towerConstImpl (factorialInProof_4 (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable factorialInProof_4 := by
      unfold factorialInProof_4
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConstImpl x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computableTowerConst
      generalize towerConstImpl = τ at this ⊢
      fun_prop
    exact ⟨_, affineHeightIdeal.add (affineHeightIdeal.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (affineHeightIdeal.add .fst .snd)))))
      (affineHeightIdeal.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ FlipCondition d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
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
  have low := h n t K A _ _ _ _ hb' hg' hK good F.parameterExp X.Ω
   ⟨X.pNeEval, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨e', ε, _, _, Y, ρ, factorialBoundIdentity, eq', -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := F.exp) rfl
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, metricStrictBound⟩ := liftNumberField (n := n + t) (le_add_right hb) (le_add_right hg) M₀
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

end

open ThetaCharacteristics.K Module NumberField GaloisIsCommMonObjOfIsProperOfTheory

attribute [local irreducible] Computable in
theorem ComputableMatrixCondition_2.existsComputableNumberField (hβ : ∀ n, β n ≤ n) (s : ComputableMatrixCondition_2 β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : snocLast) [NumberField K] n N (A : OverSpecGrpGaloisData K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      DimCondition_2 (β N) n A → ∃ k m, ∃ c : SpacePtsConditionCondition (dim A) k m, c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H (n, N)) ∧ c.DenMinpolyCondition A := by
  obtain ⟨k, hk, covers⟩ := elimCondition_3 algebraMapAlgebraicNumbers (funPropGood_4 hβ linearUnit mulIdentityPeriodComplex
    (computableFunProp_2 hβ s) (funPropDual matrixRingAut))
  obtain ⟨B, hB, mulIdentity_79⟩ := computableFactorial_24 hβ (computableComputable hβ addSubgroupMatrix numberFieldMatrix s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, denseInProof N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold denseInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, framesInProof N (k N).factorial = l N :=
    ⟨_, by simp only [framesInProof, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, actionInProof_2 (b N) (b N) = t N :=
    ⟨_, by unfold actionInProof_2; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, framesInProof_2 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * framesInProof x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [framesInProof_2, e₁, e₂, e₄]
    unfold actionInProof_2
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd metricStrictBound ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (metricStrictBound.trans le)
  have valuationSubringRed := fun w E (o : N < RankMatrixCondition.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((algebraMapAlgebraicNumbers K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK valuationSubringRed
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := mulIdentity_79 N (framesInProof N (k N).factorial) K A e _ F d₁ d₂ hK valuationSubringRed _
    (framesInProof (dim A) (k N).factorial) X (by unfold framesInProof denseInProof; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := ExplicitAbelianVarieties.existsComputableNumberField algebraMapAlgebraicNumbers linearUnit lowInfinitePlace keyIntermediateField cover
    (d₂.trans (hβ N)) hn d₃ ((numberFieldDiscrDivisibility K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans metricStrictBound)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end ExplicitAbelianVarieties
