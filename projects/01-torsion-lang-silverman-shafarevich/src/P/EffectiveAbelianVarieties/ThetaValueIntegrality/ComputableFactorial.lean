import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trace
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.SubmoduleIdentity
import P.EffectiveAbelianVarieties.RiemannForms.LevelFactorial
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.PowLeAdd
import P.EffectiveAbelianVarieties.RiemannForms.DegGood
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt
import P.EffectiveAbelianVarieties.BoxEnumeration.RingHomLeIdeal

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField Height

theorem existsRangeRingAut {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, NumberFieldLogHeightCondition_3 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := ComputableAlgebraicNumbers.FinprodEqOneOfForallEqOneSqrtLeIffTheory.ringHomLeIdeal hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((Arithmetic.GoodReductionImpl.logBound_171 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem existsRingAutAlgebraicNumbers (e : AlgebraicNumbers →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut AlgebraicNumbers, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ AlgebraicNumbers := IsAlgClosure.normal ℚ AlgebraicNumbers
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal AlgebraicNumbers).toRingEquiv, τ.restrictNormal_commutes AlgebraicNumbers⟩

variable {K : snocLast} {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k N M : ℕ}

theorem AlgebraicNumbersChartOpensComplex.distBound_37 (F : AlgebraicNumbersChartOpensComplex A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A, N • P = 0 ∧ GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.parameterExp.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.complexCarrier 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : ComplexCarrier g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem AlgebraicNumbersChartOpensComplex.finiteDimensionalEqBaseChange [NumberField K] (F : AlgebraicNumbersChartOpensComplex A e g) {X : UniformlyEncardCondition g k _ _}
    (c : F.ChartMvPolynomialChartAtSourceData X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K) (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w), n < E.p → GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w) :
    ∃ (L : snocLast) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (towerConstImpl D * (n * n.factorial + n + 1)) ∧ ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := yIdentity_2 (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (E3.pIdentity_2 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  refine ⟨L, ‹_›, deg, natAbsLeFactorial hK size (logLeTowerConst deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.distBound_37 N₀ hy
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicNumbers e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine GaloisIsCommMonObjOfIsProperOfTheory.Pt.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e) P.xIdentity_2) =
    CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e)
      (CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (γ : AlgebraicNumbers →+* AlgebraicNumbers)) P.xIdentity_2)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : AlgebraicNumbers →+* AlgebraicNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem UniformlyEncardCondition.evalIdentityIdentity_14 {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.evalIdentity_10 b x = 0 ∨ ∃ (n : ℤ) (r : toLexInProof (Fin g) M), X.evalIdentity_10 b x = ex (1 / M ^ 2) ^ n * intermediateFieldInProof_3 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = nNeValuation M l := by
    rw [nNeValuation, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold UniformlyEncardCondition.evalIdentity_10
  split_ifs
  · exact .inr (valuationIdentityEqIntermediate X.pNeEval _ b ▸ valuationIdentityEqPow X.pNeEval M₀ d l b)
  · exact .inl rfl

theorem UniformlyEncardCondition.evalIdentityEqLogHeight {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  rw [eq] at hκ
  rcases X.evalIdentityIdentity_14 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← mulEqPow_3,
      SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 1 (by push_cast; field_simp; ring), SpanBoundArithmeticActionCondition.oneIdentity])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinitePlaceInProof, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mulHeightBoundInProof _ _ _)

theorem UniformlyEncardCondition.isAlgebraicEvalIdentity {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e X.Ω c ε θ) {b₀} (n₀ : intermediateFieldInProof_3 M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((intermediateFieldInProof_3 M X.Ω b₀)⁻¹ • X.evalIdentity_10 a) x) := by
  have alg (y : AlgebraicNumbers) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have polynomialMvPolynomial (j : ℕ) (r : toLexInProof (Fin g) j) : intermediateFieldInProof_3 j X.Ω r = c * e (θ (natDegreeEqEval r)) :=
    .trans (congrArg (intermediateFieldInProof X.Ω) (by ext <;> simp [mvPolynomialEqAeval, existsEncArr, natDegreeEqEval])) (minpolyIdentity.polynomialMvPolynomial (natDegreeEqEval r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((minpolyIdentity.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.evalIdentityIdentity_14 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [polynomialMvPolynomial] at n₀
  rw [v, polynomialMvPolynomial M, polynomialMvPolynomial (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem computableFactorial_5 {β : ℕ → ℕ} (hβ : Computable β) (h : ComputableFactorialCondition_3 β) : ComputableEvalIdentityCondition β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := logHeightBound_5
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConstImpl D * (n * n.factorial + n + 1)) + (factorialInProof_4 (β n + t) + 3 ^
        (towerConstImpl (factorialInProof_4 (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable factorialInProof_4 := by
      unfold factorialInProof_4
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConstImpl x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computableTowerConst
      generalize towerConstImpl = τ at this ⊢
      fun_prop
    exact ⟨_, affineHeightIdeal.add (affineHeightIdeal.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (affineHeightIdeal.add (hβ.comp .fst) .snd)))))
      (affineHeightIdeal.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ FlipCondition d c => ?_⟩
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
  have low := h n t K A _ _ _ _ hb hg hK good F.parameterExp X.Ω ⟨X.pNeEval, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  obtain ⟨e', ε, _, _, Y, ρ, factorialBoundIdentity, eq', -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := F.exp) rfl
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, metricStrictBound⟩ := liftNumberField (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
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

end ExplicitAbelianVarieties
