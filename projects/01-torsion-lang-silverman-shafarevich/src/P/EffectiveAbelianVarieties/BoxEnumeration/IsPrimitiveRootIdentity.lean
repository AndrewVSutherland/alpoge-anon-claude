import P.EffectiveAbelianVarieties.BoxEnumeration.OriginValueCondition
import P.EffectiveAbelianVarieties.BoxEnumeration.ExistsOutIsAdmissible

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K GetDMulHeightTheory

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicNumbers} {K : snocLast} [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n → DepSubalgebraEndDegreeDepData f}
  {ζ : DepSubalgebraEndDegreeDepData f}

open private isPrimitiveRootIffAlgebraicNumbers valuationIdentityEqEvalIdentity from P.EffectiveAbelianVarieties.BoxEnumeration.AlgebraicNumbersEvalIdentity
open private originMapOfFn from P.EffectiveAbelianVarieties.BoxEnumeration.ExistsOutIsAdmissible

theorem algebraicNumbersEvalIdentity_2 [DecidableEq AlgebraicNumbers] {N M t : ℕ} (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (ht : M ≤ t)
    {ξ : AlgebraicNumbers} {w : toLexInProof (Fin g) t → toLexInProof (Fin g) N → AlgebraicNumbers} : (AlgebraicNumbersValuationIdentity_2 ξ (M := M) w → ∃ y : toLexInProof (Fin g) M → AlgebraicNumbers,
      (∀ r, ∃ l b, y r = w l b) ∧ FactorialIooCondition ξ y ∧ ∀ l b, w l b = evalIdentity_2 ξ y (SpanBoundArithmeticActionCondition.up l) ((M / N) • SpanBoundArithmeticActionCondition.up b)) ∧
        ∀ y : toLexInProof (Fin g) M → AlgebraicNumbers, FactorialIooCondition ξ y → (∀ l b, w l b = evalIdentity_2 ξ y (SpanBoundArithmeticActionCondition.up l) ((M / N) • SpanBoundArithmeticActionCondition.up b)) →
          AlgebraicNumbersValuationIdentity_2 ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, mvPowerSeriesPderiv, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : toLexInProof (Fin g) M) : AlgebraicNumbers := w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : intermediateFieldInProof_3 M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [valuationIdentityEqIntermediate mvPowerSeriesPderiv, show mvPolynomialEqAeval (0 : toLexInProof (Fin g) N) = 0 by ext <;> simp [mvPolynomialEqAeval], SpanBoundArithmeticActionCondition.depEqAlgHom, intermediateFieldInProof_3, SpanBoundArithmeticActionCondition.wittVectorIdentity]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (iffLtOfLtOfLeUnfold hL h₄ e.injective he).2 ⟨Ω, mvPowerSeriesPderiv, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, valuationIdentityEqEvalIdentity hM hN mvPowerSeriesPderiv, hy, letIInProof_4, elimIdentity_4, he]
  · obtain ⟨e, he⟩ := isPrimitiveRootIffAlgebraicNumbers.1 (h.isPrimitiveRoot_5 hM)
    obtain ⟨Ω, mvPowerSeriesPderiv, c, c₀, hc⟩ := (iffLtOfLtOfLeUnfold hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, mvPowerSeriesPderiv, c₀, fun l b => by rw [valuationIdentityEqEvalIdentity hM hN mvPowerSeriesPderiv, hc, letIInProof_4, hw, elimIdentity_4, he]⟩

theorem isAdmissibleEncodableEncode (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encodableEncode β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (formallyUnramifiedLocalization : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * encodableEncode β δ)‖ = 1)
    (real : SpecCommRingCatCondition (degreeLeFinrank f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, PolynomialNatDegreeCondition_2 H z → ∃ x ∈ piFinsetImage f (rangeImage_2 B), φ x = z) :
    (∀ x ∈ rangeBiUnion g k κ q T δ H B ζ, ∃ c, x.OriginValueCondition φ β c ∧ c.IsAdmissibleImpl K ν ∧ c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) ∧
      c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) ∧ c.AtTopMeasureCondition (φ ζ) q R) ∧
      ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl K ν → c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) → c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) →
        c.AtTopMeasureCondition (φ ζ) q R → c.MatrixDerivationCondition H →
          ∃ x ∈ rangeBiUnion g k κ q T δ H B ζ, ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.2.2.subInProof_8 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = encodableEncode β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encodableEncode, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have polynomialInProof {w} := algebraicNumbersEvalIdentity_2 (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * denseInProof_2 g k)
    (factorialBound_6 g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [rangeBiUnion, RealZMODConditionPiFinsetCondition, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, realZMODConditionIffAdd, zero_add]
  refine ⟨?_, fun m c valid two three valuationBound_2 small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ formallyUnramifiedLocalization (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, originMapOfFn (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      polynomialInProof.2 _ ((iffMapPowMapEqOneIff real.injective).2 a.1.2) fun _ _ => elimIdentity_4 ..⟩
  have : NeZero (16 * k * denseInProof_2 g k) := ⟨by simp [denseInProof_2, denseInProof, k₀]⟩
  obtain ⟨y', hy, null, matrixEqAeval⟩ := polynomialInProof.1 valuationBound_2.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : PolynomialNatDegreeCondition_2 H z) : ∃ u ∈ box T ((H + 1) ^ (3 * n)), encodableEncode β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, vMemBox table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o finsuppAntidiagIffDegree e₃ using fun i => coord (valid.mvPolynomialDistinct.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.mvPolynomialDistinct.2 _ (c.formsImpl.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.formsImpl.get_mem i, μ, rfl⟩)))
  have formsImpl : c.formsImpl = List.ofFn fun i => encodableEncode β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have statement_eq_proof_type : classesTable φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (SpacePtsConditionCondition.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (elimIdentity_4 ..).trans (matrixEqAeval l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) formsImpl.symm⟩
    obtain ⟨a', u⟩ : ∃ a' : toLexInProof (Fin g) (16 * k), SpanBoundArithmeticActionCondition.up a' = (2 * k) • SpanBoundArithmeticActionCondition.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [SpanBoundArithmeticActionCondition.up, funext_iff]⟩
    rw [← z₂ a a' u, matrixEqAeval, u, smul_smul, evalIdentity_50, elimIdentity_4,
      show denseInProof_2 g k / 8 = denseInProof_2 g k / (16 * k) * (2 * k) by
      rw [denseInProof_2, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.formsImpl.length), ⟨le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨finsuppAntidiagIffDegree, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (valuationBound_2.exponent a ha), y, my,
      intValid real hκ ne (num δ ▸ int) ((iffMapPowMapEqOneIff real.injective).1 null) (statement_eq_proof_type.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, originMapOfFn (funext e₃).symm formsImpl⟩
  all_goals rwa [statement_eq_proof_type, num]

omit [NumberField K] in
theorem isPrimitiveRootIdentity_2 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * denseInProof_2 g k ^ 2 ≤ H) (field : RangePiFinsetCondition T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → DepSubalgebraEndDegreeDepData f) (ζ : DepSubalgebraEndDegreeDepData f) (φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicNumbers),
      SpecCommRingCatCondition (degreeLeFinrank f B) φ ∧ (∀ i, φ (κ i) = β i) ∧ (∀ z, PolynomialNatDegreeCondition_2 H z → ∃ x ∈ piFinsetImage f (rangeImage_2 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * denseInProof_2 g k ^ 2) ∧
          explicitConstantsForm_2 (explicitConstantsForm_5 T δ g k q d H B) = explicitConstantsForm_7 (degreeLeFinrank f B) κ q d (rangeBiUnion g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * denseInProof_2 g k ^ 2 := by
    unfold denseInProof_2 denseInProof
    positivity
  have mem := sMembership_10 (S := explicitConstantsForm_5 T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, hAlgebraMapIdentity_17, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.zIdentity_16 table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers (2 * denseInProof_2 g k ^ 2)
    obtain ⟨ζ, hMeanIdentity, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hAlgebraMapIdentity_17, hMeanIdentity⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.zIdentity_16 table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
