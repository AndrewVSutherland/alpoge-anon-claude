import P.EffectiveAbelianVarieties.BoxEnumeration.Valid
import P.EffectiveAbelianVarieties.BoxEnumeration.VMemBox
import P.EffectiveAbelianVarieties.BoxEnumeration.ZIdentity
import P.EffectiveAbelianVarieties.BoxEnumeration.AlgebraicNumbersEvalIdentity

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K

variable {n : ℕ} {K : snocLast} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encodableEncode β δ))

omit [NumberField K] in
private theorem originLengthOfFn {g k m : ℕ} {c : SpacePtsConditionCondition g k m} {A : OverSpecGrpGaloisData K} (h : c.DenMinpolyCondition A) {x : AlgebraicNumbersCarrier}
    (origin : x.1 = List.ofFn c.origin) (mvPolynomialDistinct : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (formsImpl : ∀ y : Fin m → AlgebraicNumbers, (∀ Q ∈ c.formsImpl, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : XIdentityGetCondition x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨mvPolynomialDistinct.1, mvPolynomialDistinct.2, ch, p, fun y => (q y).trans (and_congr_right' (formsImpl y))⟩

omit [NumberField K] in
private theorem originMapOfFn {g k m j : ℕ} {c : SpacePtsConditionCondition g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = encodableEncode β ∘ o) (formsImpl : c.formsImpl = List.ofFn fun i => encodableEncode β ∘ F i) (A : OverSpecGrpGaloisData K)
    (h : c.DenMinpolyCondition A) : XIdentityGetCondition ((explicitConstantsForm_6 o F).subInProof_8 β) A := by
  refine originLengthOfFn h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [formsImpl, ExplicitConstantsFormImpl.subInProof_8, explicitConstantsForm_6, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem isAdmissibleEncodableEncode_2 {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (formallyUnramifiedLocalization : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * encodableEncode β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : RangePiFinsetCondition T H B fun _ => True) :
    (∀ x ∈ explicitConstantsForm T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : SpacePtsConditionCondition g k m, c.IsAdmissibleImpl K ν ∧
      c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) ∧ c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) ∧
        ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A) ∧
      ∀ g ≤ b, ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl K ν → c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) →
        c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) → c.MatrixDerivationCondition H → 2 * denseInProof_2 g k ^ 2 ≤ H →
          ∃ x ∈ explicitConstantsForm T δ b k H B, ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicNumbers} {κ : Fin n → DepSubalgebraEndDegreeDepData f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = encodableEncode β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encodableEncode, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicNumbers} {κ : Fin n → DepSubalgebraEndDegreeDepData f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [explicitConstantsForm, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.zIdentity_16 table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ formallyUnramifiedLocalization (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, originMapOfFn (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, hAlgebraMapIdentity_17, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.zIdentity_16 table
  have M₀ : denseInProof_2 g k ≠ 0 := by simp [denseInProof_2, denseInProof, k₀]
  have : NeZero (16 * k * denseInProof_2 g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, matrixEqAeval⟩ := algebraicNumbersEvalIdentity
    (factorialBound_6 g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.evalIdentityLtOfLtOfLe
  have pos : 0 < 2 * denseInProof_2 g k ^ 2 := by positivity
  obtain ⟨ζ, hMeanIdentity, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : PolynomialNatDegreeCondition_2 H z) : ∃ u ∈ GetDMulHeightTheory.box T ((H + 1) ^ (3 * n)), encodableEncode β u = z := by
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
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) formsImpl.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : toLexInProof (Fin g) (16 * k), SpanBoundArithmeticActionCondition.up a' = (2 * k) • SpanBoundArithmeticActionCondition.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [SpanBoundArithmeticActionCondition.up, funext_iff]⟩
    rw [← z₂ a a' q, matrixEqAeval, q, smul_smul, evalIdentity_50, elimIdentity_4,
      show denseInProof_2 g k / 8 = denseInProof_2 g k / (16 * k) * (2 * k) by
      rw [denseInProof_2, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.formsImpl.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨finsuppAntidiagIffDegree, mF⟩, s, hs, f, hf, κ, hAlgebraMapIdentity_17, split, ζ, hMeanIdentity, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    intValid real hκ (ne hκ) (num hκ δ ▸ int) ((iffMapPowMapEqOneIff real.injective).1 null) (statement_eq_proof_type.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, originMapOfFn (funext e₃).symm formsImpl⟩
  all_goals rwa [statement_eq_proof_type, num hκ]

theorem existsOutIsAdmissible {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (formallyUnramifiedLocalization : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * encodableEncode β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ computableLePair T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : SpacePtsConditionCondition g k m, c.IsAdmissibleImpl K ν ∧
      c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) ∧ c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) ∧
        ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A) ∧
      ∀ g ≤ b, ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl K ν → c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) →
        c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) → c.MatrixDerivationCondition H → 2 * denseInProof_2 g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A := by
  have ex : ∃ B, RangePiFinsetCondition T H B fun _ => True := (rangeGtIcc table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    isAdmissibleEncodableEncode_2 table δ₀ int k₀ nine formallyUnramifiedLocalization unit b (Nat.find_spec ex)⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
