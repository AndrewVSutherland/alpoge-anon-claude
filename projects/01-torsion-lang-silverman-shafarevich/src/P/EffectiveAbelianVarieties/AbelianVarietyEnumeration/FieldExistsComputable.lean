import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.CoversMulIdentity
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.IffCoverInfinitePlace
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.SubalgebraMatrixComputable2

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

section
variable {K : snocLast} [NumberField K] {g k m n : ℕ} {c : SpacePtsConditionCondition g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem iffAsIdealMulMemLeft {A : OverSpecGrpGaloisData K} (x : 𝓞 K) : (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e (x : K)‖ = 1 → MvPolynomialSubtypeCondition A w) ↔
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → MvPolynomialSubtypeCondition A w) ∧
      ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → MvPolynomialSubtypeCondition A w := by
  simp only [normIffAsIdeal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem SpacePtsConditionCondition.IsAdmissibleImpl.goodCovers (covers : ElimCondition_2 β) (v : c.IsAdmissibleImpl K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (metricStrictBound : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : OverSpecGrpGaloisData K)
    (dim : dim B = g) (d : c.DenMinpolyCondition B) : TableCondition B := by
  obtain ⟨A, good, a, a₀, ha⟩ := infinitePlaceTable lowInfinitePlace g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), metricStrictBound⟩ fun w E l =>
      (isomorphicInProof b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).mapNsmulMapZero (good.2 w E l)⟩

end

variable [Primcodable AlgebraicNumbers]

theorem existsComputable_7 (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} (covers : ElimCondition_2 β) (complete : ComputableNumberFieldCondition_13 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → AlgebraicNumbersNumberFieldCondition_2 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := subalgebraMatrixComputable (fun f => subalgebraMatrixField f) field
  obtain ⟨N, hN, level⟩ := submoduleEqDep field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (ComputableAlgebraicNumbers.affineHeightIdeal.add .snd (.const 1))) (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, metricStrictBound, factorialBound⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgebraicNumbers) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', coneInProof_13⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValidSmall, -⟩ := valid.existsDim
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (iffAsIdealMulMemLeft x).2 ⟨(valid.abelianVarietyIff hValidSmall x).1 test, (valid.iffCoverInfinitePlace nine
      (valid.goodCovers covers h₂ deg metricStrictBound (hg.trans (hb _ h₃))) hValidSmall x).1 test'⟩⟩, coneInProof_13 A hValidSmall⟩
  · obtain ⟨p, q⟩ := (iffAsIdealMulMemLeft x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, hValidSmall⟩ := complete _ _ A h₂ deg metricStrictBound ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (natAbsIsNonarchimedean (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ factorialBound _ E.e o l))⟩
    have test := (valid.abelianVarietyIff hValidSmall x).2 p
    have test' := (valid.iffCoverInfinitePlace nine (valid.goodCovers covers h₂ deg metricStrictBound (good.1.trans (hb _ h₃)))
      hValidSmall x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, coneInProof_13⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, coneInProof_13 A hValidSmall⟩

theorem ComputableMatrixCondition_2.existsComputable_7 (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} (h : ComputableMatrixCondition_2 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → AlgebraicNumbersNumberFieldCondition_2 R b :=
  have covers := elimCondition_3 algebraMapAlgebraicNumbers (h.linearUnit_2 hβ)
  ExplicitAbelianVarieties.existsComputable_7 field covers (coversMulIdentity_2 hβ algebraMapAlgebraicNumbers linearUnit covers
    (computableFactorial_5 hβ (h.factorialInProof_45 hβ)) lowInfinitePlace numberFieldDiscrDivisibility keyIntermediateField)

theorem existsComputable_8 (field : ComputableAlgebraicNumbersCondition) (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) :
    ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition_2 R b :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  ((bGt_2 h level b).existsComputable_7 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem fieldExistsComputable : PrimcodableAlgebraicCondition := ⟨existsPrimcodableAlgebraicNumbers, fun field =>
  ⟨fun h => existsComputable_8 field (.inl h), fun h =>
    ((levelComputable h).existsComputable_7 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end ExplicitAbelianVarieties
