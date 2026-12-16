import P.EffectiveAbelianVarieties.CoordinateChartHeights.ArithmeticAbelianHeightsCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.SubalgebraMatrixComputable
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.FieldPrimcodable

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

section
variable {K : snocLast} [NumberField K] {g k m n : ℕ} {c : SpacePtsConditionCondition g k m} {A : OverSpecGrpGaloisData K}

omit [NumberField K] in
theorem normIffAsIdeal {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (natAbsIsNonarchimedean (E.e.comp (algebraMap K AlgebraicNumbers)) x)⟩

theorem SpacePtsConditionCondition.IsAdmissibleImpl.abelianVarietyIff (v : c.IsAdmissibleImpl K n) (d : c.DenMinpolyCondition A) (x : 𝓞 K) :
    c.AlgebraicNumbersFixedClassesPadic K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → MvPolynomialSubtypeCondition A w := by
  have odd {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ Dv w 2 := fun o =>
    (normIffAsIdeal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [Dv] using o))
  refine ⟨fun h w E u => (v.abelianVarietyIff_2 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (normIffAsIdeal E' _).2 ((normIffAsIdeal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.distIdentity_20 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : RankMatrixCondition (isPrimeIffEval (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.abelianVarietyIff_2 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable AlgebraicNumbers]

theorem submoduleEqDep (field : ComputableAlgebraicNumbersCondition) : ∃ N : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : AlgebraicNumbers) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : ComputableAlgebraicNumbers.affineHeightIdeal.PrimcodableAlgebraicNumbersClass := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff_2
  obtain ⟨Φ, hΦ, d⟩ := ComputableAlgebraicNumbers.finrankLeDiscr_2
  have h : Computable fun x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    ComputableAlgebraicNumbers.affineHeightIdeal.snd (hS.comp (Computable.list_cons.comp (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (ComputableAlgebraicNumbers.affineHeightIdeal.snd .fst)) (.const []))))
  refine ⟨_, ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => oneLeNorm_7 ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (ComputableAlgebraicNumbers.iffInjectiveMapZero (algebraMap ℚ⟮α⟯ AlgebraicNumbers)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem existsComputable_6 (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} (complete : ComputableNumberFieldCondition_7 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → AlgebraicNumbersNumberFieldCondition_3 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := subalgebraMatrixComputable_4 (fun f => subalgebraMatrixField f) field
  obtain ⟨N, hN, level⟩ := submoduleEqDep field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (ComputableAlgebraicNumbers.affineHeightIdeal.add .snd (.const 1)))
    (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((ComputableAlgebraicNumbers.affineHeightIdeal.computableGt (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst)).pair (field.2.comp (.const 2) (ComputableAlgebraicNumbers.affineHeightIdeal.snd (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, metricStrictBound, factorialBound⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, coneInProof_13⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValidSmall, -⟩ := valid.existsDim
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.abelianVarietyIff hValidSmall x).1 (hx ▸ test)⟩, coneInProof_13 A hValidSmall⟩
  · obtain ⟨k, m, c, valid, small, hValidSmall⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) metricStrictBound
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ natAbsIsNonarchimedean (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (factorialBound _ E.e o l))⟩
    obtain ⟨y, hy, coneInProof_13⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.abelianVarietyIff hValidSmall x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, coneInProof_13 A hValidSmall⟩

theorem existsComputable_12 (field : ComputableAlgebraicNumbersCondition) (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) :
    ∃ R, Computable R ∧ AlgebraicNumbersNumberFieldCondition_3 R b :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  (existsComputable_6 field ((bGt_2 h level b).framesLinearLinearUnit (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem impInProof_10 : PrimcodableAlgebraicCondition_2 := fun field => ⟨fun h => existsComputable_12 field (.inl h), fun h =>
  (existsComputable_6 field ((levelComputable h).framesLinearLinearUnit .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end ExplicitAbelianVarieties
