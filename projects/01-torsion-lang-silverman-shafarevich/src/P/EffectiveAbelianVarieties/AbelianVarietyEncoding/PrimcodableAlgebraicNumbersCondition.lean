import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MatrixCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.FieldExistsComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Module NumberField IntermediateField GaloisIsCommMonObjOfIsProperOfTheory AlgebraicNumberSetting.PadicAlgClNormedFieldTheory ComputableAlgebraicNumbers.affineHeightIdeal
open private MatrixSquareAlternatingBlockData.adjointNorm MatrixAddSubgroupCondition.adjointNorm MatrixDetCondition_5.existsIsUnitDet from P.EffectiveAbelianVarieties.RiemannForms.ComputableFunProp

def PrimcodableAlgebraicNumbersCondition_6 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  ∃ R : ℕ × (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List AlgebraicNumbersCarrier, Computable R ∧ ∀ (E b : ℕ) (α : AlgebraicNumbers) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b (δ : ℚ⟮α⟯) A ∧ XIdentityGetCondition x A) ∧
      ∀ M C, ComputableCondition_2 M C → (∀ g, factorialInProof_6 g ∣ M g) → factorialRange_2 M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, AlgebraicNumbersFixedClassesPadic b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), XIdentityGetCondition x A

theorem existsToAddSubgroupToIntSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, SubringMatrixAddSubgroupCondition j E t := by
  obtain ⟨s, hs⟩ : (subringMatrix j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (traceInProof_2 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (traceInProof_2 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem goodCovers {K : snocLast} [NumberField K] (A : OverSpecGrpGaloisData K) : TableCondition A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (grpProper_2 K A).1
  obtain ⟨Ω, fac, -⟩ := matrixNumberField (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.parameterExp
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal fac.1
  obtain ⟨t, span⟩ := existsToAddSubgroupToIntSubmodule j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := mulEqFactorial
  obtain ⟨I, -, i⟩ := funPropDual matrixRingAut
  obtain ⟨χ, hχ⟩ := (algebraMapAlgebraicNumbers K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ MatrixTraceCondition_2 F.complex d := ⟨_, Nat.factorial_pos _,
    MatrixAddSubgroupCondition.adjointNorm fac F.periodComplex F.kernel mapsToIdentity (MatrixSquareAlternatingBlockData.adjointNorm pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, MatrixAlternatingPosDefComplexData F.complex E k := ⟨_, by positivity,
    MatrixDetCondition_5.existsIsUnitDet (fac.altPos mapsToIdentity (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.periodComplex F.kernel⟩
  obtain ⟨E', hEImpl, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (ComplexCarrier (dim A))) le_add_self
    (dual.actionInProof (Nat.dvd_factorial d₀ (by omega))) (hE.actionInProof (Nat.dvd_factorial k₀ (by omega)))
    (mulIdentityPeriodComplex K A e _ F χ hχ E _ hE) fun s a ha => (linearUnit K A A e _ F F a ha).1 s
  exact ⟨_, F.spaceNeZero hχ hEImpl (Nat.factorial_ne_zero _) inv⟩

theorem ComputableMatrixCondition_2.dimDvdIsAdmissible {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : ComputableMatrixCondition_2 β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : snocLast) [NumberField K] n N (A : OverSpecGrpGaloisData K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      DimCondition_2 (β N) n A → ∃ k m, ∃ c : SpacePtsConditionCondition (dim A) k m,
        9 ∣ k ∧ c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H (n, N)) ∧ c.DenMinpolyCondition A := by
  obtain ⟨k, hk, powEqDet, covers⟩ := (elimCondition_3 algebraMapAlgebraicNumbers (funPropGood_4 hβ linearUnit mulIdentityPeriodComplex
    (computableFunProp_2 hβ s) (funPropDual matrixRingAut))).computableGtFactorial 6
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
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (powEqDet N)), p, q, u⟩

theorem computableGtRange_2 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computableGtSum (map (computableGtRange hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computableFactorialRange {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (factorialRange_2 M C) := by
  have p : Computable factorialInProof_21 := by
    unfold factorialInProof_21
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable BotLtDvdMulTheory.factorialInProof_4 := by
    unfold BotLtDvdMulTheory.factorialInProof_4
    fun_prop
  have D := d.comp (add p (computableGtRange_2 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computableGtRange_2 n (add (mul (mul q q) (mul q q))
    (computableGtRange_2 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem fieldLarge : PrimcodableAlgebraicNumbersCondition_6 := by
  intro _ field
  obtain ⟨β, hβ, s, largeImpl⟩ := filterIdentity_2
  obtain ⟨H, hH, complete⟩ := s.dimDvdIsAdmissible hβ
  obtain ⟨R, hR, search⟩ := subalgebraMatrixComputable (fun f => subalgebraMatrixField f) field
  obtain ⟨N, hN, level⟩ := submoduleEqDep field
  have π : Computable fun x : (ℕ × (AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, ComputableConditionCondition.computableGtFlatMap_2 (computableGtRange (add (snd .snd) (.const 1))) (hR.comp (((computableGt π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (computableGt .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, metricStrictBound, factorialBound⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', coneInProof_13⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValidSmall, -⟩ := valid.existsDim
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (iffAsIdealMulMemLeft x).2
      ⟨(valid.abelianVarietyIff hValidSmall x).1 test,
        (valid.iffCoverInfinitePlace nine (fun B _ _ => goodCovers B) hValidSmall x).1 test'⟩⟩, coneInProof_13 A hValidSmall⟩
  · have hb := largeImpl M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (iffAsIdealMulMemLeft x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, hValidSmall⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) metricStrictBound ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (natAbsIsNonarchimedean (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ factorialBound _ E.e (by simpa using o) l))⟩
    have test := (valid.abelianVarietyIff hValidSmall x).2 p
    have test' := (valid.iffCoverInfinitePlace nine (fun B _ _ => goodCovers B) hValidSmall x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, coneInProof_13⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, coneInProof_13 A hValidSmall⟩

end ExplicitAbelianVarieties
