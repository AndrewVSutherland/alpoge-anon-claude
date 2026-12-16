import P.ExplicitAbelianVarieties.Polarizations.NumberFieldExpCondition3Mono
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AlgebraicNumbersDistIdentityTable
import P.ExplicitAbelianVarieties.Polarizations.IsForm
import P.ExplicitAbelianVarieties.GoodReduction.LocalRing
import P.ExplicitAbelianVarieties.Polarizations.ExistsIsUnitDet
import P.ExplicitAbelianVarieties.Polarizations.AdjointEmbed

open ExplicitBounds ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open Matrix Module NumberField IntermediateField

private theorem existsToAddSubgroupToIntSubmodule {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, SubringMatrixAddSubgroupCondition j E t := by
  obtain ⟨s, hs⟩ : (subringMatrix j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (traceInProof_2 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (traceInProof_2 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem goodCovers {K : intermediateFieldInProof_5} [NumberField K] (A : OverSpecGrpData K) : TableCondition A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (grpProper_2 K A).1
  obtain ⟨Ω, fac, -⟩ :=
    matrixNumberField (finrank ℚ K + topologicalKrullDimUnbotD A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.parameterExp
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal fac.1
  obtain ⟨t, span⟩ := existsToAddSubgroupToIntSubmodule j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * topologicalKrullDimUnbotD A) ⊕ Fin (8 * topologicalKrullDimUnbotD A))))
  obtain ⟨H, -, f⟩ := mulEqFactorial
  obtain ⟨I, -, i⟩ := funPropDual matrixRingAut
  obtain ⟨χ, hχ⟩ := (algebraMapAlgebraicNumbers K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ MatrixTraceCondition_2 F.complex d := ⟨_, Nat.factorial_pos _,
    MatrixAddSubgroupCondition.adjointNorm fac F.periodComplex F.kernel mapsToIdentity (MatrixSquareAlternatingBlockData.adjointNorm pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, MatrixAlternatingPosDefComplexData F.complex E k := ⟨_, by positivity,
    MatrixDetCondition_5.existsIsUnitDet (fac.altPos mapsToIdentity (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.periodComplex F.kernel⟩
  obtain ⟨E', hEImpl, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (ComplexCarrier (topologicalKrullDimUnbotD A))) le_add_self
    (dual.actionInProof (Nat.dvd_factorial d₀ (by omega))) (hE.actionInProof (Nat.dvd_factorial k₀ (by omega)))
    (mulIdentityPeriodComplex K A e _ F χ hχ E _ hE) fun s a ha => (linearUnit K A A e _ F F a ha).1 s
  exact ⟨_, F.spaceNeZero hχ hEImpl (Nat.factorial_ne_zero _) inv⟩

private theorem computableGtRange_2 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14
    (IntEquivNatListReverseTheory.computableGtRange_4 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computableFactorialRange {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (factorialRange_2 M C) := by
  have p : Computable factorialInProof_21 := by
    unfold factorialInProof_21
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable BotLtDvdMulTheory.factorialInProof_4 := by
    unfold BotLtDvdMulTheory.factorialInProof_4
    fun_prop
  have D := d.comp (IntEquivNatListReverseTheory.computableGtAdd p (computableGtRange_2 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    IntEquivNatListReverseTheory.computableGtPow_4 (hM.comp .snd) .snd
  exact IntEquivNatListReverseTheory.computableGtAdd D (computableGtRange_2 n (IntEquivNatListReverseTheory.computableGtAdd
    (IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtMul q q)
    (IntEquivNatListReverseTheory.computableGtMul q q))
    (computableGtRange_2 (IntEquivNatListReverseTheory.computableGtAdd (D.comp .fst) (.const 1))
      (hC.comp (IntEquivNatListReverseTheory.computableGt_23 .fst) .snd).to₂)).to₂)

end ExplicitAbelianVarieties
