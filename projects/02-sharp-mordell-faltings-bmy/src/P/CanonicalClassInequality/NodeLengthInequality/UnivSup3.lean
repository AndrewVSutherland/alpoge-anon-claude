import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Matrix

namespace AddLeMaxMulLeMulLeData

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def univSup_21 (b : FieldPointAbsoluteValueStrictData L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem finsuppIdentity_7 (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem univSupSingle (b : FieldPointAbsoluteValueStrictData L t) :
    UnivSupCondition b.1 (univSup_21 b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [finsuppIdentity_7]
  rfl

theorem topIdentity_85 : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem univSup_20 : SubmoduleSpanCondition_2 (univSup_21 (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, topIdentity_85, univSupSingle b⟩, GenElimCondition.numberFieldEqOne, s, _, topIdentity_85, ?_,
    ⟨1, one_ne_zero, fun b _ => univSupSingle b⟩⟩
  intro γ b b' hm a
  rw [finsuppIdentity_7, finsuppIdentity_7]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem univSup_18 (aevalEqZero : BothOffVData L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (univSup_21 b v)) : arithmeticInProof_9 (univSup_21 (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, charZeroSubEqZero⟩ := aevalEqZero.product (v a) ha
  have hle : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (univSup_21 b v)) ≤ fun b => logLeNatAbs (b.1 (v a)) := fun b =>
    negLeNegIffLogLeLogLe (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := aevalEqZero.vInProof.mono aevalEqZero.both hs hsa hle
  unfold arithmeticInProof_9
  linarith

theorem finrankBound_22 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) {U : Submodule Ω (Fin s → Ω)} :
    integralIdentity_2 (univSup_21 (L := L) (t := t)) U ≤ 0 := by
  have aevalEqZero := k.meanInProof hB
  have dl := k.spanRange_3.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : SubmoduleSpanCondition_2 univSup_21 U := dl.sub _ ⊤ U univSup_20 le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (integralIdentity Ω (univSup_21 b) (algebraMapIdentity (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [integralIdentity, valueEqZero_15]
    unfold integralIdentity_2
    simp only [h1]
    exact (aevalEqZero.vInProof.aevalIff).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → integralIdentity_2 (univSup_21 (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, hvImpl, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (univSup_18 aevalEqZero h0 (dl.line _ U v hU hvImpl h0).1)
  have hq : integralIdentity_2 (univSup_21 (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end AddLeMaxMulLeMulLeData

open AddLeMaxMulLeMulLeData in
theorem meanSpanRange : GroundConditionCondition_2 := by
  intro k gInProof_3 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have aevalEqZero := k.meanInProof hB
  have dl := k.spanRange_3.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨hLine_5, hDslopeIdentity, -⟩ := gInProof_3 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set hZeroGe_7 : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with dropInProof
  set U' := U.comap f with comapInProof_14
  have hAddGt : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have hLeTopIdentity : SubmoduleSpanCondition_2 ν U' := dl.sub _ ⊤ U' hν le_top
  have hLeTopIdentity_2 : SubmoduleSpanCondition_2 hZeroGe_7 U' := dl.sub _ ⊤ U' hLine_5 le_top
  have h1 : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f ⊤) U = integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f U') U := by
    refine integralIdentityIdentity_11 fun b y hy => ?_
    unfold adjoinRootMaximalIdeal
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, hvImpl, rfl⟩
      exact ⟨v, show f v ∈ U from hvImpl ▸ hy, hvImpl, rfl⟩
    · rintro ⟨v, -, hvImpl, rfl⟩
      exact ⟨v, trivial, hvImpl, rfl⟩
  have h2 := (dl.parEqShift ν f U' hLeTopIdentity).2
  rw [hAddGt] at h2
  have h3 := dl.map_le hZeroGe_7 univSup_21 f U' (fun _ => 1) hLeTopIdentity_2 (hAddGt ▸ (k.spanRange_3.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U univSup_20 le_top)
    (fun _ => one_pos) (by simp only [valueEqZero_15]; exact oneNeZeroMap)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : eNNRealLeBall (fun _ : FieldPointAbsoluteValueStrictData L t => logLeNatAbs 1) = 0 := by
    simp only [valueEqZero_15]
    exact aevalEqZero.vInProof.aevalIff
  rw [hm1, mul_zero, add_zero, hAddGt] at h3
  have h4 := finrankBound_22 (L := L) (t := t) k hB (U := U)
  have h5 : integralIdentity_2 hZeroGe_7 (U' ⊓ LinearMap.ker f) = integralIdentity_2 ν (U' ⊓ LinearMap.ker f) := by
    refine integralIdentityIdentity_11 fun b v hvImpl => ?_
    have hv0Impl : Ξ *ᵥ v = 0 := by simpa [hf] using hvImpl.2
    simp [dropInProof, hv0Impl]
  obtain ⟨hsdImpl, hde⟩ := dl.drop_eq ν hZeroGe_7 U' hLeTopIdentity hLeTopIdentity_2
  have h6Impl : (fun b => drop (ν b) (hZeroGe_7 b) U') ≤ logInProof ν Ξ := fun b => by
    have := (k.spanRange_3.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).hValuePos_19 (hZeroGe_7 b) (ν b) ⊤ U' 1
      (hLine_5.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [valueEqZero_15, mul_zero, sub_zero] at this
    show drop (ν b) (hZeroGe_7 b) U' ≤ drop (ν b) (hZeroGe_7 b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := aevalEqZero.vInProof.mono aevalEqZero.both hsdImpl hDslopeIdentity h6Impl
  rw [h1, h2]
  linarith


end Arithmetic.Parshin.CanonicalClassInequality
