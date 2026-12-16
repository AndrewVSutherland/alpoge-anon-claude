module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HnnCastHomApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

theorem measurableCondition_4 {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : MeasurableCondition n b) (hn : n ≤ n') : MeasurableCondition n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem imageLeCard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.cardEqFinrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem cardBound_150 {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} {m : ℕ} {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c)
    (ha : lamInProof w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hW⟩, withTopInProof_6⟩, -, -⟩ := ha
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW
  have hT := sc.tEqLeSelfPowLe
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := withTopInProof_6.2.2
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hcc : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hβ : sc.T ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) coefficientNormInProof
  have hBaseIdentity_6 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ logInProof_149 (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := hBaseIdentity_6.trans hLoBound_3
  have hLoNonneg_2 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ hLoNonneg_2]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ filterInProof_54.ne'
  have inlInProof_57 := sc.valuePos_2
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul hArithmeticActionMemSubmodule hlo (by positivity) inlInProof_57.le
  linarith


theorem oneBound_42 {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof)).trans hLoBound_3

theorem distLeCard_31 {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q n : ℕ} [NeZero q]
    {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) (hn : n ≤ m)
    {submoduleInProof_30 BbImpl e₁ matrixInProof_52 τ₁ ε₁ : ℝ} {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (rationalInProof_11 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (spanUniv_33 : ∀ τ, (rationalInProof_11 τ).firstMoment = 0) (happ : ∀ τ, w.IsHomogeneousSubalgebraCondition (rationalInProof_11 τ) submoduleInProof_30 BbImpl e₁)
    (hnm : ∀ τ, w.NameSpanChartKindData sc.ω n (a τ) τ X (rationalInProof_11 τ) matrixInProof_52 τ₁ ε₁)
    (hst : ∀ τ, MeasurableCondition n (a τ)) (hR1 : 1 ≤ submoduleInProof_30) (hB0 : 0 ≤ BbImpl) (he₁ : 0 < e₁) (hOneBound_63 : e₁ ≤ 1)
    (heN : 0 ≤ matrixInProof_52) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ matrixInProof_38 S : ℝ}
    (hCardIdentity_4 : S₀ = (Fintype.card w.D : ℝ) * (submoduleInProof_30 + 2))
    (hHt : matrixInProof_38 = (Fintype.card w.D : ℝ) * BbImpl +
      w.algebraMapInProof * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (cardInProof_133 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * matrixInProof_38) / sc.e ^ 3 ≤ sc.ω.Λ)
    (cardInProof_135 : (Fintype.card w.D : ℝ) * (matrixInProof_38 + sc.G + w.algebraMapInProof * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (boxSum Finset.univ fun τ => rationalInProof_11 τ) (R.fractionRingAlgebraMap a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * matrixInProof_52 + 13 * sc.e := by
  classical
  have valuationInProof_91 := cardBound_150 hc ha
  have hOneLeLo := oneBound_42 ha
  obtain ⟨g, invLeInv, -, -⟩ := ha.2.2
  have hω : w.subalgebraInProof sc.ω := invLeInv.2.2.1.subalgebraInProof_10
  have hcard := imageLeCard (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.oneLeCard
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [hHt] at cardInProof_133
  obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist Finset.univ hcard hN (fun τ => rationalInProof_11 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => spanUniv_33 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ hOneBound_63 he
    hCardIdentity_4 cardInProof_133
  simp only [one_smul] at hLamMembership hOrderOfEqP
  rw [← hHt] at hLamMembership
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ₁ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule τ) (X o)) →
      dist (w.polynomialIdentity P (rationalInProof_11 τ)) (w.derivationInProof.coneImpl P n (a τ) E) ≤ matrixInProof_52)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at hCardEqStep
  have htrImpl := R.submoduleZMod_16 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, hTr⟩ := htrImpl
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hOrderOfEqP) hTr
  have hDepthIdentity_2 : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM ha.1 ha.2.1
  have hnn' : n ≤ (UltrafilterTendstoAtTopRepData.depth sc m).n := by rw [hDepthIdentity_2]; exact hn
  have hUnivEqHcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.polynomialIdentity P (boxSum Finset.univ fun τ => rationalInProof_11 τ)) (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * matrixInProof_52 + 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl ?_ ?_
    · have := mul_le_mul_of_nonneg_right hUnivEqHcard hε0
      linarith
    rintro P errInProof_14 ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω errInProof_14
    haveI : NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hSumMemRange : ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ sc.Y ^ m := by
      rw [hDepthIdentity_2]; exact pow_le_pow_left₀ hP0.le hPY m
    have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) hSumMemRange
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq1Impl : sc.Y ^ m * sc.lo ≤ q := hq.1
    have realInProof_31 : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have evalInProof_31 : IsUniformLocal fun o (_ : Unit) => X o :=
      ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, squarefreeInProof_10, hMaxEqBy⟩ := w.zModGt_4 (ν := Unit) hSp (UltrafilterTendstoAtTopRepData.depth sc m).n (q := fun _ => q) q realInProof_31
      (fun _ => le_rfl) (fun _ => X) evalInProof_31
    have hScIdentity_7 : IsUniformLocal fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert squarefreeInProof_10
    have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ hq0Impl (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n * sc.lo ≤ q := by nlinarith
      have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨squarefreeInProof_10, fun α τ' => (hMaxEqBy α τ').trans (hErrBound.trans valuationInProof_91)⟩
    simp only [one_smul, Finset.univ_unique, spanIdentity_8] at hy
    have hMeasurableConditionIdentity_3 : ∀ α : Unit × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a α.2) :=
      fun α => measurableCondition_4 (hst α.2) hnn'
    have hci : (boxSum Finset.univ fun τ => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ))) =
        boxSum Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a α.2) (E α) :=
      w.spanIdentity_20 P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) hMeasurableConditionIdentity_3 E hScIdentity_7
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have hlab : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.polynomialIdentity P (rationalInProof_11 τ)) (w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ))) ≤ matrixInProof_52 := by
      intro τ
      have hPeriodicIdentity : IsUniformLocal (E ((), τ)) := ZeroFreeHalfPlane.evalAddMonoidHomZMod hScIdentity_7 ((), τ)
      have hE1 : IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) n ∘ E ((), τ)) :=
        hPeriodicIdentity.comp (polynomialIdentityZMod (p := (P : ℕ)) hnn')
      have hred : ∀ o, E ((), τ) o = w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (τ • w.submoduleInProof_5 1 X o) →
          (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) n ∘ E ((), τ)) o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule τ) (X o)) := by
        intro o h
        have e : τ • w.submoduleInProof_5 1 X o = lieLeNorm (w.linearIndependentMemSubmodule τ) (X o) := (w.toExtOneSmulEq τ X o).symm
        simp only [Function.comp_apply, h, e, ArithmeticProofFramework.ResidueGeometry.lowDigits]
        rw [ZMod.natCast_val, ← w.zModIdentity_19 hSp hnn', ZMod.castHom_apply]
      have hpr : eventProbability (fun o => (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) n ∘ E ((), τ)) o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule τ) (X o))) ≤
          eventProbability (fun o => E ((), τ) o ≠ w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (τ • w.submoduleInProof_5 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (hred o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ)) =
          w.derivationInProof.coneImpl P n (a τ) (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) n ∘ E ((), τ)) := by
        unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(ZeroFreeHalfPlane.Cone.submoduleMatrixEqSpanRange (w.derivationInProof.sys P h7) (hst τ) hnn' hPeriodicIdentity).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨hE1, hpr.trans ((hMaxEqBy () τ).trans (hErrBound.trans hτ))⟩
    have hsum : dist (boxSum Finset.univ fun τ => w.polynomialIdentity P (rationalInProof_11 τ))
        (boxSum Finset.univ fun τ => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * matrixInProof_52 := by
      refine (distBound_7 _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.polynomialIdentity P (rationalInProof_11 τ))
            (w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, matrixInProof_52 := Finset.sum_le_sum fun τ _ => hlab τ
        _ ≤ (Fintype.card w.D : ℝ) * matrixInProof_52 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hUnivEqHcard heN
    have hy' : dist (boxSum Finset.univ fun τ => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ)))
        (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.polynomialIdentity P (boxSum Finset.univ fun τ => rationalInProof_11 τ))
      (boxSum Finset.univ fun τ => w.polynomialIdentity P (rationalInProof_11 τ))
      (boxSum Finset.univ fun τ => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a τ) (E ((), τ)))
      (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [hCardIdentity_4]; positivity
  have hG0Impl : 0 ≤ sc.G := by linarith
  have hSPos : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.distLeSqrt (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * matrixInProof_52 + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) hLamMembership hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have hT2Impl : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HnnCastHomApplyTheory
