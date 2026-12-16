import P.ArithmeticMiyaokaYau.BranchFrames.CardNeOne
import P.ArithmeticMiyaokaYau.BranchFrames.MatrixIdentityStarIdentity
import P.ArithmeticMiyaokaYau.BranchFrames.SchemeSettingToFinset
import P.ArithmeticMiyaokaYau.BranchFrames.CharZeroAlgebraRat
import P.ArithmeticMiyaokaYau.BranchFrames.HcardHunit

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

namespace LamMvPolynomialCondition_2

theorem tNotMem_2 {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l ≤ T.card, ((l : ℕ) : k) ∉ T := by
  obtain ⟨c, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T)
    (t := (Finset.range (T.card + 1)).image Nat.cast) (by rw [Finset.card_image_of_injective _ Nat.cast_injective]; simp)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h1
  exact ⟨l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), h2⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

theorem choose (cl : CardInjectiveSupportMonomialPrimes) (derivationRatFunc_2 : NodalReduction.FramePlaceCondition) (pd : ConstToNatAlgebraMapParData k K) (fd : FrameNcardGenusParData k K) {u : K} {n : ℕ}
    (hj : ∀ c, u ≠ algebraMap k K c) (hn : toNatInProof k u ≤ n) : ∃ (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
      l ≤ 2 * genusImpl k K + 4 * n ∧ l' ≤ 2 * genusImpl k K + 4 * n ∧ s ≤ 2 * genusImpl k K + 4 * n + 2 ∧ toNatInProof k X.x ≤ n ∧
      X.x = l' + (u - l)⁻¹ ∧ AnalyticOnNhdSubfieldCondition X b ∧ PlaceCondition_7 2 X b ∧ ∀ i, b i ≠ 0 := by
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := k) K
  have hasDerivAtEqEta (X : Frame k K) (h : toNatInProof k X.x ≤ n) : X.K.support.card ≤ 2 * genusImpl k K + 4 * n := by
    have := fd.hasDerivAtEqEta X
    rw [show {P | X.K P ≠ 0} = ↑X.K.support by ext; simp, Set.ncard_coe_finset] at this
    omega
  obtain ⟨D₀, h₀⟩ := cl.frameCondition k K _ hj
  let Z : Frame k K := ⟨u, D₀, h₀⟩
  obtain ⟨l, fromBlocksIdentity, hl⟩ := tNotMem_2 (Z.K.support.image fun y => y.val u)
  have h1 : u - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.frameCondition k K (u - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  have detLaw : toNatInProof k (u - l)⁻¹ ≤ n := (pd.inv _).trans_le (le_trans (by simpa using algebraMapBound_13 pd u l) hn)
  obtain ⟨l', bl', hl'⟩ := tNotMem_2 (Y.K.support.image fun y => -y.val (u - l)⁻¹)
  let X : Frame k K := ⟨l' + (u - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  have dX : toNatInProof k X.x ≤ n := (pd.add _ _).trans (by
    have := pd.const l'
    rw [map_natCast] at this
    omega)
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.oneLeFinrank 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : PlaceImpl k K, y.oneLeFinrank 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨l, l', X, B.card, fun i => B.equivFin.symm i, fromBlocksIdentity.trans (Finset.card_image_le.trans (hasDerivAtEqEta Z hn)),
    bl'.trans (Finset.card_image_le.trans (hasDerivAtEqEta Y detLaw)), ?_, dX, rfl,
    ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((add_le_add Finset.card_le_two (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (hasDerivAtEqEta X dX)))).trans_eq (add_comm _ _))
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.addValuationWithTop k K y _ _ _ (y.leTransInProof (m := 0) (by omega) (by simpa using y.algebraMapInProof_4 cl.ratFunc l')) (.inr ?_)
    rw [y.orderIdentity cl.unfoldVAdd h1]
    by_contra h
    have h2 := (derivationRatFunc_2 k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.valuationIdentity (u - l) ≠ 0 → Z.K y = y.valuationIdentity (u - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (SrcCompatAevalIffTgtData.leTransZeroLeOne cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, one_le_two, by simpa using h⟩, .inl ⟨2, le_rfl, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, y1Impl, y2, hRLeY⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (SrcCompatAevalIffTgtData.intermediateFieldGt cl ⟨y1Impl, hRLeY.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

theorem rangeEqMul (matrixIdentity_5 : FrameConditionRangeCondition) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : AnalyticOnNhdSubfieldCondition X b) {z : Fin 2 → K} {w r N : ℕ}
    {f : Fin r → K} (hf : BijectiveOfRealCondition X w f) (starIdentity_2 : ∀ φ ∈ X.R w 0,
      (∀ J : ℕ × ℕ × ℕ, J ≤ (N, N, N) → (J.1 : k) ∉ Set.range b → schemeSetting X z J φ = 0) → φ = 0) :
    ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      (Matrix.of fun i j => schemeSetting X z (J j) (f i)).det ≠ 0 := by
  have lin (J : ℕ × ℕ × ℕ) (hJImpl : (J.1 : k) ∉ Set.range b) (a : Fin r → k) :
      schemeSetting X z J (∑ i, a i • f i) = ∑ i, a i * schemeSetting X z J (f i) := by
    obtain ⟨μ, hμ⟩ := matrixIdentity_5 k K X s b hb z J w hJImpl
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (BijectiveOfRealCondition.zModIff hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (BijectiveOfRealCondition.zModIff hf i), smul_eq_mul]
  let C : Set (Fin r → k) :=
    {c | ∃ J : ℕ × ℕ × ℕ, (J ≤ (N, N, N) ∧ (J.1 : k) ∉ Set.range b) ∧ c = fun i => schemeSetting X z J (f i)}
  have top : Submodule.span k C = ⊤ := by
    by_contra h
    obtain ⟨l, analyticAtInProof, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
      (starIdentity_2 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (BijectiveOfRealCondition.zModIff hf i))
        fun J hN hJImpl => by
          have := hl (Submodule.subset_span ⟨J, ⟨hN, hJImpl⟩, rfl⟩)
          rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
          rw [lin J hJImpl]
          exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
    exact analyticAtInProof (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
  have ex := Submodule.exists_fun_fin_finrank_span_eq k C
  rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
  obtain ⟨g, g1, -, g2⟩ := ex
  choose J hJImpl hg using g1
  refine ⟨J, hJImpl, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  convert g2 using 1
  exact funext fun j => (hg j).symm

end LamMvPolynomialCondition_2

theorem hcardHunitMatrixIdentity : SubConditionLiftCondition_2 := by
  intro o minAnalyticAt _ _
  have cl := o.evalEqPow.aevalEqAlgebraMap
  have re := hcardHunit cl o.val.cardIffValuationIdentity
  have matrixIdentity_5 := schemeSettingToFinset cl o.val.cardIffValuationIdentity re
  have finsuppAntidiagIffDegree := matrixIdentityStarIdentity o.term.mvPolynomialIffEval matrixIdentity_5 (charZeroAlgebraRat cl o.val o.val.valuationInProof_7 re)
  refine ⟨fun p => (2 * p.2.1 + p.2.2 + 1) * (2 * p.1 ^ 2 + 2 * p.1) +
    (2 * p.2.1 + p.2.2 + 1) * ((2 * p.1 ^ 2 + 4 * p.1 + 2) * p.1) +
    (p.1 * (p.1 + p.1 * (2 * p.1 * p.1)) + p.1 * (p.1 + p.1 * (2 * p.1 * p.1))) +
    (2 * p.1 ^ 2 + 4 * p.1 + 2 + 2 * p.1), by fun_prop, ?_⟩
  intro K _ _ _ z G g n n₀ n₁ N ⟨hz, EvalEvalCondition, submonoidInProof, G2⟩ hg h2 h₀ h₁ hN
  dsimp only at hN
  have pd := minAnalyticAt.toNatInProof AlgebraicClosureCarrier K
  have fd := minAnalyticAt.form AlgebraicClosureCarrier K
  obtain ⟨hn, genIdentity, j, hj⟩ := minAnalyticAt.finsuppEqAdd AlgebraicClosureCarrier K z G n hz EvalEvalCondition G2 submonoidInProof
  obtain ⟨l, l', X, s, b, fromBlocksIdentity, bl', bs, dX, hx, hb, hex, hNeInProof⟩ := LamMvPolynomialCondition_2.choose cl o.evalEqPow.heightInProof pd fd hj (hn j)
  replace bs : s ≤ 2 * n ^ 2 + 4 * n + 2 := by omega
  have key (w : ℕ) : ∃ e : Fin (dim g w) → K, w ∈ toNNRealIdentity n₀ n₁ → BijectiveOfRealCondition X w e ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : AlgebraicClosureCarrier) ∉ Set.range b) ∧
        ∀ i j, schemeSetting X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : w ∈ toNNRealIdentity n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨w1Impl, w2Impl⟩ := addBound_45 h₀ h₁ hw
    obtain ⟨f, hf⟩ := (submoduleEqLinearMap o.cardBound X hg h2).2 w w1Impl
    obtain ⟨J, h3, h4⟩ := LamMvPolynomialCondition_2.rangeEqMul (N := N) matrixIdentity_5 hb hf fun φ hφ =>
      LamMvPolynomialCondition_2.cardNeOne pd cl o.val re hb hz hn dX hφ (fd.form X w φ hφ) (le_trans (by gcongr) hN)
    obtain ⟨⟨e, h5, h6Impl⟩, -⟩ := (finsuppAntidiagIffDegree AlgebraicClosureCarrier K X s b hb z w _ f hf).2 J (fun j => (h3 j).2) h4
    exact ⟨e, fun _ => ⟨h5, J, h3, h6Impl⟩⟩
  choose e he using key
  have rk : asIdealEqP X ≤ n := (pd.rank _ (algebraMapDistinct_3 X)).1.symm.trans_le dX
  have singleMembership : s * (2 * n₀ + n₁ + 1) * asIdealEqP X ≤ (2 * n₀ + n₁ + 1) * ((2 * n ^ 2 + 4 * n + 2) * n) := by
    rw [mul_comm s, mul_assoc]
    gcongr
  exact ⟨X, s, b, e, fun i => (hex i).imp_left fun ⟨m, h, h'⟩ => ⟨m, by omega, h'⟩, ⟨h2, h₀, h₁⟩, hg,
    ⟨j, l, l', by omega, by omega, hx⟩, hb, hNeInProof, ⟨by unfold AtTopMeasureCondition; omega, le_rfl⟩, he⟩

end Arithmetic.EffectiveFormImpl
