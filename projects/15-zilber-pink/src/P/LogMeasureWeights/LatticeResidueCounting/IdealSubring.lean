module
public import P.LogMeasureWeights.LatticeResidueCounting.ToNNRealValuationCondition
public import P.LogMeasureWeights.LatticeResidueCounting.CardAlgebraMap
public import P.LogMeasureWeights.LatticeResidueCounting.DistLePow
public import P.LogMeasureWeights.LatticeResidueCounting.AddBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.SqSumLeCardMulSumSqExpectEqSumDivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem cardLeSqrt_5 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem idealSubring {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ}
    {ζ : ℝ} (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal (pairVariables (E 0) (E 1)))
    {G : Subgroup mixedRenamingGroup} [Fintype G] {ε₁ δ' δ η specCommRingCat_9 ζ' : ℝ}
    (F : GeneralPositionImpl.SubmoduleZModLamOnePointData (w.sys P h7) n (E 0) (T.submoduleZMod_23 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.cardInProof_6 Y N') G
      (T.zMod_49 β P n (w.cardInProof_9 Y S) k) (w.subfieldInProof_6 β (H' := w.cardInProof_9 Y S)) (w.reprInProof β (H' := w.cardInProof_9 Y S))
      (T.reprInProof_3 β P (H' := w.cardInProof_9 Y S)) (T.idealInProof P n) (T.subringInProof β N') ε₁ δ' δ S η specCommRingCat_9 ζ' (1 / (w.cardInProof_9 Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.cardInProof_9 Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (logMax_18 : ∀ b : Bool × (w.D → Fin (w.cardInProof_9 Y S)),
      NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (flagInProof : ∀ b : Bool × (w.D → Fin (w.cardInProof_9 Y S)), T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0)
    (sqrtInProof_26 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.cardInProof_9 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (realInProof_122 : (k : ℝ) * (k + 1) / w.cardInProof_9 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.cardInProof_9 Y S))) × G =>
        ¬ (T.sqrtCard β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).ValuationCondition P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.cardInProof_9 Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.cardInProof_9 Y S))) × G,
        if (T.sqrtCard β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).ValuationCondition P then
          dist ((T.sqrtCard β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof x).logSqrt P
              (w.A.res P) (w.derivationInProof.lNeCard P n ![om, om] E))
            (w.derivationInProof.lNeCard P n ![ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, ZeroFreeHalfPlane.toNNRealInProof_3 e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.cardInProof_9 Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.cardInProof_9 Y S with hHImpl
  set rangeNatDegree_2 := T.sqrtCard (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ logMax_18 flagInProof with hDx
  set SubalgebraFinrankCondition : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    InjectiveClsCondition (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G) (GeneralPositionImpl.onePointSubfield_4 (P : ℕ) (T.zMod_49 β P n H' k)) x
    with hcompG
  have hValuationConditionIdentity_5 : ∀ x, SubalgebraFinrankCondition x → (rangeNatDegree_2 x).ValuationCondition P := fun x hx =>
    (T.sqrtCardIffGeneralPosition β hY hN hD hk hθ hθ₁ logMax_18 flagInProof hIn hP hn F.lifts.off x).2
      (by rw [T.injectiveSubfieldEqX β hk hx]; exact hx)
  have hSmoothHypersurfacesEqIdx := GeneralPositionImpl.addBound_83 (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.zMod_36
  have hcardpos : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hq0Impl : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hq1Impl : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right hq0Impl hS2
      _ ≤ S⁻¹ ^ 8 / 2 := realInProof_122
  have hUnivGtCard : ((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine hSmoothHypersurfacesEqIdx.trans (le_of_eq ?_)
    rw [mul_one_div]
  have hRootsEqMultiset_2 : ((Finset.univ.filter fun x => ¬ (rangeNatDegree_2 x).ValuationCondition P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (hValuationConditionIdentity_5 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (rangeNatDegree_2 x).ValuationCondition P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right hRootsEqMultiset_2 hcardpos.le
      _ ≤ (k : ℝ) * (k + 1) / H' := hUnivGtCard
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.hNBound
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.valuePos; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : MeasurableCondition n om := ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory.measurableCondition_4 F.hyps.of_applyInProof hi₀
    have hst := ZeroFreeHalfPlane.ToNNRealZeroKPosTheory.measurableConditionToNNReal F.hyps
    set spanRangeSys := spanRange (w.sys P h7) n (ZeroFreeHalfPlane.AeOfAllMinLtIffTheory.toNNRealLam t ((k : ℝ) * t) e om) (E 0) ⊞₂
      spanRange (w.sys P h7) n (ZeroFreeHalfPlane.AeOfAllMinLtIffTheory.toNNRealInProof_7 e om) (T.submoduleZMod_23 P n (E 1)) with sysInProof_2
    have hConeIdentity_2 : w.derivationInProof.lNeCard P n ![ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, ZeroFreeHalfPlane.toNNRealInProof_3 e om] E =
        (w.core P).evalEqZero_2 spanRangeSys := by
      rw [T.derivationEqCore h7 hIn hP hn hst.1 hst.2 hE, sysInProof_2, (w.core P).coneIdentityMatrixEq]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (submoduleUniv (P : ℕ) (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G)
          (GeneralPositionImpl.toNNRealInProof_8 (w.sys P h7) n om (E 0) (T.submoduleZMod_23 P n (E 1)) t e (w.cardInProof_6 Y N') G (T.subringInProof β N' ∘ w.subfieldInProof_6 β))
            y).ringHomBound ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) spanRangeSys with hd
    have hstepImpl : ∀ x, (rangeNatDegree_2 x).ValuationCondition P → dist ((rangeNatDegree_2 x).logSqrt P (w.A.res P) (w.derivationInProof.lNeCard P n ![om, om] E))
        (w.derivationInProof.lNeCard P n ![ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, ZeroFreeHalfPlane.toNNRealInProof_3 e om] E) =
          d (T.injectiveSubfield β hk x) := by
      intro x hx
      rw [hDx, T.toNNRealValuationCondition β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ logMax_18 flagInProof x hx, hConeIdentity_2,
        (w.core P).isometryInProof.dist_eq]
    have hNonZeroDivisorsDistinct : ∀ y, d y ≤ 20 * S ^ 2 := fun y => GeneralPositionImpl.distLePow_5 F y
    have hd0Impl : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have hValueNonneg_28 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have htermImpl : ∀ x, (if (rangeNatDegree_2 x).ValuationCondition P then dist ((rangeNatDegree_2 x).logSqrt P (w.A.res P) (w.derivationInProof.lNeCard P n ![om, om] E))
        (w.derivationInProof.lNeCard P n ![ZeroFreeHalfPlane.toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, ZeroFreeHalfPlane.toNNRealInProof_3 e om] E) else 0) ≤
        (if SubalgebraFinrankCondition x then d x else 0) + (if SubalgebraFinrankCondition x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (rangeNatDegree_2 x).ValuationCondition P <;> by_cases hx : SubalgebraFinrankCondition x
      · rw [if_pos hg, if_pos hx, if_pos hx, hstepImpl x hg, T.injectiveSubfieldEqX β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, hstepImpl x hg, zero_add]; exact hNonZeroDivisorsDistinct _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact hd0Impl x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact hValueNonneg_28
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => htermImpl x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if SubalgebraFinrankCondition x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have polynomialPadicAlgCl_2 := GeneralPositionImpl.distLePow_7 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at polynomialPadicAlgCl_2
    have hj := cardLeSqrt_5 (fun x => if SubalgebraFinrankCondition x then d x else 0)
      (fun x => by by_cases hx : SubalgebraFinrankCondition x <;> simp only [hx, if_true, if_false] <;> [exact hd0Impl x; exact le_rfl])
    have hsq : ∀ x, (if SubalgebraFinrankCondition x then d x else 0) ^ 2 = if SubalgebraFinrankCondition x then d x ^ 2 else 0 := fun x => by
      by_cases hx : SubalgebraFinrankCondition x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if SubalgebraFinrankCondition x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans sqrtInProof_26)
      rw [← e1]
      exact polynomialPadicAlgCl_2
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hUnivGtCard hValueNonneg_28
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := realInProof_122
    calc _ ≤ ((∑ x, if SubalgebraFinrankCondition x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum hcardpos.le
      _ = (∑ x, if SubalgebraFinrankCondition x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.SqSumLeCardMulSumSqExpectEqSumDivTheory
