module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.CardBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.DistBoundRep
public import P.GaloisPrimeEstimates.ResidueCoordinates.OneLeRecInl
public import P.GaloisPrimeEstimates.ResidueCoordinates.EvalEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def idealQuotient_4 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : expIdentity D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lieLeNorm b x), elimInProof_10 Ω x)

theorem submoduleExpIdentity_19 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : BasisOneLeCardLeHouseData b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hRingHomIdentity_2 : 𝔫 ≠ ⊥) (hIdealBound : 𝔫 ≤ Ideal.span {π}) {recInl : ℝ}
    (idealAbsNorm_16 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ recInl) (hOneLeRecInl : 1 ≤ recInl) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (numberFieldHouse_3 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (mvPowerSeriesPderiv : 1 ≤ Ω)
    {q MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero q] [NeZero MvPolynomialIsHomogeneousCondition_2] {X'' : MixedSampleSpace → expIdentity D q} {Y₀ : MixedSampleSpace → expIdentity D MvPolynomialIsHomogeneousCondition_2} (hU : IsUniformLocal (pairVariables X'' Y₀)) :
    let X : MixedSampleSpace → expIdentity D q := fun ω => X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * MvPolynomialIsHomogeneousCondition_2 / q + R * ((Ω : ℝ) + recInl) / MvPolynomialIsHomogeneousCondition_2 + recInl / Ω)
    ∃ (C : MixedSampleSpace → ℕ) (Y' : MixedSampleSpace → expIdentity D MvPolynomialIsHomogeneousCondition_2), IsDeterminedBy C (pairVariables X'' Y₀) ∧ Indep C X'' ∧ IsDeterminedBy Y' (pairVariables X Y₀) ∧
      IsDeterminedBy Y₀ (pairVariables X Y') ∧ IsUniformLocal (pairVariables X Y') ∧
      ∃ (f : expIdentity D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 → expIdentity D q × ℕ),
        eventProbability (fun ω => f (X'' ω, C ω) ≠ (idealQuotient_4 b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        eventProbability (fun ω => g (idealQuotient_4 b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have hSpanEqBy : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) hSpanEqBy) hR
  have hq0Impl : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hPosOfNeZeroIdentity_7 : 0 < MvPolynomialIsHomogeneousCondition_2 := Nat.pos_of_ne_zero (NeZero.ne MvPolynomialIsHomogeneousCondition_2)
  have hAlgebraicIndependentGt_2 : Indep X'' Y₀ := (indepIff.1 hU).2.2
  have hXEqIndepIff : IsUniformLocal X'' := (indepIff.1 hU).1
  let e1 : expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 ≃ expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 :=
    { toFun := fun p => (p.1 - expIdentity_2 b q (π * lieLeNorm b p.2), p.2)
      invFun := fun p => (p.1 + expIdentity_2 b q (π * lieLeNorm b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hXInProof_19 : IsUniformLocal (pairVariables X Y₀) := hU.comp (uniqueApplySymmApply e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * recInl ≤ t ∧ (t : ℝ) < c * recInl + 1 :=
    ⟨⌈c * recInl⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases hMulStrictBound_3 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      EquivFunApplyExtElemTheory.oneLeRecInl hc1 (by linarith) hOneLeRecInl ht' mvPowerSeriesPderiv (by omega) hq0Impl hPosOfNeZeroIdentity_7
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      hAlgebraicIndependentGt_2.symm.mono (fun _ _ _ => rfl) (ExportDependsOnTheory.submoduleInjectiveSubmodule X''),
      ExportDependsOnTheory.submoduleInjective_2 _ _, ExportDependsOnTheory.submoduleInjective_2 _ _, hXInProof_19, fun _ => 0, fun _ => 0,
      (ExportDependsOnTheory.oneBound_8 _).trans h1, (ExportDependsOnTheory.oneBound_8 _).trans h1⟩
  obtain ⟨rep, hrep, hRepIdealBound_2⟩ := hb.idealBound_2 hRingHomIdentity_2
  have repInProof_8 : ∀ r, univSup_2 b (rep r) ≤ t := by
    intro r
    have h1 : (univSup_2 b (rep r) : ℝ) ≤ t :=
      (hRepIdealBound_2 r).trans ((mul_le_mul_of_nonneg_left idealAbsNorm_16 (by linarith)).trans ht)
    exact_mod_cast h1
  have hCardIdentity_78 : (Fintype.card (expIdentity D MvPolynomialIsHomogeneousCondition_2) : ℝ) = (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D := by
    simp [expIdentity, Fintype.card_fun, ZMod.card]
  have hExpIdentity_22 : ∀ x : expIdentity D q, ∃ (H : expIdentity D MvPolynomialIsHomogeneousCondition_2 → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : expIdentity D MvPolynomialIsHomogeneousCondition_2 ≃ Fin (Fintype.card (expIdentity D MvPolynomialIsHomogeneousCondition_2)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (EquivFunApplyExtElemTheory.IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω x y) ∧
          J (H y) = EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω x y ∧ I (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (expIdentity D MvPolynomialIsHomogeneousCondition_2) := by
    intro x
    have hg := EquivFunApplyExtElemTheory.cardIdeal_3 hb hπ hRingHomIdentity_2 hIdealBound idealAbsNorm_16 hOneLeRecInl hR numberFieldHouse_3 ht hMulStrictBound_3 (MvPolynomialIsHomogeneousCondition_2 := MvPolynomialIsHomogeneousCondition_2) x
    dsimp only at hg
    obtain ⟨hs1, hsa, hSLeUniv, hUnivGtGood⟩ := hg
    exact cardBound_122 (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω x) (EquivFunApplyExtElemTheory.IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x) hs1 hsa hSLeUniv
      (by rw [hCardIdentity_78]; exact hUnivGtGood)
  choose H I J hHe hApplyNonneg using hExpIdentity_22
  choose E hE using hHe
  let e3Impl : expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 ≃ expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 :=
    { toFun := fun p => (p.1, p.2 + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 ≃ expIdentity D q × Fin (Fintype.card (expIdentity D MvPolynomialIsHomogeneousCondition_2)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : MixedSampleSpace → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : MixedSampleSpace → expIdentity D MvPolynomialIsHomogeneousCondition_2 := fun ω => Y₀ ω + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π (X ω))
  have hW : eventProbability (fun ω => lieLeNorm b (X ω) ≠ EquivFunApplyExtElemTheory.reprInProof_4 b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * lieLeNorm b (Y₀ ω))) :=
      hAlgebraicIndependentGt_2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * lieLeNorm b (Y₀ ω)) = -(π * lieLeNorm b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, univSup_2 b (-(π * lieLeNorm b (Y₀ ω))) ≤ ⌊c ^ 3 * R * MvPolynomialIsHomogeneousCondition_2⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : univSup_2 b (-(π * lieLeNorm b (Y₀ ω))) = univSup_2 b (π * lieLeNorm b (Y₀ ω)) := by
        simp [univSup_2]
      rw [hneg]
      have h1 := hb.univSupLeNumberField π (lieLeNorm b (Y₀ ω))
      have h2 : (univSup_2 b (lieLeNorm b (Y₀ ω)) : ℝ) ≤ MvPolynomialIsHomogeneousCondition_2 := by exact_mod_cast (univSupLtQ b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (DivModUniqueSetOfOrTheory.unfoldMeasureRealMonoLe_2 ?_) (addLeCard_2 b hXEqIndepIff hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = expIdentity_3 b (X'' ω) (-(π * lieLeNorm b (Y₀ ω))) := by
      show X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)) = X'' ω + expIdentity_2 b q (-(π * lieLeNorm b (Y₀ ω)))
      rw [← expIdentityIdentity_2, ← expIdentityIdentity_2, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [EquivFunApplyExtElemTheory.reprInProof_4, sub_eq_add_neg]
  have hF : eventProbability (fun ω => ¬ (EquivFunApplyExtElemTheory.IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t (X'' ω) (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 → Prop := fun p =>
      ¬ (EquivFunApplyExtElemTheory.IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t p.1 (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := ExportDependsOnTheory.filterIdentityUnivGt hU P
    refine (le_of_eq hpr).trans ?_
    unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
    have hp1 := Fintype.card_pos (α := expIdentity D q)
    have hp2 := Fintype.card_pos (α := expIdentity D MvPolynomialIsHomogeneousCondition_2)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : expIdentity D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : expIdentity D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : expIdentity D q, (2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (expIdentity D MvPolynomialIsHomogeneousCondition_2) :=
          Finset.sum_le_sum fun x _ => hApplyNonneg x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hNpos : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hRingHomIdentity_2 (Ideal.absNorm_eq_zero_iff.1 h))
  have hOverEqArithmetic : eventProbability _ ≤ τ₀ := (DivModUniqueSetOfOrTheory.addBound_10 _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact EquivFunApplyExtElemTheory.cardLePow_2 hc1 hdc hR1 hOneLeRecInl hNpos ht ht' hMulStrictBound_3 hq0Impl hPosOfNeZeroIdentity_7))
  let f : expIdentity D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 := fun p =>
    (EquivFunApplyExtElemTheory.toNatInProof_4 (J p.1 p.2),
      expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.repInProof_4 π (lieLeNorm b p.1 - EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (EquivFunApplyExtElemTheory.toNatInProof_4 (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 → expIdentity D q × ℕ := fun p =>
    (expIdentity_2 b q (EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω p.1 + π * lieLeNorm b p.2),
      I (expIdentity_2 b q (EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω p.1 + π * lieLeNorm b p.2)) (EquivFunApplyExtElemTheory.repInProof_5 p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (DivModUniqueSetOfOrTheory.unfoldMeasureRealMonoLe_2 ?_) hOverEqArithmetic,
    le_trans (DivModUniqueSetOfOrTheory.unfoldMeasureRealMonoLe_2 ?_) hOverEqArithmetic⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have hU2Impl : IsUniformLocal (pairVariables X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (uniqueApplySymmApply Φ)
    refine (indepIff.1 hU2Impl).2.2.symm.mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.distBoundRep b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniqueApplySymmApply e1)).comp (uniqueApplySymmApply e3Impl)
  · intro ω hNeInProof
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, hJImpl, hI⟩ := hc
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := EquivFunApplyExtElemTheory.mvPolynomialEqFamBox b hπ hIdealBound hrep repInProof_8 mvPowerSeriesPderiv (X'' ω) (Y₀ ω) hw
    apply hNeInProof
    show (EquivFunApplyExtElemTheory.toNatInProof_4 (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.repInProof_4 π (lieLeNorm b (X'' ω) -
        EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (EquivFunApplyExtElemTheory.toNatInProof_4 (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (idealQuotient_4 b 𝔫 Ω (X ω), Y' ω)
    rw [hJImpl]
    exact Prod.ext prodEqMul maxLeMaxRightMap.symm
  · intro ω hNeInProof
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, hJImpl, hI⟩ := hc
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := EquivFunApplyExtElemTheory.mvPolynomialEqFamBox b hπ hIdealBound hrep repInProof_8 mvPowerSeriesPderiv (X'' ω) (Y₀ ω) hw
    apply hNeInProof
    have hY' : Y' ω = expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 (EquivFunApplyExtElemTheory.repInProof_4 π (lieLeNorm b (X'' ω) -
        EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (EquivFunApplyExtElemTheory.toNatInProof_4 (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := maxLeMaxRightMap
    have hr : idealQuotient_4 b 𝔫 Ω (X ω) = EquivFunApplyExtElemTheory.toNatInProof_4 (EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω)) := prodEqMul.symm
    have hx : expIdentity_2 b q (EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (idealQuotient_4 b 𝔫 Ω (X ω)) + π * lieLeNorm b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact modelInProof hgd
    have hl : EquivFunApplyExtElemTheory.repInProof_5 (idealQuotient_4 b 𝔫 Ω (X ω)) = EquivFunApplyExtElemTheory.famBox_2 b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (expIdentity_2 b q (EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (idealQuotient_4 b 𝔫 Ω (X ω)) + π * lieLeNorm b (Y' ω)),
      I (expIdentity_2 b q (EquivFunApplyExtElemTheory.distBound_6 b 𝔫 rep Ω (idealQuotient_4 b 𝔫 Ω (X ω)) + π * lieLeNorm b (Y' ω)))
        (EquivFunApplyExtElemTheory.repInProof_5 (idealQuotient_4 b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end ZeroFreeHalfPlane.Field
