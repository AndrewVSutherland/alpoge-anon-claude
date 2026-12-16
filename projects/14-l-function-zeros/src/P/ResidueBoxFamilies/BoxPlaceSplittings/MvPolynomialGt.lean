module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.MvPolynomialZMod
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.BoxPlaceSplittings.PowIdentityLogBoundLe
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.ActCoeIcoTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory ArtinLSeries.BoxShearEstimates.BoxStTheory

section boxInProof_35

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem logInProof_102 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {M : ℕ} [NeZero M] (hLogLePow_14 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc M b) : distLeAdd J.toNeZeroSubmoduleZModDigitsData.toFamImpl sc.T 8 (ResidueFamilyEstimates.oneInProof sc 1) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hMulBound_26 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hTT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := ResidueFamilyEstimates.famGtCard (σ := Unit) hT (by simpa using hMulBound_26) (Q := fun _ => M) (fun _ => hLogLePow_14)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using hLogLePow_14.trans hTT)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : MixedSampleSpace → ZMod M, IsUniformLocal Z → IsUniformLocal (f ∘ Z) := fun Z hZImpl => hZImpl.comp (FamilyOperations.uniqueApplySymmApply f)
  have hpr' : eventProbability (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 hpr'
  have hY : ∀ Z : MixedSampleSpace → ZMod M,
      (FamImpl.productSubmodules fun _ : Unit => J.toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (f ∘ Z) = J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y Z := by
    intro Z
    show boxSum Finset.univ (fun α : Unit => J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => (f ∘ Z) o α) = _
    rw [LevelLift.spanIdentity_9 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem aevalIffFam {Γ : Type} [Fintype Γ] (S : ℝ) : distLeAdd (aevalIff : FamImpl w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [aevalIff]

theorem foldrAevalIff_2 {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (FamImpl w Γ)) (h : ∀ y ∈ l, distLeAdd y S Λ e) :
    distLeAdd (l.foldr add aevalIff) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using aevalIffFam (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := hXDist_2 (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem cardInProof_101 {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → FamImpl w Γ)
    (h : ∀ i, distLeAdd (F i) S Λ e) : distLeAdd (sumLeMul_3 F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := foldrAevalIff_2 (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [sumLeMul_3, Finset.length_toList] using this

end boxInProof_35

theorem mvPolynomialGt_24 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q)
    (ha2Impl : a ≤ 2) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (logMatrix : ∀ α, Real.log (e.matrixInProof_10 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α))
    (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) {y : FamImpl w (Box (e.matrixInProof_10 a q))} {δ : ℝ}
    (h : Le (fun b c => mvPolynomialInProof_92 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π))
        ((Equiv.ofBijective _ (bijectiveInProof_2 e fixInProof_2 wi)).symm (zMod_2 (e.ex a wi b) (e.ex a wi c))))
      (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)) y δ) :
    Le (fun b c => mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c))
      (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)) y
      (δ + ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, hPowIdentity_984, hPowEqBy_35, hymImpl, hLogEqBy_17⟩ := powIdentity_165 sc hT
  have hq1Impl : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card rInProof_4 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : distLeAdd (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card rInProof_4 * 8)
      (Fintype.card Pl * (ResidueFamilyEstimates.oneInProof sc 1 + ResidueFamilyEstimates.oneInProof sc 1) + Fintype.card rInProof_4 * ResidueFamilyEstimates.oneInProof sc 1) :=
    hXDist_2 (cardInProof_101 _ fun π => hXDist_2 (comapSubmodule_4 _ (logInProof_102 hT (logMatrix _) (J' (e.up π))))
        (comapSubmodule_4 _ (logInProof_102 hT (hLogLePow_11 _) (famZMod_32 π))))
      (cardInProof_101 _ fun i => comapSubmodule_4 _ (logInProof_102 hT (logMatrix _) (J' (e (Sum.inr i)))))
  have hagreeImpl : ∀ (b : Box (e.matrixInProof_10 a Q)) (c : Box (e.matrixInProof_10 a q)), (∀ π, e.boxInProof_2 a b π + e.boxInProof_2 a c π < Q (e.lo π)) →
      mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c) =
        mvPolynomialInProof_92 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π))
          ((Equiv.ofBijective _ (bijectiveInProof_2 e fixInProof_2 wi)).symm (zMod_2 (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := mvPolynomialZMod_4 e ha fixInProof_2 hq1Impl wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (bijectiveInProof_2 e fixInProof_2 wi))).2 hs.symm, mvPolynomialIdentity_52]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π)) = 0 := by
      funext π; simp
    rw [h0, bIdentity_3]
  have hUnivGtGood : ∀ π, ((Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) =>
      Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := fixInProof_2.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.matrixInProof_10 a Q (e.lo π) = M' := by rw [matrixIdentity_190 e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have hNLeAdd : n' ≤ M' := by
      have := hq1Impl (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.matrixInProof_10 a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold InjectiveElimCondition.boxInProof_2 at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hSLeUniv : ∀ v : ZMod (e.matrixInProof_10 a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π) = v).card * e.matrixInProof_10 a Q (e.lo π) =
          Fintype.card (Box (e.matrixInProof_10 a Q)) := by
      intro v
      have := projInProof_2 (Q := e.matrixInProof_10 a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have hcardB : (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π) ∈ V).card * e.matrixInProof_10 a Q (e.lo π) =
        V.card * Fintype.card (Box (e.matrixInProof_10 a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.matrixInProof_10 a Q))) (fun v hvImpl => by
        rw [← hSLeUniv v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hvImpl, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.matrixInProof_10 a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v hvImpl
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at hvImpl
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨hvImpl, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self hNLeAdd] using this
    have hLtOfLtOfLeIdentity_31 : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := by rw [← hPowEqBy_35]; positivity
    have hPosOfNeZeroIdentity := hQ (e.lo π)
    rw [hn', hM'] at hPosOfNeZeroIdentity
    push_cast at hPosOfNeZeroIdentity
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have hLogBound_39 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [hPosOfNeZeroIdentity]) ha'
    calc ((Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.matrixInProof_10 a Q)) / M' := by
          rw [eq_div_iff hLtOfLtOfLeIdentity_31.ne', ← hmM]; exact_mod_cast hcardB
      _ ≤ n' * Fintype.card (Box (e.matrixInProof_10 a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) := by
          rw [div_le_iff₀ hLtOfLtOfLeIdentity_31]
          calc (n' : ℝ) * Fintype.card (Box (e.matrixInProof_10 a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ hExpBound_10.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card rInProof_4) : (0 : ℝ) ≤ _)]
    linarith [hσ, hymImpl]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hCardEqBy_154 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← hPowEqBy_35, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine actInProof (actInProof_9 (act' := fun b c => mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => bijectiveGtMvPolynomial e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) =>
            Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.matrixInProof_10 a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [hagreeImpl p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := zModValLtLt e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) =>
            Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.matrixInProof_10 a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.matrixInProof_10 a Q) => Q (e.lo π) < e.boxInProof_2 a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.matrixInProof_10 a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ hMap_292 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrixInProof_10 a Q)) * Fintype.card (Box (e.matrixInProof_10 a q)) := by
          gcongr with π
          exact hUnivGtGood π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.matrixInProof_10 a Q)) * Fintype.card (Box (e.matrixInProof_10 a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.matrixInProof_10 a Q)) * Fintype.card (Box (e.matrixInProof_10 a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with hMEqAdd
    set z : ℝ := y⁻¹ with ratFunc_83
    have hz0Impl : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have hz1Impl : z ≤ 1 / 51 := by rw [ratFunc_83, one_div]; exact inv_anti₀ (by norm_num) hPowIdentity_984
    have hLogEqBy_7 : ResidueFamilyEstimates.oneInProof sc 1 = z ^ 3 := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [← hPowEqBy_35, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, ratFunc_83, inv_pow]
    have hκ : toFunToLex (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have ltTransPolynomialIdentityLt : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul hz0Impl,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hzT : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← hPowEqBy_35]
        have hAckEqAckLeAck : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [hAckEqAckLeAck]
        exact pow_le_pow_of_le_one hz0Impl (by linarith) (by norm_num)
      unfold toFunToLex
      rw [ltTransPolynomialIdentityLt]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hzT, pow_nonneg hz0Impl 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have subringIdentity_57 : m ≤ y := hσ.trans hymImpl
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have hs2Impl : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have hPowEqBy_489 : z ^ 33 ≤ z ^ 3 / 51 := by
      have hPowBound_74 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one hz0Impl (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have realInProof_62 : 8 * m * toFunToLex (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left hPowEqBy_489 hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have mulRightInProof : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [hs2Impl]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg hz0Impl 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 hz0Impl) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [mulRightInProof, h1, h2, h3]
    have hOneLeMul_6 : (Fintype.card Pl : ℝ) * (ResidueFamilyEstimates.oneInProof sc 1 + ResidueFamilyEstimates.oneInProof sc 1) + Fintype.card rInProof_4 * ResidueFamilyEstimates.oneInProof sc 1 =
        m * z ^ 3 := by rw [hLogEqBy_7, hcard]; ring
    have hCardIdentity_56 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card rInProof_4 * 8) * toFunToLex (z ^ 88) sc.T =
        8 * m * toFunToLex (z ^ 88) sc.T := by rw [hcard]; ring
    have he2Impl : ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [hLogEqBy_17]
    linarith [hOneLeMul_6, hCardIdentity_56, realInProof_62, hfin, he2Impl]

end ArtinLSeries.BoxShearEstimates.BoxStTheory.ActCoeIcoTheory
