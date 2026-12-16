module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.ResidueBoxProfiles.ShiftedFamilyCores.SysCone
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.DifferentialEqAevalAeval
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
namespace LocHeadConsTheory

theorem submoduleCondition_12 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : σ → MixedSampleSpace → ZMod m}
    {V : σ → MixedSampleSpace → ℤ} (h : SubmoduleCondition_2 τ E V) (hτ : τ ≤ τ') : SubmoduleCondition_2 τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

theorem fIdentity_13 {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

def zMod_100 {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

def zMod_105 {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]


theorem leSelfPow (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {q HsImpl : ℕ} [NeZero q] (hR : SubmoduleZModCondition_3 ω S n V q HsImpl) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCondition_2 w ω S G n V := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, primeInProof_32⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩ := id hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hZeroLocusDistinct : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSLeSubmoduleCompletion
  have hG : (100 : ℝ) ≤ G := hS.trans hZeroLocusDistinct
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hNeInProof : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.expLeAdd
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hSumNonnegIdentity_6 : HsImpl ≠ 0 := by
    rintro rfl
    exact (primeInProof_32 P₀ hP₀).1 (dvd_zero _)
  have hLocEqBy_2 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have hLocEqBy_3 : Loc (V 1) := by
    have hL := ((hLocEqBy_2.locInProof g).evalEqZero hLocEqBy_2).comp fun p : ℤ × ℤ => (p.1 - p.2) / (HsImpl : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pairVariables] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast hSumNonnegIdentity_6)]
  have hloc : ∀ α, Loc (V α) := by
    intro α
    fin_cases α
    · exact hLocEqBy_2
    · exact hLocEqBy_3
  have hab : ∀ α, MeasurableCondition n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have hbdImpl : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : MeasurableConditionCardCondition ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, hbdImpl⟩, hcard, hn⟩
  have hEx : ∀ P ∈ ω.S, ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := (primeInProof_32 P hP).2
    exact ⟨E, hE⟩
  choose! E hE using hEx
  have homogeneousComponentMemMove := PairMemDomUpperData.FamilyCondition.move hst hloc h g
  obtain ⟨y, f, hy, rEqZero, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, hHFInProof_3, hHFInProof_5, hHFInProof_4⟩ := homogeneousComponentMemMove
  have hExpBound_9 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul w.bGt (1 / 2 : ℝ≥0)
  have hSmulIdentity_2 := hy₂.smul w.bGt (1 / 2 : ℝ≥0)
  rw [hExpBound_9] at hyh hSmulIdentity_2
  have frameInProof_2 : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have hPowEqPowLePowRight_5 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans hSLeSubmoduleCompletion
  have hValueNonneg_27 : G ^ 10 ≤ ω.Λ := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, hzmImpl⟩ := isRatLeDist w.bGt ω (S := G) (δ := G⁻¹) hG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) hValueNonneg_27 hyh hSmulIdentity_2
  have hb : MeasurableCondition n (sysInProof a c) := measurableCondition_17 ha hc
  have hbSImpl : ∀ m μ, ((sysInProof a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [sysInProof, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have primeFactorsInProof_6 : lamInProof ω S n (fun _ => ![sysInProof a c, sysInProof a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact hbSImpl m μ
  have inlInProof_57 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have hτ1 : 3 * rankLeMinpoly S ≤ 1 := by
    have : rankLeMinpoly S ≤ 1 / 100 := by
      unfold rankLeMinpoly
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have frameInProof_17 : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hSLeSubmoduleCompletion)
  have finsuppSingle_53 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have hPowEqPowLePowOfLeOne_2 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.A.reduceFiltration P z) (w.lNeCard P n ![sysInProof a c, sysInProof a c] (E P)) ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP hzPImpl
    have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    have numInProof_6 := hE P hP
    set E₀ := E P 0 with distInProof_12
    set E₁ := E P 1 with hCoeffMemExpBound
    have hFIdentityIdentity : E P = ![E₀, E₁] := fIdentity_13 _
    have squarefreeInProof_10 : IsUniformLocal fun o α => ![E₀, E₁] α o := by rw [← hFIdentityIdentity]; exact numInProof_6.1
    have hunit : IsUnit ((HsImpl : ℕ) : ZMod ((P : ℕ) ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd P.2).2 (primeInProof_32 P hP).1).symm
    set β := hunit.unit with hAddIdentity_9
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = (HsImpl : ZMod ((P : ℕ) ^ n)) := hunit.unit_spec
    set schemeIdealSheafData_4 : MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with markedIdealWithBoundarySame_5
    have d1 : dist (w.A.reduceFiltration P y) (w.lNeCard P n ![a, c] ![E₀, schemeIdealSheafData_4]) ≤ f P := by
      rw [zModIdentity_47 w naturalInProof_35 ha hc (fun m μ => hca m μ) squarefreeInProof_10 β 1, ← hFIdentityIdentity]
      exact hfy P hP (E P) numInProof_6
    set G' : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun α => moveVar g (E P α) with hG'
    have hIsHomogeneousIdentity : SubmoduleCondition_2 (rankLeMinpoly S) G' (fun α => moveVar g (V α)) := submoduleConditionGtLoc_2 numInProof_6 hloc g
    have hHFInProof_2 := hHFInProof_4 P hP G' hIsHomogeneousIdentity
    set F' : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := ![schemeIdealSheafData_4, fun o => -E₁ o] with hF'
    have hByIdentity_43 : IsUniformLocal fun o α => F' α o := by
      have h1 := squarefreeInProof_10.comp (uniqueApplySymmApply (zMod_100 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, moveVar g (V 0) o = V 0 o + (HsImpl : ℤ) * V 1 o := fun o => congrFun hg0 o
    have hIdealInclusionIdentity_2 : ∀ o, moveVar g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, eventProbability (fun o => G' α o ≠ F' α o) ≤ 3 * rankLeMinpoly S := by
      have hv0Impl := hIsHomogeneousIdentity.2 0
      have hv1 := hIsHomogeneousIdentity.2 1
      have he0 := numInProof_6.2 0
      have he1 := numInProof_6.2 1
      intro α
      fin_cases α
      · have hsub := (InjInjectivePadicValNatData.addBound_5 (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ submoduleInProof_2 _ (moveVar g (V 0)) o)
          (C := fun o => E P 0 o ≠ submoduleInProof_2 _ (V 0) o ∨ E P 1 o ≠ submoduleInProof_2 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [submoduleInProof_2, hvm, hF', markedIdealWithBoundarySame_5, Matrix.cons_val_zero] at h2 h3 ⊢
            rw [show E₀ o = _ from h2, show E₁ o = _ from h3, hβ]
            push_cast
            ring).trans (add_le_add le_rfl (InjInjectivePadicValNatData.addBound_5 fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (InjInjectivePadicValNatData.addBound_5 (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ submoduleInProof_2 _ (moveVar g (V 1)) o)
          (C := fun o => E P 1 o ≠ submoduleInProof_2 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [submoduleInProof_2, hIdealInclusionIdentity_2, hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h3 ⊢
            rw [show E₁ o = _ from h3]
            push_cast
            ring)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have hDistEqBy_14 : dist (w.lNeCard P n ![a, c] G') (w.lNeCard P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have hLogLeS : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.distLeCard P hab hbdImpl hIsHomogeneousIdentity.1 hByIdentity_43 (τ' := 3 * rankLeMinpoly S) (by linarith) hτ1 hpr
      have hk := mulLePow_5 (τ' := 3 * rankLeMinpoly S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) hLogLeS (hn P hP)
      have hκ : 0 ≤ toFunToLex (3 * rankLeMinpoly S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * toFunToLex (3 * rankLeMinpoly S) (n * Real.log P) ≤
          4 * S * S * toFunToLex (3 * rankLeMinpoly S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * toFunToLex (3 * rankLeMinpoly S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have hPowEqLeRfl : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have hHFInProof : w.lNeCard P n ![a, c] F' = w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4] := by
      have hs := zModIdentity_47 w naturalInProof_35 ha hc (fun m μ => hca m μ) hByIdentity_43 β 1
      have hfunImpl : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * schemeIdealSheafData_4 o) = E₀ := by
        funext o
        simp only [markedIdealWithBoundarySame_5]
        ring
      rw [hfunImpl] at hs
      rw [hF', ← hs, unfoldSpanIdentityEq_2 w naturalInProof_35]
    have d2 : dist (w.A.reduceFiltration P y₂) (w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← hHFInProof]
      exact (dist_triangle _ _ _).trans (add_le_add hHFInProof_2 hDistEqBy_14)
    have hScIdentity_7 : IsUniformLocal fun o α => ![E₀, schemeIdealSheafData_4] α o := by
      have h1 := squarefreeInProof_10.comp (uniqueApplySymmApply (zMod_105 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have spanUniv_33 := measurableConditionFinCasesGe w naturalInProof_35 ha hc hScIdentity_7
    have hT : w.lNeCard P n ![sysInProof a c, sysInProof a c] (E P) =
        w.lNeCard P n ![sysInProof a c, sysInProof a c] ![E₀, schemeIdealSheafData_4] := by
      rw [hFIdentityIdentity, zModIdentity_47 w naturalInProof_35 hb hb (fun _ _ => le_rfl) squarefreeInProof_10 β 1]
    rw [hT, ← spanUniv_33]
    calc dist (w.A.reduceFiltration P z) ((1 / 2 : ℝ≥0) • w.lNeCard P n ![a, c] ![E₀, schemeIdealSheafData_4] ⊞₂
          (1 / 2 : ℝ≥0) • w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4])
        ≤ dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.lNeCard P n ![a, c] ![E₀, schemeIdealSheafData_4] ⊞₂ (1 / 2 : ℝ≥0) • w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.lNeCard P n ![a, c] ![E₀, schemeIdealSheafData_4]) +
          dist (w.A.reduceFiltration P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4])) :=
          add_le_add hzPImpl (distBound _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.A.reduceFiltration P y) (w.lNeCard P n ![a, c] ![E₀, schemeIdealSheafData_4]) +
          1 / 2 * dist (w.A.reduceFiltration P y₂) (w.lNeCard P n ![c, a] ![E₀, schemeIdealSheafData_4])) := by
          rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, RadialMetricAction.distIdentity, hExpBound_9]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have hDivNonnegIdentity_2 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := rEqZero P
    have := hHFInProof_3 P
    positivity
  have hgeImpl : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have toExtInProof_20 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P =>
      dist (w.A.reduceFiltration P z) (w.lNeCard P n ((fun _ => ![sysInProof a c, sysInProof a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hzmImpl frameInProof_17 fun P hP hzPImpl => key P hP hzPImpl.1
  have hSubmoduleConditionIdentity_3 : ∀ P ∈ ω.S, SubmoduleCondition_2 (4 * rankLeMinpoly S) (E P) V := fun P hP => submoduleCondition_12 (hE P hP) (by linarith)
  have hfin := w.oneDivLeOneDivOfLeSqrtLog hreg primeFactorsInProof_6 hz toExtInProof_20 E hSubmoduleConditionIdentity_3 hDivNonnegIdentity_2 (by linarith) hgeImpl aevalInProof_80
  refine hfin.mono ?_ ?_
  · have hLogNonneg : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h1 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
    have h2 : (10 : ℝ) ^ 4 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      have h3 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith


end LocHeadConsTheory
end ZeroFreeHalfPlane
