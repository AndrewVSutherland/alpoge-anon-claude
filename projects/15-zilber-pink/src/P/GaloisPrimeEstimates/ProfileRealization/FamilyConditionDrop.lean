module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.InstNeZeroElim
import P.GaloisPrimeEstimates.ProfileRealization.AlgebraMapLePow
import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
import P.GaloisPrimeEstimates.ProfileRealization.IsRatLeSqrt
import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix
import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem PairMemDomUpperData.FamilyCondition.drop {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L}
    {V' : σ' → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.lamInProof ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (E' : σ' → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      w.SubmoduleCondition_2 P n (rankLeMinpoly S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (pairVariables (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.FamilyCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.FamilyCondition ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, hG1Impl, hScEqLeTrans, hPowEqInvMulCancel, frameInProof_2, hFramePowPos, hMulBound_25, invAnti⟩ := powPos_4 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.algebraMapInProof ≤ S := le_trans (le_self_pow₀ (by linarith [w.algebraMapInProof_5.hundred]) (by norm_num)) hreg.2.2
  have rangeConst : w.algebraMapInProof ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, rEqZero, hfe, hfy⟩ := h
  have locInProof_65 : Loc (fun o α => V α o) := Loc.productSubmodules ha.1
  have hLeAddLeftIdentity_2 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have inlInr : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowEqLeTrans_27 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, hDepGtIdentity⟩ := w.isRatLeSqrt_2 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hScEqLeTrans rangeConst hPowEqInvMulCancel
    (by linarith) (R := S ^ 3) (B := B) frameInProof_2 (by linarith) locInProof_65 hy inlInr (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) invAnti
  choose! E E' hEE using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := ZeroFreeHalfPlane.Field.QuantitativeImpl.algebraMapLePow w hS hc hG1Impl hreg.1.2.2.1 hN2; linarith)
  have inlInProof_57 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
  have nonnegativeInProof_9 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.oneDivLeOneDivOfLeSqrtLog hreg ha hu' nonnegativeInProof_9 E (fun P hP => ?_) rEqZero (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := hEE P hP
    exact ⟨(indepGt_11 hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hDepGtIdentity hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    obtain ⟨hH, hi⟩ := hEE P hP
    obtain ⟨hst, hbdImpl, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, MeasurableCondition n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have hAnalyticOnNhdEqIsOpenBall : w.SubmoduleCondition_2 P n (rankLeMinpoly S) (E P) V := ⟨(indepGt_11 hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have hLamBound_3 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hbdImpl α i μ)
    have hτ1 : rankLeMinpoly S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : rankLeMinpoly S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have hmcImpl : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
        w.derivationInProof.lNeCard P n m F = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.derivationInProof.coreIdentity_3 h7 n m F
    set WithZeroAlgebraicClosureTheory : MixedSampleSpace → σ → 𝓞 L := fun o α => V α o with hVjImpl
    set xa := Cone.lNeCard (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.lNeCard (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : projFixedByStabilizer WithZeroAlgebraicClosureTheory xj = projFixedByStabilizer WithZeroAlgebraicClosureTheory xa := coneIdentity_16 (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) :=
      ZeroFreeHalfPlane.Field.QuantitativeImpl.distLeCard_4 (w.sys P h7) w hst hLamBound_3 ha.1 inlInProof_57 hτ1 hAnalyticOnNhdEqIsOpenBall
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [hmcImpl] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have hValueNonneg_22 : 0 ≤ toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have hn0Impl : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := mulLePow_5 hS (by positivity) (by linarith) hn0Impl hnl
    have hE := sqrtLePow_4 hS hLeAddLeftIdentity_2 hk
    rw [hmcImpl]
    calc dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 xa)
        ≤ dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa)) +
            dist ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa)) ((w.core P).evalEqZero_2 xa) := dist_triangle _ _ _
      _ = dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xj)) + dist xa (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa) := by
          rw [h2, (w.core P).isometryInProof.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem PairMemDomUpperData.FamilyCondition.zModBound_6 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ha : w.lamInProof ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.FamilyCondition ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (projFixedByStabilizer (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V →
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, hG1Impl, hScEqLeTrans, hPowEqInvMulCancel, frameInProof_2, hFramePowPos, hMulBound_25, invAnti⟩ := powPos_4 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.algebraMapInProof ≤ S := le_trans (le_self_pow₀ (by linarith [w.algebraMapInProof_5.hundred]) (by norm_num)) hreg.2.2
  have rangeConst : w.algebraMapInProof ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, rEqZero, hfe, hfy⟩ := h
  have locInProof_65 : Loc (fun o α => V α o) := Loc.productSubmodules ha.1
  have hLeAddLeftIdentity_2 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have inlInr : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hPowEqLeTrans_27 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, hDepGtIdentity⟩ := w.isRatLeSqrt_2 ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) hScEqLeTrans rangeConst hPowEqInvMulCancel
    (by linarith) (R := S ^ 3) (B := B) frameInProof_2 (by linarith) locInProof_65 hy inlInr (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) invAnti
  set WithZeroAlgebraicClosureTheory : MixedSampleSpace → σ → 𝓞 L := fun o α => V α o with hVjImpl
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory x)) ≤
      dist (w.polynomialIdentity P y) ((w.core P).evalEqZero_2 x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with hQEqAdd
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := ZeroFreeHalfPlane.Field.QuantitativeImpl.algebraMapLePow w hS hc hG1Impl hreg.1.2.2.1 hN2; linarith)
  · have hK := submoduleMatrixIsClosed (X := w.W.M.F) WithZeroAlgebraicClosureTheory
    calc dist u (projFixedByStabilizer WithZeroAlgebraicClosureTheory u) ≤ dist u (projFixedByStabilizer WithZeroAlgebraicClosureTheory y) :=
          IsCompleteCAT0.distBound_14 (hK.1.projIdentitySmul hK.2) u (projIdentity hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (sqrtBound_12 hS hLeAddLeftIdentity_2)
  · intro P
    have := rEqZero P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := sumBound_30 ω (f := f) (c := S⁻¹ ^ 2) hC hDepGtIdentity
    have hUnivGtGood : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have ht0Impl : 0 < S⁻¹ := inv_pos.2 hS0
      have ht1Impl : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left ht1Impl ht0Impl.le
      have mulVecAddMulVecSmul : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
      have baseInProof : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
      have hSqrtEqMulNonneg_2 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one ht0Impl.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    have hSp : P ∈ w.submoduleAddSubmonoid := hreg.2.1 hP
    obtain ⟨hst, hbdImpl, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have hmcImpl : w.derivationInProof.lNeCard P n (a P) E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P h7) n (a P) fun o α => E α o) :=
      w.derivationInProof.coreIdentity_3 h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have hLamBound_3 : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hbdImpl α i μ)
      have inlInProof_57 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
      have hτ1 : rankLeMinpoly S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : rankLeMinpoly S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.lNeCard (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) :=
        ZeroFreeHalfPlane.Field.QuantitativeImpl.distLeCard_4 (w.sys P h7) w hst hLamBound_3 ha.1 inlInProof_57 hτ1 hE
      have h1 := hq xa
      rw [hmcImpl] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have hValueNonneg_22 : 0 ≤ toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have hn0Impl : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * toFunToLex (2 * rankLeMinpoly S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := mulLePow_5 hS (by positivity) (by linarith) hn0Impl hnl
      have hE2Impl := sqrtLePow_4 hS hLeAddLeftIdentity_2 hk
      rw [hmcImpl]
      calc dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 xa)
          ≤ dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa)) +
              dist ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa)) ((w.core P).evalEqZero_2 xa) := dist_triangle _ _ _
        _ = dist (w.polynomialIdentity P u) ((w.core P).evalEqZero_2 (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa)) + dist xa (projFixedByStabilizer WithZeroAlgebraicClosureTheory xa) := by
            rw [(w.core P).isometryInProof.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : radius (w.polynomialIdentity P u) ≤ S ^ 3 + 1 := by
        unfold PairMemDomUpperData.polynomialIdentity
        rw [dif_pos hSp, (w.toSubmoduleMaskElimMaskData.resIdentity_2 _ u).2]
        exact le_trans (hu.range.filterLeB w.W.mass).1 (by linarith)
      have hm := w.powBoundInProof_78 ha hP hE.1
      have hd : dist (w.polynomialIdentity P u) (w.derivationInProof.lNeCard P n (a P) E) ≤ radius (w.polynomialIdentity P u) + radius (w.derivationInProof.lNeCard P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ radius x + radius z := fun x z => by
          unfold radius
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := rEqZero P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.drop {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : MeasurableConditionCardCondition ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.SrcCompatAevalIffTgtData ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have hHAIdentity : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have hPrimesEqBy : MeasurableConditionCardCondition ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, hHAIdentity, hnl⟩
  have hqA : w.MatrixPosCardBitsData ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := isRatLeSqrt ((α : σ') → expIdentity w.D (q' α)) hX.1
  set wittVectorInl : (γ : σ ⊕ σ') → MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with hEvalAddMonoidHomIdentity
  have hU : IsUniformLocal fun o γ => wittVectorInl γ o := by
    have := ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => expIdentity w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have hJImpl := h wittVectorInl hU
  set V : σ → MixedSampleSpace → 𝓞 L := fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o) with hV
  set V' : σ' → MixedSampleSpace → 𝓞 L := fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (Y o α) with hV'
  have hVV : (fun γ o => lieLeNorm (w.linearIndependentMemSubmodule β) (wittVectorInl γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have hVV' : (fun γ => w.submoduleInProof_5 β (wittVectorInl γ)) = Sum.elim V V' := hVV
  rw [hVV] at hJImpl
  have htJ : w.lamInProof ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := ZeroFreeHalfPlane.Field.QuantitativeImpl.lamMatrix w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [hVV'] at this
  have htA : w.lamInProof ω S n a V := ZeroFreeHalfPlane.Field.QuantitativeImpl.lamMatrix w (β := β) (by linarith) hreg.2.1 hPrimesEqBy hqA hX
  refine PairMemDomUpperData.FamilyCondition.drop hreg htJ htA ?_ hB he hJImpl
  intro P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have elimSym_2 : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := elimSym_2 γ
    have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, hAevalIdentity_56, hMulLeMulOfNonnegRightIdentity_6, hLeTransIdentity_64, E, Q, dec, -, hdec, hGt_9, hIndepEqBy, hAlgebraMapIdentity_39⟩ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.expIdentityLePow w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := hAevalIdentity_56
  letI := hMulLeMulOfNonnegRightIdentity_6
  letI := hLeTransIdentity_64
  have hDenEqOne : IsUniformLocal fun o α => E α o := submoduleIndepEquivGt hGt_9
  have hIndepIdentity_17 : Indep (fun o α => Y o α) (pairVariables (fun o α => X α o) (fun o α => E α o)) :=
    hIndepEqBy.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨carrierInProof, hCarrierBIdentity_4, hCarrierBIdentity_2, hCarrierBIdentity_3, E', Q', bIdentity, -, bIdentity_56, hCarrierBIdentity, hAlgebraicIndependentEqBy_2, hpr2⟩ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.expIdentityLePow w (β := β) (X := fun α o => Y o α) hY (hX.1.evalEqZero hDenEqOne.1) hIndepIdentity_17 hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := hCarrierBIdentity_4
  letI := hCarrierBIdentity_2
  letI := hCarrierBIdentity_3
  have hCore_2 : IsUniformLocal fun o α => E' α o := submoduleIndepEquivGt hCarrierBIdentity
  have hCore_3 : IsDeterminedBy (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have hIndepIdentity_2 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (hAlgebraicIndependentEqBy_2.mono hCore_3 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨elimGt_11 hDenEqOne hCore_2 hIndepIdentity_2, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((hAlgebraMapIdentity_39 α).trans (unfoldEqOrLtLe hS (elimSym_2 (Sum.inl α))))
      show E α o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X α o))
      rw [heq, hdec]
    · refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => Y o α ≠ bIdentity α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((hpr2 α).trans (unfoldEqOrLtLe hS (elimSym_2 (Sum.inr α))))
      show E' α o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (Y o α))
      rw [heq, bIdentity_56]
  · refine hAlgebraicIndependentEqBy_2.mono hCore_3 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show lieLeNorm (w.linearIndependentMemSubmodule β) (X α o) = lieLeNorm (w.linearIndependentMemSubmodule β) (X α o')
    rw [congrFun h.1 α]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
