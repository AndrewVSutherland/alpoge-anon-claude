import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.NumberFieldValuationCondition
import P.EllipticTranscendence.DifferentialElimination.LamHT
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial
import P.EllipticTranscendence.DifferentialElimination.InlInrKey
import P.EllipticTranscendence.DifferentialElimination.AddValuationVars
import P.EllipticTranscendence.DifferentialElimination.MvPolynomial2
import P.EllipticTranscendence.DifferentialElimination.MaxSynthPendingDepth
import P.EllipticTranscendence.DifferentialElimination.InlInr
import P.EllipticTranscendence.DifferentialElimination.LamHcong
import P.EllipticTranscendence.DifferentialElimination.AddValuation
import P.EllipticTranscendence.DifferentialElimination.RelHcard
import P.EllipticTranscendence.DifferentialElimination.InlInr3
import P.EllipticTranscendence.DifferentialElimination.MvPolynomialModel
import P.EllipticTranscendence.DifferentialElimination.LamHu

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AevalBindLogHeightNonnegTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

theorem valuationLeOne_28 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem bindEqP_3 (varsX_8 : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (P : MvPolynomialCarrier_2) :
    bind₁ (mvPolynomialInProof_72 j c) (bind₁ (mvPolynomialDvdAeval j c) P) = P :=
  (varsX_8 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem bindEqP (varsX_8 : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (P : MvPolynomialCarrier_2) :
    bind₁ (mvPolynomialDvdAeval j c) (bind₁ (mvPolynomialInProof_72 j c) P) = P :=
  (varsX_8 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem aevalIdentity_807 (varsX_8 : MvPolynomialBindCondition) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : MvPolynomialCarrier_2) :
    aeval (fun i => aeval η (mvPolynomialInProof_72 j c i)) (bind₁ (mvPolynomialDvdAeval j c) P) = aeval η P := by
  have h := aeval_bind₁ η (mvPolynomialInProof_72 j c) (bind₁ (mvPolynomialDvdAeval j c) P)
  rw [bindEqP_3 varsX_8] at h
  exact h.symm

theorem aevalIdentity_698 {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : MvPolynomialCarrier_2) :
    aeval η (bind₁ (mvPolynomialInProof_72 j c) P) = aeval (fun i => aeval η (mvPolynomialInProof_72 j c i)) P :=
  aeval_bind₁ η (mvPolynomialInProof_72 j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → MvPolynomialCarrier_2} {η : Fin 10 → FractionRingMvPolynomialCarrier} (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η)
    (P : MvPolynomialCarrier_2) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem evalEqAeval_28 {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial MvPolynomialCarrier_2) (u : MvPolynomialCarrier_2) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem aevalIdentity_66 {R : Type} [CommRing R] (PpImpl : Polynomial MvPolynomialCarrier_2) (η : Fin 10 → R) (U V : MvPolynomialCarrier_2) :
    rangeNatDegree_3 PpImpl η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (PpImpl.natDegree + 1),
        PpImpl.coeff n * U ^ n * V ^ (PpImpl.natDegree - n)) := by
  simp [rangeNatDegree_3, ev, map_sum, map_mul, map_pow]

theorem valuationLeOne_29 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (appendInProof y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem toCIdentity_2 {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → MvPolynomialCarrier_2} (hLP : LamIsHomogeneousCondition δ lam mu)
    (ξ x : Fin 10 → F) (hlam : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext hlam] at h
  exact h.symm

theorem aevalIdentity_9 {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → MvPolynomialCarrier_2)
    (hlam : ∀ i, aeval ξ (lam i) = x i) (P : MvPolynomialCarrier_2) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext hlam]

theorem aevalEqSub_4 {F : Type} [Field F] (y q : Fin 5 → F) : aeval (appendInProof y q) mvPolynomialInProof_180 = q 0 - y 0 := by
  simp only [mvPolynomialInProof_180, mvPolynomialInProof_173, mvPolynomialInProof_74, map_sub, aeval_X, appendInProof, Fin.append_left, Fin.append_right]

theorem lamEqAeval_5 {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (lam : Fin 10 → MvPolynomialCarrier_2) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    aevalLamLam lam η = aeval η (bind₁ lam mvPolynomialInProof_180) := by
  simp [aevalLamLam, aevalLam_2, aevalLam, mvPolynomialInProof_180, mvPolynomialInProof_173, mvPolynomialInProof_74]

theorem coreInProof_91 {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.IntermediateFieldSubmoduleMatrixData y M) : Core.IntermediateFieldSubmoduleMatrixData y M' := by
  intro i hi
  obtain ⟨G, hG, hdegImpl, hD⟩ := hL i hi
  exact ⟨G, hG, hdegImpl.trans h, hD⟩

theorem varsInclusion_2 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (mvPolynomialDvdAeval j c i).vars ⊆ {i, j} := by
  unfold mvPolynomialDvdAeval
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : MvPolynomialCarrier_2) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem varsInclusion (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (mvPolynomialInProof_72 j c i).vars ⊆ {i, j} := by
  unfold mvPolynomialInProof_72
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : MvPolynomialCarrier_2).vars ⊆ (X i : MvPolynomialCarrier_2).vars ∪ (C (c i : ℤ) * X j : MvPolynomialCarrier_2).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : MvPolynomialCarrier_2) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem bindInclusion (f : Fin 10 → MvPolynomialCarrier_2) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : MvPolynomialCarrier_2) (hP : P.vars ⊆ univFilter_4 z) :
    (bind₁ f P).vars ⊆ univFilter_4 z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [univFilter_4, hj]

theorem lamEqFactorial_2 (lam : Fin 10 → MvPolynomialCarrier_2) (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2) :
    (polynomialInProof_12 lam μ T' c N PpImpl α β').coeff 0 =
      C (((T' + μ).factorial ^ PpImpl.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * PpImpl.leadingCoeff) := by
  unfold polynomialInProof_12
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range PpImpl.natDegree,
      (Polynomial.C (PpImpl.coeff (PpImpl.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (PpImpl.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem powLeCore (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.coreInProof_2 K := by
  unfold Core.coreInProof_2
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem powBoundInProof_202 (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem iLeAdd (I H d mvPolynomialInProof_23 : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (hn0Impl : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < mvPolynomialInProof_23) : I ≤ H / d / mvPolynomialInProof_23 + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0Impl
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := logLeN E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have h6Impl : 0 ≤ H / d / mvPolynomialInProof_23 := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end IsogenyEstimates.X.AevalBindLogHeightNonnegTheory

namespace IsogenyEstimates.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E Height

attribute [local irreducible] IsogenyEstimates.Core.coreInProof_2

theorem lamCore (varsX_13 : CharZeroLamCondition_6) (varsX_12 : CharZeroMvPolynomialCondition_38) (varsX_11 : CharZeroMvPolynomialCondition_25) (varsX_15 : CharZeroValuationConditionCondition) (varsX_14 : NumberFieldLamCondition_5) (hBallMembership_5 : encodeBoundElim)
    (varsX_5 : NumberFieldLamCondition_4) (varsX_4 : CharZeroDerivationCondition_14) (varsX_7 : IsogenyEstimates.M.CharZeroDerivationCondition_16) (varsX_2 : IsogenyEstimates.M.NumberFieldValuationCondition) (varsX_3 : IsogenyEstimates.M.NumberFieldValuationCondition_2)
    (hX1 : injectiveNeSubmatrix) (hX2 : logLeSubmodule) (varsX : finitePlaceLeHeight) (varsX_10 : NumberFieldHeightOneSpectrum_34) (varsX_6 : NumberFieldHeightOneSpectrum_54) (varsX_9 : NumberFieldLamCondition_6) : NumberFieldValuationCondition_3 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m hSqrtIdentity_2 hTrdegEqBy hS leMaxRight hlm hm
  classical
  have varsX_8 := IsogenyEstimates.E.isNoetherianNoetherian
  have hVarsX := IsogenyEstimates.X.inlInrKey
  have hδ : 1024 ≤ δ := hK.trans hSqrtIdentity_2
  have hK1 : 1 ≤ K := by omega
  have hMc : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.coreInProof_2 K := fun e he =>
    AevalBindLogHeightNonnegTheory.powLeCore K δ e hK1 hTrdegEqBy he
  have hpowImpl : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hPowEqExp_2 : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => AevalBindLogHeightNonnegTheory.powBoundInProof_202 δ a (by omega)
  have hDPos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hCoefficientNormEqMulPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hH0 : 0 ≤ Height.logHeight (Core.coreInProof_22 y q) := logHeight_nonneg _
  have hCharPIdentity : ∀ i, ξ i = aeval (appendInProof y q) (mu i) := AevalBindLogHeightNonnegTheory.toCIdentity_2 hS.2.1 ξ (appendInProof y q) hS.2.2.1
  have hValuationBound_4 : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [hCharPIdentity i]
    exact AevalBindLogHeightNonnegTheory.valuationLeOne_28 w _ (AevalBindLogHeightNonnegTheory.valuationLeOne_29 w y q hy' hq') _
  have hAevalEqSub : aeval ξ (bind₁ lam mvPolynomialInProof_180) = q 0 - y 0 := by
    rw [AevalBindLogHeightNonnegTheory.aevalIdentity_9 ξ (appendInProof y q) lam hS.2.2.1, AevalBindLogHeightNonnegTheory.aevalEqSub_4]
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, η, hη⟩ := varsX_13 F (appendInProof y q) z δ ξ lam mu m hδ hS
  obtain ⟨hLam_48, hLam_42, hLam_60, hAevalNeAevalBind, hAevalNeAevalBind_2, -⟩ := varsX_15 F y q hy hq ht z δ ξ lam mu m hδ hS leMaxRight FractionRingMvPolynomialCarrier η hη
  have hSpanGtWithLp : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, DetIdentityCondition z η d i :=
    varsX_11 F FractionRingMvPolynomialCarrier z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier := fun i =>
    if h : i.val < z then (hSpanGtWithLp i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (hSpanGtWithLp i h).exists.choose_spec
  by_cases hcaseImpl : ∀ i : Fin 10, i.val < z → d i (aevalLam lam η 0) = 0
  · left
    have h := varsX_14 F y q z δ ξ lam mu m FractionRingMvPolynomialCarrier η d hδ hS hη hd hcaseImpl
    have hΘ : AddSubmonoidIsFormCondition δ ≤ Core.coreInProof_2 K := by
      unfold AddSubmonoidIsFormCondition
      exact hMc 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at hcaseImpl
  obtain ⟨i0, hi0Impl, hHcase_3⟩ := hcaseImpl
  have hZBound_6 : z ≤ 10 := hS.1
  have hz1Impl : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, inlInr, hTotalDegreeLeD, hNBound_5, hCardBound_15⟩ := varsX_5 F y q ht z δ ξ lam mu m hδ hS FractionRingMvPolynomialCarrier η hη
  have hEvalIdentity_39 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← hAevalEqSub, AevalBindLogHeightNonnegTheory.evalEqAeval_28]
    apply AevalBindLogHeightNonnegTheory.transfer hη
    rw [← AevalBindLogHeightNonnegTheory.evalEqAeval_28, ← AevalBindLogHeightNonnegTheory.lamEqAeval_5]
    exact hCardBound_15

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with coeffInProof_70
    have hn0Impl : n0 ≠ 0 := by
      intro h
      apply inlInr
      rw [hC, h, map_zero]
    have hI := hVarsX F S ξ (q 0 - y 0) N n0 hn0Impl hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨hValuationBound_4 w' hy' hq', ht', ?_⟩
      rw [hEvalIdentity_39]
      simp only [Core.numberFieldHeightOneSpectrum, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (hNBound_5 0).2.2
      rw [hC, MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact AevalBindLogHeightNonnegTheory.iLeAdd _ _ _ _ n0 (δ ^ 312) (Core.coreInProof_2 K) hI hn (hMc 312 (by norm_num)) hn0Impl
      hH0 hDPos hCoefficientNormEqMulPos

  have hCoeffEqPosOfNeZero : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, hSubalgebraBound_9, -, hAevalLamLam_2, hAevalLamLam⟩ := varsX_4 F z δ ξ m FractionRingMvPolynomialCarrier η hη w hw (aevalLam lam η 0) d hd
    ⟨i0, hi0Impl, hHcase_3⟩ (N.coeff 0) (hNBound_5 0).1 hCoeffEqPosOfNeZero
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (hSubalgebraBound_9 i).trans (by have := (hNBound_5 0).2.1; omega)
  let hAlgebraMapEqIsLocalization := aevalMvPolynomial_7 w c1 ξ
  let lamEqInl := bindInProof_3 w c1 lam
  let oneBound_155 := bindMvPolynomial_2 w c1 mu
  let m1 := bindInProof_3 w c1 m
  let hOneBound_26 : Fin 10 → FractionRingMvPolynomialCarrier := fun i => aeval η (mvPolynomialInProof_72 w c1 i)
  have hS1 : LamAevalCondition (appendInProof y q) z δ hAlgebraMapEqIsLocalization lamEqInl oneBound_155 m1 :=
    (hBallMembership_5 F (appendInProof y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have hl1Impl : ∀ i, aeval hAlgebraMapEqIsLocalization (lamEqInl i) = appendInProof y q i := hS1.2.2.1
  have hOneBound_22 : IntermediateFieldAdjoinCondition_8 z δ hAlgebraMapEqIsLocalization m1 hOneBound_26 := varsX_12 F FractionRingMvPolynomialCarrier z δ ξ m η w c1 hwz hη
  have hMvPolynomialIdentity_12 : ∀ P : MvPolynomialCarrier_2, aeval hOneBound_26 (bind₁ (mvPolynomialDvdAeval w c1) P) = aeval η P := fun P =>
    AevalBindLogHeightNonnegTheory.aevalIdentity_807 varsX_8 η w c1 P
  have hAevalIdentity_131 : ∀ P : MvPolynomialCarrier_2, aeval hAlgebraMapEqIsLocalization (bind₁ (mvPolynomialDvdAeval w c1) P) = aeval ξ P := fun P =>
    AevalBindLogHeightNonnegTheory.aevalIdentity_807 varsX_8 ξ w c1 P
  have hy1 : aevalLam lamEqInl hOneBound_26 = aevalLam lam η := funext fun i => hMvPolynomialIdentity_12 _
  have hq1Impl : aevalLam_2 lamEqInl hOneBound_26 = aevalLam_2 lam η := funext fun i => hMvPolynomialIdentity_12 _
  have ht1Impl : aevalLamLam lamEqInl hOneBound_26 = aevalLamLam lam η := by simp only [aevalLamLam, hy1, hq1Impl]
  have hDerivation_9 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, DetIdentityCondition z hOneBound_26 d i :=
    varsX_11 F FractionRingMvPolynomialCarrier z δ hAlgebraMapEqIsLocalization m1 hOneBound_26 hOneBound_22
  let d1 : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier := fun i =>
    if h : i.val < z then (hDerivation_9 i h).exists.choose else 0
  have hd1Impl : ∀ i : Fin 10, i.val < z → DetIdentityCondition z hOneBound_26 (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (hDerivation_9 i h).exists.choose_spec
  have hAevalLamDistinct : d1 w (aevalLam lamEqInl hOneBound_26 0) ≠ 0 := by
    rw [hy1]
    exact hAevalLamLam (d1 w) (hd1Impl w hwz)
  by_cases hallImpl : ∀ i : Fin 10, i.val < z → IsogenyEstimates.M.AevalCondition_9 (d1 i) (aevalLam lamEqInl hOneBound_26) 0
  · right; left
    exact AevalBindLogHeightNonnegTheory.coreInProof_91 y _ _ (hMc 14 (by norm_num))
      (varsX_2 F y q hy hq ht z δ hAlgebraMapEqIsLocalization lamEqInl oneBound_155 m1 hδ hz1Impl hS1 FractionRingMvPolynomialCarrier hOneBound_26 d1 hOneBound_22 (by rw [hy1]; exact hLam_48)
        hd1Impl w hw hAevalLamDistinct hallImpl)
  push Not at hallImpl
  obtain ⟨i1Impl, hi1, hVarsX_6⟩ := hallImpl
  obtain ⟨n, hn, -⟩ := varsX_7 FractionRingMvPolynomialCarrier (d1 i1Impl) (aevalLam lamEqInl hOneBound_26) (by rw [hy1]; exact hAevalNeAevalBind)
  obtain ⟨n', hn', -⟩ := varsX_7 FractionRingMvPolynomialCarrier (d1 i1Impl) (aevalLam_2 lamEqInl hOneBound_26) (by rw [hq1Impl]; exact hAevalNeAevalBind_2)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact hVarsX_6 hn
  have hOneBoundIdentity_8 := varsX_3 F y q hy hq ht z δ hAlgebraMapEqIsLocalization lamEqInl oneBound_155 m1 hδ hz1Impl hS1 FractionRingMvPolynomialCarrier hOneBound_26 d1 hOneBound_22
    ⟨by rw [hy1]; exact hLam_48, by rw [hq1Impl]; exact hLam_42⟩ hd1Impl w hw hAevalLamDistinct i1Impl hi1 n n' hn hn' hnn
  let univEvalGt : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_2 := (bind₁ (mvPolynomialDvdAeval w c1)).toRingHom
  let N' := N.map univEvalGt
  have hCoeffEqBind : ∀ i, N'.coeff i = bind₁ (mvPolynomialDvdAeval w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have hE1 := fun H => varsX_8 10 w c1 (δ ^ 14 + 1) hc1 H
  have hCoeffIdentity_84 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [hCoeffEqBind, (hE1 _).1]
    exact (hNBound_5 i).2.1
  have hCoeffIdentity_73 : ∀ i, l1InProof_2 (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [hCoeffEqBind]
    calc _ ≤ l1InProof_2 (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (hE1 _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (hNBound_5 i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (hNBound_5 i).2.1
  have hCoeffIdentity_57 : ∀ i, (N'.coeff i).vars ⊆ univFilter_4 z := fun i => by
    rw [hCoeffEqBind]
    exact AevalBindLogHeightNonnegTheory.bindInclusion _ z w hwz (AevalBindLogHeightNonnegTheory.varsInclusion_2 w c1) _ (hNBound_5 i).1
  have hCoeffEqBy_38 : TotalDegreeCondition_2 w (N'.coeff 0) := by
    rw [hCoeffEqBind]
    exact hAevalLamLam_2
  have hNatDegreeEqPolynomial_5 : N'.natDegree ≤ matrixZMod_7 δ := Polynomial.natDegree_map_le.trans hTotalDegreeLeD
  have hEvalIdentity_47 : (N'.map (ev hAlgebraMapEqIsLocalization)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev hAlgebraMapEqIsLocalization).comp univEvalGt = ev ξ := RingHom.ext fun P => hAevalIdentity_131 P
    rw [this]
    exact hEvalIdentity_39
  have hVarsX_2 : aevalLamLam lamEqInl hOneBound_26 ≠ 0 := by
    rw [ht1Impl]
    exact hLam_60
  obtain ⟨c, hc, hv0Impl, hCoeffInProof_31⟩ := hX1 F z δ hAlgebraMapEqIsLocalization lamEqInl m1 hδ FractionRingMvPolynomialCarrier hOneBound_26 hOneBound_22 w hw (N'.coeff 0) hCoeffEqBy_38
    (hCoeffIdentity_84 0) hVarsX_2 hOneBoundIdentity_8
  obtain ⟨PpImpl, hPv, hPdeg, hHPdegOneBound, hIsHomogeneousEqAevalIdentity, hcop⟩ := hX2 F y q z δ hAlgebraMapEqIsLocalization lamEqInl oneBound_155 m1 hδ hS1 FractionRingMvPolynomialCarrier hOneBound_26 hOneBound_22
    w hw (N'.coeff 0) hCoeffEqBy_38 (hCoeffIdentity_84 0) c hc hVarsX_2 hv0Impl (fun nu π hp h0 => (hCoeffInProof_31 nu π hp h0).2)
  have hLeadingCoeffEqBy_3 : PpImpl.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg PpImpl.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have hLeadingCoeffIdentity_14 : l1InProof_2 PpImpl.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => l1InProof_2 (PpImpl.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ PpImpl.natDegree)).trans hHPdegOneBound
  obtain ⟨α, β', hValuationEqExp, hWittVectorEqEval, hMaxEqLeMaxRight, hHzeroIdentity, hMulIdentity_80, hVarsX_5, hVarsX_3, hPowBound_88, hPowBound_87, hVarsX_4⟩ :=
    varsX z δ w hw hδ (N'.coeff 0) PpImpl.leadingCoeff hCoeffEqBy_38 (hCoeffIdentity_84 0) (hCoeffIdentity_73 0) (hPv _) hLeadingCoeffEqBy_3
      hLeadingCoeffIdentity_14 hcop
  have hAevalIdentity_203 : rangeNatDegree_3 PpImpl hAlgebraMapEqIsLocalization ((q 0 - y 0) ^ relInProof δ) (aeval (appendInProof y q) (factorialMvPolynomial_3 (relInProof δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ relInProof δ = aeval hAlgebraMapEqIsLocalization ((bind₁ lamEqInl mvPolynomialInProof_180) ^ relInProof δ) := by
      rw [map_pow, AevalBindLogHeightNonnegTheory.aevalIdentity_9 hAlgebraMapEqIsLocalization _ lamEqInl hl1Impl, AevalBindLogHeightNonnegTheory.aevalEqSub_4]
    have e2 : aeval (appendInProof y q) (factorialMvPolynomial_3 (relInProof δ) c) = aeval hAlgebraMapEqIsLocalization (bind₁ lamEqInl (factorialMvPolynomial_3 (relInProof δ) c)) :=
      (AevalBindLogHeightNonnegTheory.aevalIdentity_9 hAlgebraMapEqIsLocalization _ lamEqInl hl1Impl _).symm
    rw [e1, e2, AevalBindLogHeightNonnegTheory.aevalIdentity_66]
    apply AevalBindLogHeightNonnegTheory.transfer hOneBound_22
    rw [← AevalBindLogHeightNonnegTheory.aevalIdentity_66, map_pow, ← AevalBindLogHeightNonnegTheory.lamEqAeval_5]
    exact hIsHomogeneousEqAevalIdentity

  have hValuationBound_6 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (hAlgebraMapEqIsLocalization i) ≤ 1 := by
    intro w' hy' hq' i
    exact AevalBindLogHeightNonnegTheory.valuationLeOne_28 w' ξ (hValuationBound_4 w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.coreInProof_2 K, Core.TaylorExpansionImpl w' y q T) → ∀ T', 1 ≤ T' →
      T' + relInProof δ ≤ Core.coreInProof_2 K → ∀ w' ∈ S,
      Core.numberFieldHeightOneSpectrum w' (((polynomialInProof_12 lamEqInl (relInProof δ) T' c N' PpImpl α β').map (ev hAlgebraMapEqIsLocalization)).eval (q 0 - y 0)) ≤
        Core.numberFieldHeightOneSpectrum w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' symplecticGroupInProof_18 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact varsX_6 F w' y q hAlgebraMapEqIsLocalization lamEqInl hl1Impl (hValuationBound_6 w' hy' hq') (relInProof δ) T' c N' PpImpl α β' ht hEvalIdentity_47 hAevalIdentity_203
      (varsX_10 F w' y q (relInProof δ) T' c hT' ht (hSt w' hw' _ symplecticGroupInProof_18))
  have hPowEqBy_512 : 1 + relInProof δ ≤ δ ^ 29 := by
    unfold relInProof
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := hPowEqExp_2 28
    omega
  have hNatDegreeEqBy_19 : PpImpl.natDegree ≤ δ ^ 43 := by
    have := hPdeg PpImpl.natDegree le_rfl
    omega
  by_cases hCoeffEqZero_2 : (α * N'.coeff 0 + β' * PpImpl.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hCoeffEqZero_2
    set nb : ℤ := (α * N'.coeff 0 + β' * PpImpl.leadingCoeff).coeff 0 with coeffLeadingCoeff
    have hnb : nb ≠ 0 := by
      intro h
      apply hMaxEqLeMaxRight
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + relInProof δ).factorial ^ PpImpl.natDegree : ℕ) : ℤ) * nb with coeffInProof_70
    have hn0Impl : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have hcoefImpl : (polynomialInProof_12 lamEqInl (relInProof δ) 1 c N' PpImpl α β').coeff 0 = C n0 := by
      rw [AevalBindLogHeightNonnegTheory.lamEqFactorial_2, hC, coeffInProof_70, map_mul]
    have coefficientNormInProof : 1 + relInProof δ ≤ Core.coreInProof_2 K := hPowEqBy_512.trans (hMc 29 (by norm_num))
    have hI := hVarsX F S hAlgebraMapEqIsLocalization (q 0 - y 0) (polynomialInProof_12 lamEqInl (relInProof δ) 1 c N' PpImpl α β') n0 hn0Impl hcoefImpl
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨hValuationBound_6 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl coefficientNormInProof w' hw'
        rwa [pow_one] at h)
    have hDepEqMulLeMul : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := hVarsX_4
      rw [hC, MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs] at h
      exact h
    have hfactImpl : (1 + relInProof δ).factorial ≤ 2 ^ ((1 + relInProof δ) * (1 + relInProof δ)) := by
      calc (1 + relInProof δ).factorial ≤ (1 + relInProof δ) ^ (1 + relInProof δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + relInProof δ)) ^ (1 + relInProof δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + relInProof δ) * (1 + relInProof δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + relInProof δ) * (1 + relInProof δ) * PpImpl.natDegree + δ ^ 1530 ≤ Core.coreInProof_2 K := by
      have h1 : (1 + relInProof δ) * (1 + relInProof δ) * PpImpl.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul hPowEqBy_512 hPowEqBy_512) hNatDegreeEqBy_19
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact hpowImpl _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := hPowEqExp_2 1530
      exact le_trans (by omega) (hMc 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + relInProof δ) * (1 + relInProof δ) * PpImpl.natDegree + δ ^ 1530) := by
      rw [coeffInProof_70, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hfactImpl _) hDepEqMulLeMul
    rw [← Finset.sum_div] at hI ⊢
    exact AevalBindLogHeightNonnegTheory.iLeAdd _ _ _ _ n0 _ (Core.coreInProof_2 K) hI hn hE hn0Impl hH0 hDPos hCoefficientNormEqMulPos
  have hCoeffEqPosOfNeZero_2 : 0 < (α * N'.coeff 0 + β' * PpImpl.leadingCoeff).totalDegree := Nat.pos_of_ne_zero hCoeffEqZero_2
  obtain ⟨T', D0Impl, hD0, hT', hHTInProof_12, subgroupRingAut, hHTInProof_7, hHTInProof_8, hHTInProof_13, hValueNonneg_34, hHTInProof_14⟩ :=
    varsX_9 F y q z δ K hAlgebraMapEqIsLocalization lamEqInl oneBound_155 m1 hK hSqrtIdentity_2 hS1 w hw c1 hc1 c N' PpImpl α β' hc hCoeffEqBy_38 hNatDegreeEqPolynomial_5
      (fun i => ⟨hCoeffIdentity_57 i, hCoeffIdentity_84 i, hCoeffIdentity_73 i⟩) hPv hPdeg hHPdegOneBound hValuationEqExp hWittVectorEqEval hMulIdentity_80 hVarsX_5 hPowBound_88 hPowBound_87
      hHzeroIdentity hCoeffEqPosOfNeZero_2 hVarsX_3 hEvalIdentity_47
  right; right
  intro S hSt
  have hBindEqBy_2 : (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut).totalDegree ≤ D0Impl := by
    rw [(hE1 subgroupRingAut).2.1]
    exact hHTInProof_13
  have hBindDistinct : bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut ≠ 0 := by
    intro h
    apply hHTInProof_7
    rw [← AevalBindLogHeightNonnegTheory.bindEqP varsX_8 w c1 subgroupRingAut, h, map_zero]
  have hBindIdentity : (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut).vars ⊆ univFilter_4 z :=
    AevalBindLogHeightNonnegTheory.bindInclusion _ z w hwz (AevalBindLogHeightNonnegTheory.varsInclusion w c1) _ hHTInProof_8
  have hvalImpl : aeval ξ (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut) = aeval hAlgebraMapEqIsLocalization subgroupRingAut := AevalBindLogHeightNonnegTheory.aevalIdentity_698 ξ w c1 subgroupRingAut
  have hNeInProof : aeval ξ (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut) ≠ 0 := leMaxRight _ hBindDistinct hBindIdentity hValueNonneg_34
  have hMulBound_26 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have symplecticGroupInProof_18 : T' + relInProof δ ≤ Core.coreInProof_2 K := by
    have h1 : relInProof δ ≤ δ ^ 673 := by
      unfold relInProof
      exact hpowImpl _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := hPowEqExp_2 673
    exact le_trans (by omega) (hMc 674 (by norm_num))
  have modMonomialInProof : ∀ w' ∈ S, Core.numberFieldHeightOneSpectrum w' (aeval ξ (bind₁ (mvPolynomialInProof_72 w c1) subgroupRingAut)) ≤
      Core.numberFieldHeightOneSpectrum w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [hvalImpl]
    exact hHTInProof_14 w' (hValuationBound_6 w' hy' hq') (hR S hSt T' hMulBound_26 symplecticGroupInProof_18 w' hw')
  have h5 := lamHT F y q ξ δ lam mu hS.2.1 hS.2.2.1 K D0Impl T' _ S hK1 hSqrtIdentity_2 hD0 hT' hBindEqBy_2 hValueNonneg_34
    hNeInProof modMonomialInProof
  have hTBound_3 : 2 * AddSubmonoidIsFormCondition δ ≤ Core.coreInProof_2 K := by
    unfold AddSubmonoidIsFormCondition
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := hPowEqExp_2 20000
    exact h.trans (hMc 20001 (by norm_num))
  have hCoreIdentity_26 : 2 * (AddSubmonoidIsFormCondition δ : ℝ) ≤ (Core.coreInProof_2 K : ℝ) := by exact_mod_cast hTBound_3
  linarith


theorem lamCoreLamHcong (varsX_3 : IsogenyEstimates.M.NumberFieldValuationCondition_2) (hX2 : logLeSubmodule) (varsX_9 : NumberFieldLamCondition_6) : NumberFieldValuationCondition_3 :=
  lamCore IsogenyEstimates.E.relfinrankInProof IsogenyEstimates.E.aevalGt_11 IsogenyEstimates.E.existsDerivationHd IsogenyEstimates.E.lamHdescLamHu IsogenyEstimates.E.maxSynthPendingDepthInProof_19
    IsogenyEstimates.X.maxSynthPendingDepthInProof_17 IsogenyEstimates.X.maxSynthPendingDepthInProof_15 IsogenyEstimates.X.inlInr_101 IsogenyEstimates.M.matrixAeval_5 IsogenyEstimates.M.mvPolynomialModel_2 varsX_3
    IsogenyEstimates.X.addValuationInProof hX2 IsogenyEstimates.X.relHcard IsogenyEstimates.X.adicAbvAddLeMax IsogenyEstimates.X.lamHcong varsX_9

end IsogenyEstimates.X
