import P.CurvesOverFunctionFields.LieDerivativeTraces.CoeffEqOne

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces LtAddOneIffSmulDivAssocTheory
open scoped NNReal Classical

theorem hsizePowBound : AbcRelativeFixedDegreeCondition_2 := by
  intro hC hA hB hAnalyticAtLeMax hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, mvPolynomialInProof_1025, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have hCastSuccIdentity := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  have hEx : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.asIdealEqP.natAbs + 2 * genusImpl Ω F := ⟨_, rfl⟩
  have hdegImpl : ∀ m ≥ N, 2 * (genusImpl Ω F : ℤ) ≤ (m • C.X.K + -E).asIdealEqP := by
    intro m hm
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.mapNegEq, hC.ratFunc_7 Ω F C.X]
    have : E.asIdealEqP ≤ (E.asIdealEqP.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => prodGtNeZero hC hAnalyticAtLeMax C.X x (N + r) E (hdegImpl _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * eNNRealLeBall (fun b => logLeNatAbs (μ b)) - arithmeticInProof_9 (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * eNNRealLeBall (fun b => logLeNatAbs (μ b)) - arithmeticInProof_9 (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * eNNRealLeBall (fun b => logLeNatAbs (μ b)) - arithmeticInProof_9 (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * eNNRealLeBall (fun b => logLeNatAbs (μ b)) - arithmeticInProof_9 (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have valueNeZero_14 := hu r
  have completionEqZero := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc valueNeZero_14 completionEqZero ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = prodGt C.X m x.aevalIff_4 x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at completionEqZero
  have hm2Impl : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := powIffFinsuppLe hC C.X m hE valueNeZero_14
  obtain ⟨lm, hlm⟩ := prodGtIdentity_6 hC hAnalyticAtLeMax C.X x m (E x)
  have hUNeDivNeZero : u r ≠ 0 := fun h0 => completionEqZero (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr completionEqZero
  have realInProof_32 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have hupImpl := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg hEx]
      exact (iffFrame (by simp; ring)).mp (((powIff_6 hC C.X m (-E) (u r)).mp valueNeZero_14) x))
    rw [Int.toNat_of_nonneg hEx, ← ha] at hupImpl
    change _ ≤ C.ν m b (u r) at hupImpl
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hupImpl
    rcases hupImpl with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have hConstantCoeffEqZero : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (realInProof_32 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have hProduct_2 : (fun b => logLeNatAbs (φ b)) =
      fun b => logLeNatAbs (C.ν m b (u r)) + (3 * j : ℝ) * logLeNatAbs (μ b) + (-1) * logLeNatAbs (b.1 a) := by
    funext b
    rw [hφ, mulBoundInProof_5 (mul_ne_zero (realInProof_32 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      mulBoundInProof_5 (realInProof_32 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), subEqCard_2, subEqCard_2, logInvEq]
    push_cast
    ring
  have sAImpl : SubmoduleColIdentityCondition fun b => logLeNatAbs (C.ν m b (u r)) :=
    (hCastSuccIdentity.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m hm2Impl).1 hu0 hUNeDivNeZero).1
  have sBImpl := (hM.product a completionEqZero).1
  have sM : SubmoduleColIdentityCondition ((3 * j : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) mvPolynomialInProof_1025 mvPolynomialInProof_1025
  have hIndepIdentity_67 : SubmoduleColIdentityCondition ((-1 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) sBImpl sBImpl
  have hAddIdentity_261 : SubmoduleColIdentityCondition ((fun b => logLeNatAbs (C.ν m b (u r))) + (3 * j : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) sAImpl sM
  have piTensorProductInProof : (fun b => logLeNatAbs (φ b)) = ((fun b => logLeNatAbs (C.ν m b (u r))) + (3 * j : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (μ b)) +
      (-1 : ℝ) • fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (b.1 a) := by
    rw [hProduct_2]
    funext b
    simp [smul_eq_mul]
  have subalgebraInProof_272 : SubmoduleColIdentityCondition fun b => logLeNatAbs (φ b) := by
    rw [piTensorProductInProof]
    exact hM.map₂ (· + ·) _ _ (by simp) hAddIdentity_261 hIndepIdentity_67
  have spanUniv_33 : eNNRealLeBall (fun b => logLeNatAbs (φ b)) = arithmeticInProof_9 (C.ν m) (u r) + (3 * j : ℝ) * eNNRealLeBall (fun b => logLeNatAbs (μ b)) := by
    rw [piTensorProductInProof, hM.vInProof.add _ _ hAddIdentity_261 hIndepIdentity_67, hM.vInProof.add _ _ sAImpl sM, hM.vInProof.smul _ _ mvPolynomialInProof_1025,
      hM.vInProof.smul _ _ sBImpl, (hM.product a completionEqZero).2]
    simp [arithmeticInProof_9]
  obtain ⟨l, hlq⟩ := prodGtIdentity_6 hC hAnalyticAtLeMax C.X x (m + 3 * j) (E x)
  have hProduct : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨k1Impl, k2Impl, k3⟩ := coeffEqOne_9 hC hAnalyticAtLeMax C.X x (fun n q => C.ν n b q) (hProduct b) hm2Impl hE valueNeZero_14 hs j
    rw [← ha] at k2Impl
    have hcs : b.1 (prodGt C.X 3 x.aevalIff_4 x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, k1Impl, ?_, ?_⟩
    · rw [hlq, k2Impl]
      exact mul_ne_zero completionEqZero (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, k2Impl]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := k3
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (prodGt C.X 3 x.aevalIff_4 x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * prodGt C.X 3 x.aevalIff_4 x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have hAddIdentity_273 := hCastSuccIdentity.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (powIffFinsuppLe hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, hvImpl, hv'⟩ := prodGtNeZero hC hAnalyticAtLeMax C.X x (m + 3 * j) E (hdegImpl _ (by omega))
    exact ⟨v, hvImpl, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ hAddIdentity_273 hex hConstantCoeffEqZero).2 subalgebraInProof_272).2 hwit
  have hkerImpl : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, finsuppIffProdGt hC hAnalyticAtLeMax]
  rw [hkerImpl, spanUniv_33] at key
  unfold ringHomEqSupport
  push_cast at hc ⊢
  linarith

end Arithmetic.FunctionFieldCurves.Height
