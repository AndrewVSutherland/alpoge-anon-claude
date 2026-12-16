module
public import P.SmallPlaneModels.BranchClasses.FinInfStrictBound
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsValuePivot2
public import P.SmallPlaneModels.AdmissibleFamilies.CardLePow
public import P.SmallPlaneModels.AdmissibleFamilies.ExpBound
public import P.SmallPlaneModels.AdmissibleFamilies.PivotJump
public import P.SmallPlaneModels.AdmissibleFamilies.SizeLeLam

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ}

theorem PivotHeightOneSpectrumInfiniteData.valuationEqAlgebraMap_2 (hΓ : MvPolynomialCardCondition_11 Γ) (hs : s.LinearIndependentCondition) (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Unit} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} (hA : A ≤ b) {c : ℝ} (hc : c ≤ b)
    (h : PivotHeightOneSpectrumInfiniteData V pivot A c (m : ℝ)⁻¹ ()) :
    V.J () < ((jump^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  have hG : ValuationCondition Γ := hΓ.1
  have hH : ValuationCondition (jump^[7] Γ) := hG.valuationConditionEffectiveForm 7
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨D, hD⟩ := PivotHeightOneSpectrumInfiniteData.existsValuePivot_2 hG hs hb (fun _ : Unit => h) (Λ := h.onePointInfinite)
    (fun _ => rfl)
  obtain ⟨hcert, hdesc, hbase⟩ := hD ()
  obtain ⟨hAevalIdentity_7, infInProof_4, hmult⟩ := hdesc.cardLePow hG hb hd hV hA hc rfl
  obtain ⟨_, -, hc'⟩ := PivotHeightOneSpectrumInfiniteData.pivotEqMul s c
  have hQuotIdentity : ∀ l, h.heightOneSpectrum_8 l ∈ h.onePointInfinite := fun l => Or.inl ⟨l, rfl⟩
  have hmemI : ∀ v, h.infinitePlaceInProof_4 v ∈ h.onePointInfinite := fun v => Or.inr ⟨v, rfl⟩
  have h7 : jump^[7] Γ b ≤ (jump^[7] Γ)^[3] b := hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hj : ∀ {k x}, k ≤ 7 → x ≤ jump^[k] Γ b → x ≤ (jump^[7] Γ)^[3] b :=
    fun hk hx => (hG.xLeEffectiveForm_2 hx hk).trans h7
  have hbb' : b ≤ (jump^[7] Γ)^[3] b := hH.bLePow 3 b
  have hLogIdentity_55 : 8 * m ≤ (jump^[7] Γ)^[3] b := hH.mulLeMax (show 8 ≤ (jump^[7] Γ)^[2] b from hH.subalgebraBound (by norm_num)) (hH.lamInProof_2 2 hmb)
  have h3 : jump^[3] Γ ((jump^[7] Γ)^[3] b) ≤ (jump^[7] Γ)^[4] b := hG.xLeEffectiveForm_4 (by norm_num) le_rfl
  have h5 : jump^[5] Γ b ≤ (jump^[7] Γ)^[4] b :=
    hH.up (i := 1) (hG.xLeEffectiveForm_4 (k := 5) (i := 0) (by norm_num) (by rw [Function.iterate_zero_apply])) (by norm_num)
  have hPowEqExp : jump^[3] Γ ((jump^[7] Γ)^[3] b) ≤ (jump^[7] Γ)^[100] b := hH.up h3 (by norm_num)
  have hLevelIdentity_4 : ((jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) : ℝ) ≤ ((jump^[7] Γ)^[100] b : ℕ) := Nat.cast_le.2 hPowEqExp
  have hJumpEqBy_2 : ((jump^[5] Γ b : ℕ) : ℝ) * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ ((jump^[7] Γ)^[100] b : ℕ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.2 (hH.up (hH.mulLeMax h5 h3) (by norm_num))
  have hS : 0 ≤ (V.X ()).size := zero_le_one.trans (V.X ()).oneLeMax
  have subgroupInProof_124 : (0 : ℝ) < jump^[3] Γ ((jump^[7] Γ)^[3] b) := by
    exact_mod_cast Nat.zero_lt_of_lt ((hG.valuationConditionEffectiveForm 3).valuationStrictBound_2 _)
  have hSK : (V.X ()).size * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    exact (mul_le_mul_of_nonneg_left hLevelIdentity_4 hS).trans ((mul_comm _ _).le.trans hlt)
  have hJumpEqBy : (jump^[5] Γ b : ℕ) * (V.X ()).size * (jump^[3] Γ ((jump^[7] Γ)^[3] b) : ℕ) ≤ V.J () := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hJumpEqBy_2 hS).trans hlt
  have hlt' := BaseClassesClassesData.finInfStrictBound hΓ (hm.trans_le (hmb.trans hbb'))
    (by rw [(V.X ()).finrank_eq]; exact hd.trans hbb') (V.logBound_2 ()) (hb.mono hbb')
    (hj (k := 1) (by norm_num) (InfiniteGoodLinesPivotData.finrankLeNcard hG hb _))
    ((InfiniteGoodLinesPivotData.pivotJump hG hb h.onePointInfinite hA pivot).mono (hj (k := 1) (by norm_num) le_rfl)) hcert
    ⟨hbase.mono (hj (by norm_num) le_rfl), hAevalIdentity_7.mono h7, fun _ _ => sizeLeN _, fun _ _ => sizeLeN _⟩
    (fun f z hz => (infInProof_4 f z hz).trans h7) (fun f => (hmult f).trans h7)
    (fun v => ⟨_, hmemI v⟩) (fun w => ⟨_, hQuotIdentity w.maximalIdeal⟩)
    ((BaseRedAlgebraMapOnFunData.arithmeticLeSize _).trans ((le_div_iff₀ subgroupInProof_124).2 hSK))
    (fun w z hz => by
      have := (hdesc.pivotIdentity (hQuotIdentity w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hdesc.expBound_156 hG hb hc (hmemI v) z hz).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ subgroupInProof_124).2 hJumpEqBy)))
  have hU := h.hUPos
  have hq := h.q_pos
  rw [finrankIdentity_18 hU (r := (((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ))
    (inv_pos.2 (Nat.cast_pos.2 (Nat.mul_pos hU hq)))
    (fun w => (hdesc.pivotIdentity (hQuotIdentity w.maximalIdeal)).2) (fun v => (hc' hdesc (hmemI v)).2)] at hlt'
  have differentiableOnEqExp : Real.log (((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) + Real.log h.U = -Real.log h.q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (Nat.cast_ne_zero.2 hU.ne') (Nat.cast_ne_zero.2 hq.ne')]
    ring
  rw [differentiableOnEqExp] at hlt'
  have hfr : (1 : ℝ) ≤ finrank ℚ (V.X ()).F := by exact_mod_cast Module.finrank_pos
  have hlq : 0 ≤ Real.log h.q := Real.log_nonneg (by exact_mod_cast hq)
  have hJumpIdentity_21 : (8 * m : ℝ) ≤ (jump^[7] Γ)^[3] b := by exact_mod_cast hLogIdentity_55
  have hMultiplicityEqBy : (0 : ℝ) < m := by exact_mod_cast hm
  have hJb : V.J () / ((jump^[7] Γ)^[3] b : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / 8 := by
    calc V.J () / ((jump^[7] Γ)^[3] b : ℕ) ≤ V.J () / (8 * m) :=
          div_le_div_of_nonneg_left (by linarith [V.logBound_2 ()]) (by linarith) hJumpIdentity_21
      _ = (m : ℝ)⁻¹ * V.J () / 8 := by ring
  generalize ((jump^[7] Γ)^[3] b : ℕ) = B at hlt' hJb
  linarith only [hlt', hJb, mul_le_mul_of_nonneg_right hfr hlq, h.hMulLeLog_2]

end Arithmetic.CurveReduction
