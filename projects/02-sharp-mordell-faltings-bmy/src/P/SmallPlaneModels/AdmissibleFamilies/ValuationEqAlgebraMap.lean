module
public import P.SmallPlaneModels.BranchClasses.FinInfStrictBound
public import P.SmallPlaneModels.AdmissibleFamilies.ValueLeJump2
public import P.SmallPlaneModels.AdmissibleFamilies.MulLtSize
public import P.SmallPlaneModels.AdmissibleFamilies.AdjointNormLeExp

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {ψ φ : Type}

theorem PairHeightOneSpectrumRangeLaData.LamHeightOneSpectrumInfinitePlace.valuationEqAlgebraMap_2 [Finite ψ] [Finite φ] (hΓ : MvPolynomialCardCondition_11 Γ) (hs : s.LinearIndependentCondition)
    (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b) {V : LamLogCardBoundAdmissibleData hT s d Unit} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : PivotSecondPowerLcInvData s ψ φ} (hc : c.SizePolyCentreClassesData b)
    (hp : c.power = s.reductionInProof) (hl : ∀ i, c.lines i = PairHeightOneSpectrumRangeLaData.inrInProof_6 (c.setInProof i))
    (F : (V.C ()).LamHeightOneSpectrumInfinitePlace c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((jump^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := jump^[7] Γ with hPInProof_3
  have hG : ValuationCondition Γ := hΓ.1
  have hH : ValuationCondition H := hG.valuationConditionEffectiveForm 7
  set b' := H^[5] b with reducedInProof_2
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.valueLeJump hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨hcert, hmat, hbase, pairInProof_27, hHcertHbase⟩ := ht ()
  have hJImpl := V.logBound_2 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have hBLeSubmoduleSystem : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.cardLePow hB hBLeSubmoduleSystem
  obtain ⟨hAevalIdentity_7, hHmult, hmult⟩ := hmat.cardLePow hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have h6Impl : jump^[6] Γ b ≤ H b := hG.jumpLeRoot 6 1 b
  have hupImpl : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have hbbImpl : b ≤ b' := hH.lamInProof_2 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.genusImpl
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.mulLeMax (hH.mulLeMax (hH.subalgebraBound (i := 1) (by norm_num))
      (hH.coordLeWithZero (hH.mulLeMax (hH.subalgebraBound (i := 0) (by norm_num)) (hH.lamInProof_2 2 hg)))) (hH.lamInProof_2 4 hmb)
  have hj3Impl : jump^[3] Γ b' ≤ H^[6] b := hG.xLeEffectiveForm_4 (l := 7) (by norm_num) le_rfl
  have hA : H b * jump^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.mulLeMax (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) hj3Impl) (by norm_num)
  have hJumpIdentity_17 : jump^[3] Γ b' ≤ H^[100] b := hH.up hj3Impl (by norm_num)
  have hSB : s.rangeLagrangeLog ≤ (H b : ℕ) :=
    (BasisBranchData.SizePolyCentreClassesData.powBoundInProof_474 hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← hPInProof_3] at hAevalIdentity_7 hHmult hmult
  clear_value b' H
  by_contra hlt
  have hbig : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).oneLeMax
  have hpos : (0 : ℝ) < (jump^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.valuationConditionEffectiveForm 3).valuationStrictBound_2 b').trans_le' (Nat.zero_le _)
  have supportCoeff_37 : ((H b : ℕ) : ℝ) * (jump^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have hJumpIdentity_8 : ((jump^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hJumpIdentity_17
  have hD : (V.X ()).size ≤ V.J () / (jump^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (jump^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hJumpIdentity_8 (by linarith)
      _ ≤ V.J () := hbig
  have boundedDegree_138 : ((H b : ℕ) : ℝ) ≤ V.J () / (jump^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact supportCoeff_37.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans hbig)
  have hordBound := BaseClassesPairLcInvData.finInfStrictBound hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans hbbImpl) hJImpl
    (hb.mono hbbImpl) (hψ.trans hbbImpl) (hφ.trans hbbImpl) (hc.mono hbbImpl) hcert
    ⟨hbase.mono (hupImpl h6Impl), hAevalIdentity_7.mono (hupImpl le_rfl), fun p => (pairInProof_27 p).mono (hupImpl h6Impl),
      fun _ _ _ => sizeLeN _, fun _ _ _ => sizeLeN _⟩
    (by rintro (p | f) z hz
        · exact hupImpl (h6Impl.trans' (hHcertHbase p z hz))
        · exact hupImpl (hHmult f z hz))
    (fun f => hupImpl (hmult f))
    (fun v => .inr (F.infinitePlaceInProof_9 v)) (fun w => F.heightOneSpectrum_18 w.maximalIdeal)
    ((V.X ()).arithmeticLeSize.trans hD)
    (fun w z hz => by
      have := hmat.finitePlaceLeOne_2 F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hmat.inrInProof_17 F hl (V.reduced ()) v z hz).trans
      (hSB.trans (boundedDegree_138.trans (by linarith [Real.add_one_le_exp (V.J () / (jump^[3] Γ b' : ℕ))]))))
  rw [hmat.finInfEqLog F] at hordBound
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hHbIdentity_2 : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hSphereMembership := F.mvPolynomialInProof_4
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := hSphereMembership.trans' (div_nonneg hB (by positivity))
  have hJb : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hHbIdentity_2
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((hSphereMembership.trans (le_mul_of_one_le_left hL hd1Impl)).trans_lt (hordBound.trans_le hJb))

end Arithmetic.CurveReduction
