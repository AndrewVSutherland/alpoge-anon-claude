module
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.BranchClasses.InsertRangeLt
public import P.SmallPlaneModels.BranchClasses.EncardEqPow2
public import P.SmallPlaneModels.BranchClasses.EncardEqPow
public import P.SmallPlaneModels.BranchClasses.EncardLePow
public import P.SmallPlaneModels.BranchClasses.MultiplicityBound
public import P.SmallPlaneModels.BranchClasses.KeySize
public import P.SmallPlaneModels.BranchClasses.EqnTrace
public import P.SmallPlaneModels.BranchClasses.FinInf3
public import P.SmallPlaneModels.BranchClasses.FinInf2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction
open Arithmetic.modularFormCard (logDiscr)

variable {Γ : ℕ → ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} {b : ℕ} {s : BasisBranchData} {ψ φ : Type} [Finite ψ]
  [Finite φ]

theorem BaseClassesClassesData.finInfStrictBound (hΓ : MvPolynomialCardCondition_11 Γ) (hb : 0 < b) (hd : finrank ℚ F ≤ b) (hJImpl : 1 ≤ J)
    (hs : s.SizePolyCentreClassesData b) (hφ : Nat.card φ ≤ b) {c : PivotLineConeClassesData s φ} (hc : c.SizePolyCentreClassesData b) {t : BaseClassesClassesData s φ F}
    (ht : t.LeadingDenominatorCondition c) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero F) b)
    (infInProof_4 : ∀ f, ∀ z ∈ t.cardLeN c f, (sizeMax F J).size z ≤ b) (hmult : ∀ f, (sizeMax F J).size (t.finInf c f) ≤ b)
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : logDiscr F ≤ J / jump^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.cardLeN c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.cardLeN c (u v), v z ≤ Real.exp (J / jump^[3] Γ b)) :
    infinitePlaceMult_2 (t.finInf c) u w < J / b := by
  have hG : ValuationCondition Γ := hΓ.1
  have lamTop : (jump Γ b : ℝ) ≤ (jump^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.xLeEffectiveForm_2 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jumpImpl.valuationStrictBound_2 b))
  have hJb : J / (jump^[3] Γ b : ℕ) ≤ J / jump Γ b := div_le_div_of_nonneg_left (by linarith) hpos lamTop
  obtain ⟨W, hW, hreach⟩ := hdegImpl.encardEqPow hG (i := 0) hs hφ
  refine insertRangeLt hΓ (i := 100) hb (hG.lamInProof_2 100 hd) hJImpl (hG.lamInProof_2 100 hφ)
    (hW.trans (by exact_mod_cast hG.powLeSize (by norm_num) le_rfl))
    (fun f => (hdegImpl.encardLePow_6 hG (i := 0) hs c f).trans (by exact_mod_cast hG.powLeSize (by norm_num) le_rfl))
    (fun f z hz => hG.lamInProof_2 100 (infInProof_4 f z hz)) (fun f => hG.lamInProof_2 100 (hmult f))
    (fun f => (ht.isUnitFinInf f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans hJb) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 hJb)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have hPowEqMono_16 : t₀.SizePolyCentreClassesData ν (Γ^[5] b) := ht₀.mono (hG.powLeSize (by omega) le_rfl)
  have hPowEqMono_15 : s.SizePolyCentreClassesData (Γ^[5] b) := hs.mono (hG.lamInProof_2 5 le_rfl)
  have hAddIdentity_14 : c.SizePolyCentreClassesData (Γ^[5] b) := hc.mono (hG.lamInProof_2 5 le_rfl)
  refine ⟨t₀.cardLeN c, t₀.finInf c, fun f => by rw [← heq, BaseClassesClassesData.monicCoreEq],
    fun f => by rw [← heq, BaseClassesClassesData.finInfIdentity_3], fun f z hz => hG.up (hPowEqMono_16.sizeLePow_33 hG c f z hz) (by omega),
    fun f => hG.up (hPowEqMono_16.multiplicityBound hG c f) (by omega), fun A _ π hK => ?_⟩
  have hcert : (t₀.toFunAdditive π).LeadingDenominatorCondition c :=
    UnivSupCondition_2.keySize_2 hG (i := 5) (hK.transitionMapImpl hG (by omega)) hPowEqMono_15 hAddIdentity_14 hPowEqMono_16 (heq ▸ ht)
  have idealSpan_48 := (hcert.finInf_4 hG (i := 5) hPowEqMono_15 hAddIdentity_14 (hPowEqMono_16.eqnTrace π)).mono
    (hG.powLeSize (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.toFunAdditive π).cardLeN c = fun f => π '' t₀.cardLeN c f := funext fun f => by rw [BaseClassesClassesData.monicCoreEq]
  have e₂ : (t₀.toFunAdditive π).finInf c = fun f => π (t₀.finInf c f) := funext fun f => by rw [BaseClassesClassesData.finInfIdentity_3]
  rwa [e₁, e₂] at idealSpan_48

theorem BaseClassesPairLcInvData.finInfStrictBound (hΓ : MvPolynomialCardCondition_11 Γ) (hT : LogConditionLeafData) (hb : 0 < b) (hd : finrank ℚ F ≤ b)
    (hJImpl : 1 ≤ J) (hs : s.SizePolyCentreClassesData b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : PivotSecondPowerLcInvData s ψ φ} (hc : c.SizePolyCentreClassesData b)
    {t : BaseClassesPairLcInvData s ψ φ F} (ht : t.LeadingDenominatorCondition c) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero F) b)
    (infInProof_4 : ∀ f, ∀ z ∈ t.cardLeN c f, (sizeMax F J).size z ≤ b) (hmult : ∀ f, (sizeMax F J).size (t.finInf c f) ≤ b)
    (u : InfinitePlace F → ψ ⊕ φ) (w : FinitePlace F → ψ ⊕ φ) (hD : logDiscr F ≤ J / jump^[3] Γ b)
    (hw : ∀ l, ∀ z ∈ t.cardLeN c (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ t.cardLeN c (u v), v z ≤ Real.exp (J / jump^[3] Γ b)) :
    infinitePlaceMult_2 (t.finInf c) u w < J / b := by
  have hG : ValuationCondition Γ := hΓ.1
  have lamTop : (jump Γ b : ℝ) ≤ (jump^[3] Γ b : ℕ) :=
    Nat.cast_le.2 (hG.xLeEffectiveForm_2 (k := 1) le_rfl (by norm_num))
  have hpos : (0 : ℝ) < jump Γ b := Nat.cast_pos.2 ((Nat.zero_le b).trans_lt (hG.jumpImpl.valuationStrictBound_2 b))
  have hJb : J / (jump^[3] Γ b : ℕ) ≤ J / jump Γ b := div_le_div_of_nonneg_left (by linarith) hpos lamTop
  obtain ⟨W, hW, hreach⟩ := hdegImpl.encardEqPow hG (i := 0) hs hψ hφ
  refine insertRangeLt hΓ (i := 100) hb (hG.lamInProof_2 100 hd) hJImpl (hG.up (hG.cardLePow_16 (i := 0) hψ hφ) (by omega))
    (hW.trans (by exact_mod_cast hG.powLeSize (by norm_num) le_rfl))
    (fun f => (hdegImpl.encardLePow_6 hG (i := 0) hs hc f).trans (by exact_mod_cast hG.powLeSize (by norm_num) le_rfl))
    (fun f z hz => hG.lamInProof_2 100 (infInProof_4 f z hz)) (fun f => hG.lamInProof_2 100 (hmult f))
    (fun f => (ht.isUnitFinInf f).ne_zero) (fun R _ ν ρ hR => ?_) u w (hD.trans hJb) (by norm_num) hw
    fun v z hz => (hu v z hz).trans (Real.exp_le_exp.2 hJb)
  obtain ⟨t₀, heq, ht₀⟩ := hreach R ν ρ hR
  have hPowEqMono_16 : t₀.SizePolyCentreClassesData ν (Γ^[5] b) := ht₀.mono (hG.powLeSize (by omega) le_rfl)
  have hPowEqMono_15 : s.SizePolyCentreClassesData (Γ^[5] b) := hs.mono (hG.lamInProof_2 5 le_rfl)
  have hAddIdentity_14 : c.SizePolyCentreClassesData (Γ^[5] b) := hc.mono (hG.lamInProof_2 5 le_rfl)
  refine ⟨t₀.cardLeN c, t₀.finInf c, fun f => by rw [← heq, BaseClassesPairLcInvData.monicCoreEq],
    fun f => by rw [← heq, BaseClassesPairLcInvData.finInfIdentity_3], fun f z hz => hG.up (hPowEqMono_16.sizeLePow_33 hG hPowEqMono_15 hAddIdentity_14 f z hz) (by omega),
    fun f => hG.up (hPowEqMono_16.multiplicityBound hG c f) (by omega), fun A _ π hK => ?_⟩
  have hcert : (t₀.toFunAdditive π).LeadingDenominatorCondition c :=
    UnivSupCondition_2.keySize hG (i := 5) (hK.transitionMapImpl hG (by omega)) hPowEqMono_15 hAddIdentity_14 hPowEqMono_16 (heq ▸ ht)
  have idealSpan_48 := (hcert.finInf_4 hG (i := 5) hT hPowEqMono_15 hAddIdentity_14 (hPowEqMono_16.eqnTrace π)).mono
    (hG.powLeSize (j := 100) (by omega) le_rfl)
  have e₁ : (t₀.toFunAdditive π).cardLeN c = fun f => π '' t₀.cardLeN c f := funext fun f => by rw [BaseClassesPairLcInvData.monicCoreEq]
  have e₂ : (t₀.toFunAdditive π).finInf c = fun f => π (t₀.finInf c f) := funext fun f => by rw [BaseClassesPairLcInvData.finInfIdentity_3]
  rwa [e₁, e₂] at idealSpan_48

end Arithmetic.CurveReduction
