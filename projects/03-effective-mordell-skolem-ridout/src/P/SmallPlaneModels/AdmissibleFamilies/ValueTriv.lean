module
public import P.SmallPlaneModels.AdmissibleFamilies.PolyRatio
import P.SmallPlaneModels.AdmissibleFamilies.Trans
import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalDerivative

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (h : C.ValuationFilterCondition_3 J b)
include hG hs h

omit hs h in
private theorem xLeJump_4 {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ jump^[k] G b :=
  hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm hn hx) hk

omit hs in
private theorem monoLam_2 {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.PolyCondition J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.PolyCondition J c' (G^[i + 11] b) w :=
  SizeMaxSizeCondition.trans hG hw ((h.toAffinePoint_4 c' c).mono (hG.lamInProof_2 i le_rfl)) ((h.toAffinePoint_5 c' c).mono (hG.lamInProof_2 i le_rfl))

omit hs in
private theorem monoLam_5 (c c' : s.σ.Γ) : C.PolyCondition J c (G^[14] b) (C.existsIsRelPrimePderiv c') :=
  SizeMaxSizeCondition.polynomialAevalAeval hG (i := 4) ((h.toAffinePoint_4 c c').mono (hG.lamInProof_2 4 le_rfl))
    ((h.toAffinePoint_5 c c').mono (hG.lamInProof_2 4 le_rfl)) ((sizeMax X.F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG (i := 0) (h.kerEqIdeal c'))

omit hs in
theorem ValuationFilterCondition_3.existsIsRelPrimePderiv (c c' : s.σ.Γ) : C.PolyCondition J c (jump G b) (C.existsIsRelPrimePderiv c') :=
  (monoLam_5 hG h c c').mono (xLeJump_4 hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem monoLam_4 (c : s.σ.Γ) (η : s.ArithmeticCarrierCarrier) : C.PolyCondition J c (G^[7] b) (C.functionFieldInProof_4 η) := by
  rcases η with c' | v
  · exact (h.toAffinePoint_4 c c').mono (hG.lamInProof_2 7 le_rfl)
  · have hπ : C.PolyCondition J c (G^[5] b) (aeval (C.toAffinePoint_4 s.σ.chartSize) C.π) :=
      SizeMaxSizeCondition.aeval hG (i := 0) (h.toAffinePoint_4 c _) h.poly
    have ha : (sizeMax X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.lamInProof_2 5 (h.value _)
    have hd : (sizeMax X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((sizeMax X.F J).coordLeWithZero hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact SizeMaxSizeCondition.evalLePow hG (SizeMaxSizeCondition.intermediateFieldGt hG hπ (SizeMaxSizeCondition.const ha)) (SizeMaxSizeCondition.const hd)

private theorem monoLamModel (c : s.σ.Γ) (η : s.ArithmeticCarrierCarrier) : C.PolyCondition J c (G^[15] b) (C.inlInr_31 η) := by
  rcases η with c' | v
  · exact SizeMaxSizeCondition.pow hG (monoLam_5 hG h c c') (hG.up (hs.model.powBoundInProof_39 hG (i := 0)) (by omega))
  · have hr : ∀ q, (sizeMax X.F J).size (RootParFinrankBoundJacData.arithmeticInProof_24 C.a q) ≤ G^[2] b := fun q => by
      unfold RootParFinrankBoundJacData.arithmeticInProof_24
      exact (sizeMaxBound _ _).trans (hG.add_memInProof ((sizeMax X.F J).coordLeWithZero hG (i := 0) (h.value _) (h.value _))
        ((sizeMax X.F J).coordLeWithZero hG (i := 0) (h.value _) (h.value _)))
    have hp := (sizeMax X.F J).sizeLePow_18 hG (hG.up (hG.cardLePow_4 (i := 0) hs.branch.values) (by omega)) hr v
    exact (SizeMaxSizeCondition.aeval hG (i := 7) (monoLam_4 hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem fieldIdentityTriv_2 (c : s.σ.Γ) (η : s.ArithmeticCarrierCarrier) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) k (G^[5] b) t) : C.PolyCondition J c (G^[55] b) ((C.fieldIdentity η).triv k t) := by
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G s.σ.chartSize) ≤ G^[15] b := hG.lamInProof_2 15 (h.kerEqIdeal _)
  have hr := (C.rangeInProof s.σ.chartSize).fieldIdentity_2.aevalAevalDerivative_2 hG hE (derivationRatFunc X.F X.x)
    ((monoLam_4 hG h s.σ.chartSize η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.PolyCondition J s.σ.chartSize (G^[41] b) (C.inlInr_31 η) :=
    (monoLamModel hG hs h s.σ.chartSize η).mono (hG.up le_rfl (by omega))
  have hw := SizeMaxSizeCondition.mul hG (i := 43)
    (SizeMaxSizeCondition.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (SizeMaxSizeCondition.pow hG hM hk'))
    ((SizeMaxSizeCondition.pow hG (SizeMaxSizeCondition.fderivIdentity hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.fieldIdentity η).triv k t = t / derivationRatFunc X.F X.x (C.toAffinePoint_4 s.σ.chartSize) ^ k * C.inlInr_31 η ^ k *
      (derivationRatFunc X.F X.x (C.functionFieldInProof_4 η) / derivationRatFunc X.F X.x (C.toAffinePoint_4 s.σ.chartSize))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.functionFieldDistinct η
    have h0 := (C.rangeInProof s.σ.chartSize).lamNeZero.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.trivEqPow, PairHeightOneSpectrumRangeLaData.fieldIdentity]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact monoLam_2 hG h (i := 44) hw c

theorem ValuationFilterCondition_3.triv (c : s.σ.Γ) (η : s.ArithmeticCarrierCarrier) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) k b t) : C.PolyCondition J c (jump^[3] G b) ((C.fieldIdentity η).triv k t) :=
  (fieldIdentityTriv_2 hG hs h c η (hG.lamInProof_2 5 hk) (ht.mono (hG.lamInProof_2 5 le_rfl))).mono
    (xLeJump_4 hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem ValuationFilterCondition_3.jumpInProof (c : s.σ.Γ) (η : s.ArithmeticCarrierCarrier) {f : BranchCarrier s.σ.g → X.K}
    (hf : ∀ a, X.MemBijectiveKerSmallAevalAevalData J e (la s.σ.chartSize) a.1.1 b (f a)) (a : BranchCarrierCarrier s.σ.g) :
    C.PolyCondition J c (jump^[4] G b) (C.jumpInProof f η a) := by
  refine SizeMaxSizeCondition.mono ?_ (xLeJump_4 hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact fieldIdentityTriv_2 hG hs h c η (finsuppBound hG (i := 0) hs.model.genusImpl a.1) ((hf a).mono (hG.lamInProof_2 5 le_rfl))
  · exact (h.toAffinePoint_5 c _).mono (hG.lamInProof_2 55 le_rfl)
  · exact (monoLamModel hG hs h c η).mono (hG.up le_rfl (by omega))

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
