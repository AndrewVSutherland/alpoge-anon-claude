import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

private theorem mulEqMulVec {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : ValuationSubringFintyCondition φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hvImpl : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hvImpl]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem matrixCons_3 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : TopBotCondition φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [natDegreeIdentity, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem keyCoeff {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (N : Matrix 𝒜 𝒜' (WittVectorSubfieldCarrier p)) (h : OrthonormalCondition (M * N)) : OrthonormalCondition M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold OrthonormalCondition at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem oneIdentity_86 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmapImpl := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmapImpl
  rw [← hmapImpl, h]
  simp

private def isLocalRingResidueField (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surjectiveInProof_15 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (isLocalRingResidueField q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, oneIdentity_86 h, Matrix.one_mulVec]

private theorem zModEqMulVec (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    isLocalRingResidueField q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [isLocalRingResidueField, Matrix.mulVec, dotProduct]

private theorem zModIdentity_122 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : isLocalRingResidueField q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [isLocalRingResidueField, Matrix.mulVec, dotProduct]

private theorem matrixCast_12 {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.idealMvPowerSeries} {w' : σ → 𝒜' → A.idealMvPowerSeries} (h : TopBotCondition φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1) := by
  ext α l'
  simp [Matrix.mul_apply, matrixCons_3 h hL α l', map_sum]

theorem arithmeticCont : HeightTransferCondition_11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPInProof_14, -, -, -, -, -, -, onePointInfty_2, hZInProof, hconstInProof, -, -, hPInProof_6,
    liftCondition_216, -, primesCondition_5, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : subgroupEquiv) (x : A.M.F), A.resInProof P (g • x) = g • A.resInProof P x :=
    fun g x => SubmoduleMaskElimMaskData.resIdentity_5 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (primesCondition_5 _ Z E p' p hE hp')
    have h2 : dist (A.resInProof P y') (A.resInProof P y) ≤ dist y' y := by
      simpa using (SubmoduleMaskElimMaskData.distBound_3 P).dist_le_mul y' y
    linarith [dist_triangle (A.resInProof P y') (A.resInProof P y) (S.mvPolynomialEqAeval w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.resInProof P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.resInProof P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [SubmoduleMaskElimMaskData.resIdentity, hc.matrixNeZero.smul _ _ _ _ hE.1 hF, RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.resInProof P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.resInProof P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.resInProof P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.matrixNeZero.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := distBound (A.resInProof P y) (A.resInProof P y') u v
    linarith [dist_triangle (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' hZImpl hoff hpullImpl
    obtain ⟨L, R, indepInProof_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCondition_2 P w' := by
      refine keyCoeff _ (R.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) ?_
      rw [hW, Matrix.mul_assoc, oneIdentity_86 indepInProof_39, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalRingResidueField _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealIdentity φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealIdentity, hL]
    have h1 := hconstInProof _ Z' E' (p - p') (eNNRealIdentity φ Z') (isLocalRingResidueField _ L) hEImpl (surjectiveInProof_15 _ indepInProof_39) hq
    have h2 := onePointInfty_2 _ _ _ _ _ _ h1 (liftCondition_216 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hZInProof _ _ _ _ h2 (fun α => (hZImpl α).locInProof g) g⁻¹
    have hZZ : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g Z) = Z := by
      rw [← hPInProof_14, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.resInProof P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => isLocalRingResidueField _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zModIdentity_122 _ L _ α
    have hback : (fun α => ResidueGeometry.moveVar g (ResidueGeometry.moveVar g⁻¹
        (fun ω => isLocalRingResidueField ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => isLocalRingResidueField _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => isLocalRingResidueField ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : ResidueGeometry.IsUniformLocal fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zModIdentity_122] using h1.1
    change dist (A.resInProof P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.matrixNeZero.pull E' L _ a hEImpl.1 hU hF, ← hΦ, ← hback, ← hc.matrixNeZero.zMod_5 _ _ a g h3.1 hF,
      hred, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZImpl ⟨E₀, distInProof_12⟩ hoff hpullImpl hs
    obtain ⟨L, R, indepInProof_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCondition_2 P w' := keyCoeff _ (L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalRingResidueField _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealIdentity φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealIdentity, hL]
    have h1 := hconstInProof _ Z E₀ p (eNNRealIdentity φ Z) (isLocalRingResidueField _ L) distInProof_12 (surjectiveInProof_15 _ indepInProof_39) hq
    have h2 := hZInProof _ _ _ _ h1 (fun β => (ResidueGeometry.Loc.productSubmodules hZImpl).comp fun v => φ v β) g
    have h3 := onePointInfty_2 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => isLocalRingResidueField _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zModIdentity_122 _ L _ α
    have hU : ResidueGeometry.IsUniformLocal fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zModIdentity_122] using h1.1
    have hOneBound_24 : dist (A.resInProof P (g • y))
        (S.ξ P.1 (fun α => ResidueGeometry.moveVar g fun ω => isLocalRingResidueField _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.matrixNeZero.zMod_5 _ _ a g h1.1 hF', hΦ, hc.matrixNeZero.pull E₀ L _ a distInProof_12.1 hU hF', ← hW, hred,
        _root_.dist_smul]
      exact hR E₀ distInProof_12
    have hmodImpl := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hEImpl.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hEImpl.2
    have differentiableOnEqExp : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(ResidueGeometry.H fun ω =>
        ResidueGeometry.moveVar g (fun ω => isLocalRingResidueField _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.memOfValuationLeOne)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hPInProof_6 _ Z' _ E' (p + p') p'' h3 hEImpl hs α
      have h6Impl := mul_le_mul_of_nonneg_left differentiableOnEqExp (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hOneBound_31 := hmodImpl.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.resInProof P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hOneBound_24 hOneBound_31
      _ = _ := by
        rw [SubReadSurjReadData.binEntropyBound]
        ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
