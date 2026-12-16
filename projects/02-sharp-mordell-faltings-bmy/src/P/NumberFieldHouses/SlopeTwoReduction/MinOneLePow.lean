import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.SlopeTwoReduction.IsFormExpBound
import P.NumberFieldHouses.SlopeTwoReduction.MvPolynomialComputableGtMap
import P.NumberFieldHouses.BinaryFormHouses.Arithmetic
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm2
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace FactorialOrderCondition
variable {F : Type} [Field F] [NumberField F]

def finrankIdentityLowRange (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def clsInProof_9 (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def aevalLam (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def minOneLePow (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : FrameTopSideSideData r :=
  (j, some ⟨min (clsInProof_9 r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem elimEqInProof_2 (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (minOneLePow r (by omega) j o).e = clsInProof_9 r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [minOneLePow, FrameTopSideSideData.e, Option.elim, clsInProof_9]
  split_ifs with h <;> omega

theorem aevalLamPos {r o δ : ℕ} (hr : 2 ≤ r) (h : finrankIdentityLowRange r o δ) :
    0 < aevalLam r o ∧ δ ≤ aevalLam r o ∧ clsInProof_9 r o * aevalLam r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [aevalLam, clsInProof_9]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem orderLeAbcStatement {x : F} {t : ℕ} (hsize : (matrixIdentity_3 t : ℝ) * logFinrank_4 (order t) F ≤ AbcStatement.ht x)
    (hOrderBound : 40 ≤ logFinrank_4 (order t) F) : 8 * logFinrank_4 (order t) F ≤ AbcStatement.ht x := by
  have : (8 : ℝ) ≤ matrixIdentity_3 t := by
    have : 8 ≤ matrixIdentity_3 t := by
      simp only [matrixIdentity_3, cellInProof, maxCandidateOrder]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem mulLeAbcStatement_2 {x : F} {t : ℕ} (hsize : (matrixIdentity_3 t : ℝ) * logFinrank_4 (order t) F ≤ AbcStatement.ht x)
    (hOrderBound : 40 ≤ logFinrank_4 (order t) F) : 4 * (cellInProof t : ℝ) ≤ AbcStatement.ht x + logFinrank_4 (order t) F := by
  have : (cellInProof t : ℝ) ≤ matrixIdentity_3 t := by
    have : cellInProof t ≤ matrixIdentity_3 t := by
      have hm1 : 1 ≤ cellInProof t := by unfold cellInProof maxCandidateOrder; omega
      have h2 : 1 ≤ cellInProof t ^ 2 + order t := by nlinarith
      simp only [matrixIdentity_3]
      calc cellInProof t = cellInProof t * 1 := (mul_one _).symm
        _ ≤ cellInProof t * (cellInProof t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ cellInProof t := Nat.cast_nonneg _
  nlinarith

theorem renameEqGrpOver {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hDepPos_3 : ∀ k : Fin 2, depInProof 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
    rename (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.elimInrDep_2 Sum.inl hDepPos_3) (grpOver p (depInProof 2 (m + 1)) (PrimeFieldClosure p) h) =
      grpOver p (fun _ : Fin 2 ⊕ ι => m + 1) (PrimeFieldClosure p) (rename Sum.inl h) := by
  have key : (rename (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.elimInrDep_2 Sum.inl hDepPos_3)).comp (grpOver p (depInProof 2 (m + 1)) (PrimeFieldClosure p)) =
      (grpOver p (fun _ : Fin 2 ⊕ ι => m + 1) (PrimeFieldClosure p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.wittVectorEqAevalIdentity (p := p) (K := PrimeFieldClosure p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (naturalInProof_37 := depInProof 2 (m + 1)) (φ := Sum.inl) hDepPos_3 y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem powEqMul_9 (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [varLocalHeight, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(BinaryForms.arithmeticAllDegreesForm_7 F (x ^ n) x).1]

theorem orderIdentity_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuationIdentity v (x * y) = valuationIdentity v x + valuationIdentity v y := by
  unfold valuationIdentity
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem valuationIdentityIffExp (v : HeightOneSpectrum (𝓞 F)) : valuationIdentity v (1 : 𝓞 F) = 0 := by
  unfold valuationIdentity; rw [Ideal.span_singleton_one]
  have hnuImpl : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hnuImpl (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem orderIdentity_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : valuationIdentity v (x ^ n) = n * valuationIdentity v x := by
  induction n with
  | zero => simp [valuationIdentityIffExp]
  | succ n ih => rw [pow_succ, orderIdentity_2 v (pow_ne_zero _ hx) hx, ih]; ring

theorem xMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valuationIdentity v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem logBound_611 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ varLocalHeight x :=
  (Real.log_le_iff_le_exp (valuePos_54 hx v)).2 (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldLogCondition_4.expBound_26 v x)

theorem ordNonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ eNNRealLeMetric v := by
  have hvImpl : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvImpl)

theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem expBound_74 {eisensteinSeriesUpperHalfPlane normedFieldEqNorm lv θ R G addSubgroupInProof_2 : ℝ} (pyImpl : 0 < eisensteinSeriesUpperHalfPlane) (existsIsUnitFactorial_2 : 0 < normedFieldEqNorm) (hR : 0 < R) (hG : 0 ≤ G) (hCr : 0 ≤ addSubgroupInProof_2)
    (h1 : R * Real.log eisensteinSeriesUpperHalfPlane ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log normedFieldEqNorm) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = addSubgroupInProof_2) :
    eisensteinSeriesUpperHalfPlane ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * addSubgroupInProof_2 + addSubgroupInProof_2 * (R + 1) * θ) ≤ normedFieldEqNorm ^ k * Real.exp (G * θ) := by
  have key1Impl : G * Real.log eisensteinSeriesUpperHalfPlane ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have key2Impl : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have hDistGtToNNReal_2 : addSubgroupInProof_2 * ((R + 1) * θ - 2 * R) ≤ addSubgroupInProof_2 * Real.log normedFieldEqNorm := mul_le_mul_of_nonneg_left h2 hCr
  have e1 : eisensteinSeriesUpperHalfPlane ^ n = Real.exp (n * Real.log eisensteinSeriesUpperHalfPlane) := by rw [Real.exp_nat_mul, Real.exp_log pyImpl]
  have e2 : normedFieldEqNorm ^ k = Real.exp (k * Real.log normedFieldEqNorm) := by rw [Real.exp_nat_mul, Real.exp_log existsIsUnitFactorial_2]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem mvPolynomialNeIsHomogeneous {t : ℕ} (hCE : PrimeSubfieldCondition_9) (mvPolynomialInProof_1030 : IhCasesCondition 3 (arithmeticMonicCondition 3) (sizeDepthFactorial 3) (factorialInProof_7 3))
    (c : UniformlyEncardCondition F (order t) (transcendentalEqFinrank t) (IhCases (cellInProof t)) (FrameTopSideSideData (cellInProof t)) (FrameTopSideSideData (cellInProof t)) Unit)
    (hρ : c.ρ = FrameTopSideSideData.hNeBoundedDegree) (hw : c.w = expBound (cellInProof t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)))
    (hlam : ∀ f, c.lam f = submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) * f.expBound 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.mvPolynomialInProof_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)))
    (hmuImpl : ∀ f, c.mu f = fun _ => f.mvPolynomialInProof_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) * f.expBound 0)
    (hUseEqUniv : ∀ f, c.use f = Finset.univ) (hE : c.E = totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t))) :
    ∀ (p : ℕ) [Fact p.Prime], transcendentalEqFinrank t < p →
      ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ transcendentalEqFinrank t ∧
        grpOver p (fun _ : IhCases (cellInProof t) => order t) (PrimeFieldClosure p) (rename .inl h) ∈
          Submodule.span (PrimeFieldClosure p) {P | c.ClassesCondition p P} * submoduleDep p _ (PrimeFieldClosure p) 1 (transcendentalEqFinrank t) := by
  intro p _ hp
  have hr1 : 1 ≤ (cellInProof t) := by unfold cellInProof maxCandidateOrder; omega
  obtain ⟨hn1, -, hn3, hLeTransIdentity, hPowEqLeTrans_12⟩ := AbsAddThreeMonomialSingleAddTheory.addLtCard t
  have hcd : factorialInProof_7 3 (computableGt_3 t) ≤ transcendentalEqFinrank t := Nat.le_add_left _ _
  have hsq := AbsAddThreeMonomialSingleAddTheory.powBoundInProof_600 t
  have hPowEqMulLeMulOfNonnegLeft_11 : (cellInProof t) ^ 2 < p := by omega
  have hMem_37 : factorialInProof_7 3 (computableGt_3 t) < p := by omega
  have hbal : ((totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) : ℕ) : ℝ) ≤ transcendentalEqFinrank t := by
    exact_mod_cast hn3.trans (AbsAddThreeMonomialSingleAddTheory.computableGtBound_3 t)
  have hk : 4 * ((cellInProof t) ^ 2 + 2) * submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) + 1 ≤ transcendentalEqFinrank t := by
    generalize submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) = C at hLeTransIdentity hPowEqLeTrans_12 ⊢
    generalize cellInProof t ^ 2 = R2Impl at hn1 hPowEqLeTrans_12 ⊢
    generalize transcendentalEqFinrank t = k at hPowEqLeTrans_12 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((pNeNatDegree v : WittVectorSubfieldCarrier p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : WittVectorSubfieldCarrier p)).coeff 0 = (z : PrimeFieldClosure p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) z
    have h2 : (2 : PrimeFieldClosure p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [pNeNatDegree] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := mvPolynomialInProof_1030 (computableGt_3 t) p (PrimeFieldClosure p) (fun j => (pNeNatDegree j : WittVectorSubfieldCarrier p)) ((cellInProof t) ^ 2) hinj hPowEqMulLeMulOfNonnegLeft_11 hMem_37
  refine ⟨h, δ, listHeightLog, hhom, hδ.trans hcd, ?_⟩
  have hDepPos_3 : ∀ k : Fin 2, depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1) k = (fun _ : IhCases (cellInProof t) => (sizeDepthFactorial 3 (computableGt_3 t)) + 1) (Sum.inl k) := fun _ => rfl
  have huvInProof : ev (PrimeFieldClosure p) (depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (fun i => aevalIdentity p (fun _ : IhCases (cellInProof t) => (sizeDepthFactorial 3 (computableGt_3 t)) + 1) (PrimeFieldClosure p) (.inl i)) =
      rename (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.elimInrDep_2 Sum.inl hDepPos_3) :=
    ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.aevalIdentityEqRename (p := p) (K := PrimeFieldClosure p) (dep := fun _ : IhCases (cellInProof t) => (sizeDepthFactorial 3 (computableGt_3 t)) + 1)
      (naturalInProof_37 := depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (φ := Sum.inl) hDepPos_3
  have ho : order t = sizeDepthFactorial 3 (computableGt_3 t) + 1 := rfl
  have hEqInProof_34 : grpOver p (fun _ : IhCases (cellInProof t) => order t) (PrimeFieldClosure p) (rename .inl h) =
      rename (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.elimInrDep_2 Sum.inl hDepPos_3) (grpOver p (depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (PrimeFieldClosure p) h) :=
    (renameEqGrpOver (ι := FrameTopSideSideData (cellInProof t) × Fin 3) p (sizeDepthFactorial 3 (computableGt_3 t)) hDepPos_3 h).symm
  rw [hEqInProof_34]
  refine Submodule.span_induction (p := fun x _ => rename (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.elimInrDep_2 Sum.inl hDepPos_3) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ submoduleDep p (depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (PrimeFieldClosure p) 1 (2 * ((submoduleInProof_26 (sizeDepthFactorial 3 (computableGt_3 t)) : ℝ) * ((computableGt_3 t) + (arithmeticMonicCondition 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.renameMemSubmoduleDep (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : IhCases (cellInProof t) => (sizeDepthFactorial 3 (computableGt_3 t)) + 1) (naturalInProof_37 := depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (φ := Sum.inl) (ω := 1) hDepPos_3 fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((submoduleInProof_26 (sizeDepthFactorial 3 (computableGt_3 t)) : ℝ) * ((computableGt_3 t : ℝ) + (arithmeticMonicCondition 3 : ℝ)))) =
            ((totalDegreeNatDegree (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) : ℕ) : ℝ) := by
          push_cast [totalDegreeNatDegree]; ring
        exact h1.trans (h2.le.trans hbal)
      · have := hCE p (cellInProof t) (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) (transcendentalEqFinrank t) f P hr1 hk hP
        rw [huvInProof] at this
        rw [hρ, hw, hΛ, hlam, hμ, hmuImpl, hUseEqUniv, hE]
        exact this
    · refine ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory.renameMemSubmoduleDep (p := p) (K := PrimeFieldClosure p)
          (dep := fun _ : IhCases (cellInProof t) => (sizeDepthFactorial 3 (computableGt_3 t)) + 1) (naturalInProof_37 := depInProof 2 ((sizeDepthFactorial 3 (computableGt_3 t)) + 1)) (φ := Sum.inl) (ω := 1) hDepPos_3 fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ transcendentalEqFinrank t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end FactorialOrderCondition

theorem hordBoundHsize : FactorialOrderCondition := by
  intro hFE baseInProof_25 onePointData haveILimUnder hordBound hCE mvPolynomialInProof_1030 F _ _ x t hx0 hx1 hsize hradImpl
  set r := cellInProof t with aevalCoeff_6
  set l := computableGt_3 t with computableGt_294
  set m := sizeDepthFactorial 3 (computableGt_3 t) with hMulEqUnits
  set s := arithmeticMonicCondition 3 with hs_defImpl
  set C := submoduleMaxBeta_4 s l m with hvalidInProof
  have hr2Impl : 2 ≤ r := by simp only [aevalCoeff_6, cellInProof, maxCandidateOrder]; omega
  obtain ⟨Δ, hValueNonneg_26, hMulEqHcomapEq, hOrder_18, hOrderBound⟩ := hFE F (order t) (by simp [order])
  set ν := logFinrank_4 (order t) F with logFinrankOrder
  have h8Impl : 8 * ν ≤ AbcStatement.ht x := FactorialOrderCondition.orderLeAbcStatement hsize hOrderBound
  obtain ⟨a, b, hB, hN⟩ := baseInProof_25 F x Δ ν hx0 hx1 hValueNonneg_26 hOrder_18 h8Impl
  set θ := AbcStatement.ht x + ν with hpqInProof
  have hMulEqHsize : 4 * (r : ℝ) ≤ θ := FactorialOrderCondition.mulLeAbcStatement_2 hsize hOrderBound
  obtain ⟨S0, j, j', hG1Impl, hG2Impl, hHordBound_3, logCurveArea⟩ := hordBound F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => valuationIdentity v (aevalNeIdeal (j v) a b) with heightOneSpectrumValuationIdentity
  set S := S0.filter (fun v => FactorialOrderCondition.finrankIdentityLowRange r (o v) (valuationIdentity v Δ)) with consInProof_35
  set cls : HeightOneSpectrum (𝓞 F) → FrameTopSideSideData r := fun v => FactorialOrderCondition.minOneLePow r (by omega) (j v) (o v) with clsHeightOneSpectrum
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => FactorialOrderCondition.aevalLam r (o v) with cardInProof_146
  have hEncodeBoundEqBy : ∀ f : FrameTopSideSideData r, ∃ aevalMemSubmodule_2 : Fin 3 → 𝓞 F, ExpBoundCondition f Δ θ a b aevalMemSubmodule_2 ∧
      (∀ v ∈ S, cls v = f → valuationIdentity v (aevalMemSubmodule_2 0) = y v ∧ valuationIdentity v (aevalMemSubmodule_2 2) = valuationIdentity v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (aevalMemSubmodule_2 0)) ≤ (r - 1) * θ +
        Real.log (v ((aevalNeIdeal f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (aevalMemSubmodule_2 2))) := by
    intro f
    obtain ⟨j0Impl, i⟩ := f
    cases i with
    | none =>
      obtain ⟨aevalMemSubmodule_2, hF, hvImpl⟩ := haveILimUnder F x Δ θ a b r j0Impl hr2Impl hMulEqHsize hB
      exact ⟨aevalMemSubmodule_2, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, FactorialOrderCondition.minOneLePow]), fun _ => hvImpl⟩
    | some i =>
      obtain ⟨aevalMemSubmodule_2, hF, hvImpl⟩ := onePointData F x Δ θ a b r (j0Impl, some i) (S.filter (fun v => cls v = (j0Impl, some i))) y hB rfl
        (fun v hvImpl => by
          obtain ⟨hvSImpl, hc⟩ := Finset.mem_filter.1 hvImpl
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 hvSImpl
          have hj : j v = j0Impl := congrArg Prod.fst hc
          have he : FrameTopSideSideData.e ((j0Impl, some i) : FrameTopSideSideData r) = FactorialOrderCondition.clsInProof_9 r (o v) := by
            rw [← hc]; exact FactorialOrderCondition.elimEqInProof_2 r hr2Impl _ hk.1
          obtain ⟨h1, h2, h3⟩ := FactorialOrderCondition.aevalLamPos hr2Impl hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨aevalMemSubmodule_2, hF, fun v hvSImpl hc => hvImpl v (Finset.mem_filter.2 ⟨hvSImpl, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using hEncodeBoundEqBy
  set z : IhCases r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with algebraMapInProof_189
  set g : FrameTopSideSideData r → ℕ := fun f => f.mvPolynomialInProof_4 s l m with finitePlaceLog_9
  set hMaxIdentity_3 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((aevalNeIdeal (j' v) a b : 𝓞 F) : F)) with infinitePlaceLog_2
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : FrameTopSideSideData r) * hMaxIdentity_3 v / r - 2 * r * C with aevalAppend
  have realInProof_32 : 0 ≤ ν := by linarith
  have hDivNonnegIdentity : 0 ≤ AbcStatement.ht x := by linarith
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hflatImpl : ∀ w : 𝓞 F, Δ ∣ w → RedBaseCondition (order t) w := by
    rintro w ⟨c, rfl⟩; exact hMulEqHcomapEq c
  have heightLeFinrank : logFinrank_4 (order t) F ≤ θ ∧ totalDegreeNatDegree s l m ≤ transcendentalEqFinrank t ∧ ∀ q, 0 < expBound r q ∧ expBound r q ≤ transcendentalEqFinrank t ∧
      RedBaseCondition (order t) (z q) ∧ varLocalHeight (z q) ≤ expBound r q * θ := by
    refine ⟨by linarith, (AbsAddThreeMonomialSingleAddTheory.addLtCard t).2.2.1.trans (AbsAddThreeMonomialSingleAddTheory.computableGtBound_3 t), fun q => ?_⟩
    obtain ⟨hw1, hw2Impl⟩ := AbsAddThreeMonomialSingleAddTheory.finsuppBound t q
    refine ⟨hw1, hw2Impl, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact hflatImpl _ hB.mem.1
        · exact hflatImpl _ hB.mem.2.1
      · exact hflatImpl _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show varLocalHeight a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show varLocalHeight b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [aevalNeIdeal, pNeNatDegree] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : FrameTopSideSideData r, (∃ D, IsFormImpl (transcendentalEqFinrank t) (expBound r) (FrameTopSideSideData.hNeBoundedDegree f) D) ∧
      aeval z (FrameTopSideSideData.hNeBoundedDegree f) = 0 := fun f => ⟨⟨_, AbsAddThreeMonomialSingleAddTheory.isFormExpBound t f⟩, by
    have h := (hF f).2
    simp only [FrameTopSideSideData.hNeBoundedDegree, aevalNeIdeal, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (pNeNatDegree f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [aevalNeIdeal] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : FrameTopSideSideData r, IsFormImpl (transcendentalEqFinrank t) (expBound r) (X (.inr (f, 2)) ^ C) (C * f.expBound 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (IhCases r) ℤ) ≠ 0 ∧
      varLocalHeight (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (IhCases r) ℤ)) ≤ ((C * f.expBound 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨AbsAddThreeMonomialSingleAddTheory.isFormGtEval_3 t _ (AbsAddThreeMonomialSingleAddTheory.computableGtBound_3 t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (FactorialOrderCondition.powEqMul_9 _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * varLocalHeight (z (.inr (f, 2))) ≤ C * (f.expBound 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.expBound 2 * θ := by ring
  have htermImpl : ∀ f : FrameTopSideSideData r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      IsFormImpl (transcendentalEqFinrank t) (expBound r) (X (.inr (f, 0)) ^ g f) (g f * f.expBound 0) ∧
      varLocalHeight (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (IhCases r) ℤ)) ≤ ((g f * f.expBound 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨AbsAddThreeMonomialSingleAddTheory.isFormGtEval_3 t _ (AbsAddThreeMonomialSingleAddTheory.subBound_2 t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (FactorialOrderCondition.powEqMul_9 _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * varLocalHeight (z (.inr (f, 0))) ≤ g f * (f.expBound 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.expBound 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (IhCases r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v hvImpl _ _
    rw [map_pow, aeval_X]
    refine FactorialOrderCondition.xMemAsIdeal v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [FactorialOrderCondition.orderIdentity_3 v h0]
    have h1 := (hfin (cls v) v hvImpl rfl).1
    show g (cls v) * y v ≤ g (cls v) * valuationIdentity v (tt (cls v) 0)
    rw [h1]
  have hUnivMembership_2 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : FrameTopSideSideData r), 0)) ^ g (j' v, none) : MvPolynomial (IhCases r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * FrameTopSideSideData.expBound ((j' v, none) : FrameTopSideSideData r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : FrameTopSideSideData r), 2)) ^ C : MvPolynomial (IhCases r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * FrameTopSideSideData.expBound ((j' v, none) : FrameTopSideSideData r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : FrameTopSideSideData r) rfl v
    have hY0Impl : z (.inr (((j' v, none) : FrameTopSideSideData r), 0)) ≠ 0 := ((hF _).1 0).1
    have hn0Impl : z (.inr (((j' v, none) : FrameTopSideSideData r), 2)) ≠ 0 := ((hF _).1 2).1
    have pYImpl := FactorialOrderCondition.valuePos_54 hY0Impl v
    have existsIsUnitFactorial_2 := FactorialOrderCondition.valuePos_54 hn0Impl v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hw2Impl : FrameTopSideSideData.expBound ((j' v, none) : FrameTopSideSideData r) 2 = r + 1 := rfl
    have hw0 : FrameTopSideSideData.expBound ((j' v, none) : FrameTopSideSideData r) 0 = 1 := rfl
    have hb := FactorialOrderCondition.expBound_74 pYImpl existsIsUnitFactorial_2 hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [hw2Impl, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [aevalAppend, infinitePlaceLog_2])
    all_goals ring
  have hLeadDistinct : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = cellInProof t ∧ y v = o v / cellInProof t ∧ cellInProof t ^ 2 ≤ o v := by
    intro v hvImpl
    have hk := (Finset.mem_filter.1 hvImpl).2
    have he := FactorialOrderCondition.elimEqInProof_2 r hr2Impl (j v) hk.1
    simp only [FactorialOrderCondition.clsInProof_9] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, FactorialOrderCondition.aevalLam, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show FactorialOrderCondition.aevalLam r (o v) = o v / r; simp [FactorialOrderCondition.aevalLam, ho], Nat.le_of_not_lt ho⟩
  have hValuationIdentityEqBy : ∀ v ∈ S0, v ∉ S → o v ≤ cellInProof t ^ 2 * valuationIdentity v Δ := by
    intro v hvImpl hvSImpl
    have hnk : ¬ FactorialOrderCondition.finrankIdentityLowRange r (o v) (valuationIdentity v Δ) := fun hk => hvSImpl (Finset.mem_filter.2 ⟨hvImpl, hk⟩)
    unfold FactorialOrderCondition.finrankIdentityLowRange at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (valuationIdentity v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * varLocalHeight Δ ≤ ν := by
    have := FactorialOrderCondition.unfoldFinrankLe (F := F)
    have h3 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hAddBound_28 : ∀ v, 0 ≤ hMaxIdentity_3 v := fun v => by
    have h1 := FactorialOrderCondition.logBound_611 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := DroppedLeTsubAddTheory.mvPolynomialComputableGtMap t (Finset.filter_subset _ S0) o (fun v => valuationIdentity v Δ) y cls eNNRealLeMetric j'
    (fun v => (v.mult : ℝ)) hMaxIdentity_3 (fun v => FactorialOrderCondition.ordNonneg v) (fun v => Nat.cast_nonneg _) hd hAddBound_28 hLeadDistinct
    hValuationIdentityEqBy hG1Impl hG2Impl hHordBound_3 logCurveArea hL (DroppedLeTsubAddTheory.logFinrankBound_4 t F) hsize hradImpl
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * eNNRealLeMetric v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((transcendentalEqFinrank t : ℝ) ^ 3 * θ) := hb'
  have hordC : ∀ v ∈ S, valuationIdentity v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (IhCases r) ℤ)) = C * valuationIdentity v Δ := by
    intro v hvImpl
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, FactorialOrderCondition.orderIdentity_3 v h0]
    show C * valuationIdentity v (tt (cls v) 2) = _
    rw [(hfin (cls v) v hvImpl rfl).2]
  have hMatrixBound : (finrank ℚ F : ℝ) * (((totalDegreeNatDegree s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - valuationIdentity v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (IhCases r) ℤ))) *
        eNNRealLeMetric v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [hordC v hvImpl]
  refine ⟨UniformlyEncardCondition.mk θ (expBound r) z FrameTopSideSideData.hNeBoundedDegree (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.expBound 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.expBound 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (totalDegreeNatDegree s l m)
      heightLeFinrank hrel hlead htermImpl hfinite hUnivMembership_2 hbounded hMatrixBound, ?_, ?_, ?_⟩
  · show AbcStatement.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * logFinrank_4 (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (AbcStatement.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact FactorialOrderCondition.mvPolynomialNeIsHomogeneous hCE mvPolynomialInProof_1030 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end Arithmetic.Flat.One
