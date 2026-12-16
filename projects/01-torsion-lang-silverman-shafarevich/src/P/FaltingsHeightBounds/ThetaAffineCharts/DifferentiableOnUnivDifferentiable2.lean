module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamMemO
public import P.FaltingsHeightBounds.ThetaAffineCharts.DifferentiableOnUnivDifferentiable
public import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
public import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology InterSubsetInterComplInterTheory

private def matrixInProof_433 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem matrixIdentity_1303 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (hq0Impl : q z ≠ 0) :
    (matrixInProof_433 (fun s w => h s w / q w) z).det =
      (matrixInProof_433 h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have hIsUnitEqDetMul : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t addBoundCls
      have hNeInProof : a ≠ t := fun h => lt_irrefl _ (h ▸ addBoundCls)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ addBoundCls
      simp [hU, hNeInProof, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv hq0Impl).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have hfunImpl : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [hfunImpl, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have hmat : matrixInProof_433 (fun s w => h s w / q w) z =
      (q z)⁻¹ • (matrixInProof_433 h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [matrixInProof_433, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [matrixInProof_433, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [hmat, Matrix.det_smul, Matrix.det_mul, hIsUnitEqDetMul, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ hq0Impl), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0Impl),
    one_mul]

private theorem matrixElimEqMatrix_2 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → CharZeroDerivationRankGermData g M) :
    matrixElim M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (matrixInProof_433 (fun s w => expInProof_2 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (matrixInProof_433 _ z), matrixElim]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [matrixInProof_433, Matrix.reindex_apply]

private theorem matrixIdentity_1212 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (matrixInProof_433 h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [matrixInProof_433, Matrix.det_succ_column_zero]
  rfl

private theorem valueNeZero_325 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : TopFormModel L K g) : m.algebraMapCoeff L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, hspImpl⟩ := intermediateFieldAdjoin_3 existsBasisLinearIndependent
    formallyEtaleOfIsSeparable L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := MatrixPrimesCondition.exteriorPowerNeZero (Module.Basis.mk hli hspImpl.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [TopFormModel.algebraMapCoeff, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem differentiableOnUnivDifferentiable_2 : MatrixSiegelCondition_135 := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ helimInProof b e V hyb hW
  have existsMemOfMeasureNeZeroOfAe := evalNeEq lamLamBound arithmeticAbelianHeights_11
  have hS : UltrafilterTendstoTendstoCharZero i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (lamLamBound g M τ hτ c).differentiableOn,
    fun Q hQ => existsMemOfMeasureNeZeroOfAe g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c := hS.differentiable
  set c₀ := arithmeticAbelianHeights_5 (g := g) hM with hc₀
  set r : Fin (g + 1) → intermediateFieldInProof_4 hM ρ := fun j => expInProof_10 hM ρ (e j) with hr
  set mulEqSubmonoid : Fin (g + 1) → intermediateFieldInProof_4 hM ρ :=
    fun k => algebraMap L (intermediateFieldInProof_4 hM ρ) ((-1 : L) ^ (k : ℕ)) with hUBound_5
  have hx'UInProof_3 := fun k : Fin (g + 1) => differentiableOnUnivDifferentiable lamLamBound existsMemOfMeasureNeZeroOfAe g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J hJImpl fderivInProof_27 using hx'UInProof_3
  have hω : (∑ k, mulEqSubmonoid k * r k * J k) = V * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) := by
    apply smul_left_injective (intermediateFieldInProof_4 hM ρ) (valueNeZero_325 m₀)
    show (∑ k, mulEqSubmonoid k * r k * J k) • m₀.algebraMapCoeff L _ =
      (V * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)) • m₀.algebraMapCoeff L _
    rw [mul_smul, ← hW, exteriorPowerMulti, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJImpl k, smul_smul]
    simp [hUBound_5, hr]
  have hValuePos_26 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := lamBoundAlgebraMap g M τ hτ c₀
    have h1 := valueEqZero_369 hρ h0 z
    simp [integralClosureLocalRing, mvPolynomialEval_3] at h1
    exact hz h1
  have infinitePlaceInProof_41 : ∀ c, ∀ᶠ z in filterInProof_15 g, ∀ᶠ w in 𝓝 z,
      expInProof_2 M τ w c₀ ≠ 0 ∧
        equivRefl_2 i τ (expInProof_10 hM ρ c) w = expInProof_2 M τ w c / expInProof_2 M τ w c₀ := by
    intro c
    have h1 := equivReflDistinct hS hValuePos_26 (P := X c) (k := ((expInProof_10 hM ρ c : _) : F)) rfl
    filter_upwards [filterInProof_26 h1] with z hz
    filter_upwards [hz] with w hw
    simpa [integralClosureLocalRing, mvPolynomialEval_3] using hw
  have hFilterEqPow : ∀ k, ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (mulEqSubmonoid k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [equivReflIdentity_2 (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [hUBound_5]
    simpa using hz
  have hopen : ∀ᶠ z in filterInProof_15 g,
      (∀ k, ∀ᶠ w in 𝓝 z, expInProof_2 M τ w c₀ ≠ 0 ∧
        equivRefl_2 i τ (r k) w = expInProof_2 M τ w (e k) / expInProof_2 M τ w c₀) ∧
      (∀ k, equivRefl_2 i τ (mulEqSubmonoid k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, equivRefl_2 i τ (mulEqSubmonoid k * r k * J k) z =
        equivRefl_2 i τ (mulEqSubmonoid k * r k) z * equivRefl_2 i τ (J k) z) ∧
      (∀ k, equivRefl_2 i τ (mulEqSubmonoid k * r k) z = equivRefl_2 i τ (mulEqSubmonoid k) z * equivRefl_2 i τ (r k) z) ∧
      equivRefl_2 i τ (∑ k, mulEqSubmonoid k * r k * J k) z = ∑ k, equivRefl_2 i τ (mulEqSubmonoid k * r k * J k) z ∧
      equivRefl_2 i τ (V * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)) z =
        equivRefl_2 i τ V z * equivRefl_2 i τ (algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)) z ∧
      equivRefl_2 i τ (algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => infinitePlaceInProof_41 (e k)).and ((eventually_all.2 hFilterEqPow).and
      ((eventually_all.2 fun k => equivReflIdentity hS (mulEqSubmonoid k * r k) (J k)).and
      ((eventually_all.2 fun k => equivReflIdentity hS (mulEqSubmonoid k) (r k)).and
      ((equivReflIdentity_4 hS Finset.univ fun k => mulEqSubmonoid k * r k * J k).and
      ((equivReflIdentity hS V _).and (equivReflIdentity_2 hS _))))))
  filter_upwards [measureMonoNull hopen, helimInProof, ae_all_iff.2 fderivInProof_27] with z hz hDistStrictBound hJz
  obtain ⟨hDistLeE, heightLeFinrank, hm1, hm2Impl, hsum, hMonotoneEqMono, hya⟩ := hz
  have hSelfOfNhdsIdentity_4 := fun k => (hDistLeE k).self_of_nhds
  have hq0Impl : expInProof_2 M τ z c₀ ≠ 0 := (hSelfOfNhdsIdentity_4 0).1
  have hderImpl : ∀ k (v : Fin g → ℂ), fderiv ℂ (equivRefl_2 i τ (r k)) z v =
      fderiv ℂ (fun w => expInProof_2 M τ w (e k) / expInProof_2 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((hDistLeE k).mono fun w hw => hw.2)]
  have hkeyImpl : equivRefl_2 i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      matrixElim M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        expInProof_2 M τ z c₀ ^ (g + 1) := by
    rw [matrixElimEqMatrix_2, ← matrixIdentity_1303 _ _ z (fun s => hdiff _ z) (hdiff _ z) hq0Impl,
      matrixIdentity_1212, ← hDistStrictBound, ← map_pow, ← hya, ← hMonotoneEqMono, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, hm2Impl, heightLeFinrank, (hSelfOfNhdsIdentity_4 k).2, mul_assoc, hJz k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact hderImpl _ _
  have hb : expInProof M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have hMulNePiNeZero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show equivRefl_2 i τ V z = _
  rw [matrixElim_4, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hMulNePiNeZero) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ hq0Impl))]
  rw [eq_div_iff (pow_ne_zero _ hq0Impl)] at hkeyImpl
  linear_combination hkeyImpl

end Arithmetic.AbelianHeights
