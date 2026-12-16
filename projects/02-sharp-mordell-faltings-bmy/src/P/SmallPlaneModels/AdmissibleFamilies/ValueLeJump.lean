module
public import P.SmallPlaneModels.AdmissibleFamilies.OriginValueCondition
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableGtIdentity2
public import P.SmallPlaneModels.AdmissibleFamilies.FinitePlaceLeValue2
public import P.SmallPlaneModels.BranchClasses.ClassesBase

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω ψ φ : Type}

theorem PivotSecondPowerLcInvData.evalIffIdentity_16 (c : PivotSecondPowerLcInvData s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q computableGt_4 : R) (f : φ) (j : BranchCarrierCarrier s.σ.g) : g (c.evalIff q computableGt_4 f j) = c.evalIff (g q) (g computableGt_4) f j := by
  rcases j with i | (_ | _)
  · simp only [PivotSecondPowerLcInvData.evalIff]
    split_ifs <;> simp
  · simp [PivotSecondPowerLcInvData.evalIff]
  · simp [PivotSecondPowerLcInvData.evalIff]

private theorem PairHeightOneSpectrumRangeLaData.LamHeightOneSpectrumInfinitePlace.logBound_14 {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
    {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {c : PivotSecondPowerLcInvData s ψ φ}
    {lam : BranchCarrier s.σ.g → ℝ} {B : ℝ} (F : C.LamHeightOneSpectrumInfinitePlace c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.powBoundInProof_21
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem PairHeightOneSpectrumRangeLaData.LamHeightOneSpectrumInfinitePlace.logLeB {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
    {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {c : PivotSecondPowerLcInvData s ψ φ}
    {lam : BranchCarrier s.σ.g → ℝ} {B : ℝ} (F : C.LamHeightOneSpectrumInfinitePlace c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.hmarkedLe
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.mvPolynomialInProof_4
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.logBound_14]

theorem LamLogCardBoundAdmissibleData.valueLeJump (hs : s.LinearIndependentCondition) (V : LamLogCardBoundAdmissibleData hT s d Ω) (c : PivotSecondPowerLcInvData s ψ φ)
    (hp : c.power = s.reductionInProof) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).LamHeightOneSpectrumInfinitePlace c (V.lam o) (δ * V.J o)) :
    ∃ t : BaseClassesPairLcInvData s ψ φ V.SubringCarrier, ∀ o, (t.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition c ∧
      (V.C o).OriginValueCondition c (V.f o) (F o).U (F o).q (t.toFunAdditive (V.valueImpl o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.logBound_2 o))
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let PrimeAlgebraicNumbersCondition : V.SubringCarrier := ⟨fun o => ((F o).U : (V.X o).F),
    subringInProof_31.castRingHomMembership (fun o => (F o).U) δ fun o => ((F o).logLeB (hB o)).trans (hmax o)⟩
  let detDistinct_13 : V.SubringCarrier := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, subringInProof_31.detDistinct PrimeAlgebraicNumbersCondition.2⟩
  let matrixInProof_4 : V.SubringCarrier := ⟨fun o => ((F o).q : (V.X o).F),
    subringInProof_31.castRingHomMembership (fun o => (F o).q) δ fun o => (F o).logBound_14.trans (hmax o)⟩
  let detDistinctMatrix : V.SubringCarrier := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, subringInProof_31.detDistinct matrixInProof_4.2⟩
  have hU : PrimeAlgebraicNumbersCondition * detDistinct_13 = 1 := subringInProof_31.valueGt.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).hmarkedLe; omega))
  have hq : matrixInProof_4 * detDistinctMatrix = 1 := subringInProof_31.valueGt.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).powBoundInProof_21; omega))
  obtain ⟨b, hbUImpl, hRaise, hbq, hSqrtEqBy_3, hb⟩ := V.computableGtIdentity_2 hs hU hq
  obtain ⟨cls, hscImpl, hcert, hcan⟩ := V.scaleEqValue hb fun f => c.evalIff matrixInProof_4 detDistinctMatrix f
  choose P hP using fun p => V.finitePlaceLeValue hb (c.first p) (c.second p) fun o => (F o).used p
  let smImpl : φ → V.SubringCarrier := fun f => if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13
  let subringCarrier_2 : φ → V.SubringCarrier := fun f => if c.ε f = 0 then detDistinct_13 else PrimeAlgebraicNumbersCondition
  let ar : Fin s.β.r → V.SubringCarrier := fun i => ⟨fun o => (V.C o).a i, V.isRightMembership i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.SubringCarrier := fun f i j =>
    (ar j - ar i) * smImpl f ^ c.raise f i j * subringCarrier_2 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.SubringCarrier := fun f i j =>
    smImpl f * ⟨fun o => ((pt f i j).1 o)⁻¹, subringInProof_31.detDistinct (pt f i j).2⟩
  set t : BaseClassesPairLcInvData s ψ φ V.SubringCarrier := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.valueImpl o with hvImpl
  have hsmImpl : ∀ f, (t.toFunAdditive v).small c f = v (smImpl f) := fun f => by
    rw [BaseClassesPairLcInvData.smallIdentity_2]
    show v (if c.ε f = 0 then b.U else b.hSizeLeN) = v (if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13)
    rw [hbUImpl, hRaise]
  have hinv : ∀ f, v (smImpl f) * v (subringCarrier_2 f) = 1 := fun f => by
    show v (if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13) * v (if c.ε f = 0 then detDistinct_13 else PrimeAlgebraicNumbersCondition) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have hsmi : ∀ f, v (subringCarrier_2 f) = (v (smImpl f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.valueImpl i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have hptImpl : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (smImpl f) ^ c.raise f i j * v (subringCarrier_2 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * smImpl f ^ c.raise f i j * subringCarrier_2 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (smImpl f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (smImpl f * _) = _
    rw [map_mul]
    rfl
  have hAlgebraMapBound_8 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [hbUImpl, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).fieldIdentityChart, hcert o c.toLinesBranchData, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.twoLePivot)) = v b.q ^ _
    rw [hscImpl, hbq]
    simp [PivotSecondPowerLcInvData.evalIff]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.computableGt_4 ^ _
    have hNeInProof : i ≠ c.twoLePivot := by
      rintro rfl
      simp [ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3] at hi
    rw [hscImpl, hSqrtEqBy_3]
    simp [PivotSecondPowerLcInvData.evalIff, hNeInProof]
  · intro f i j hij
    rw [hsmImpl]
    show (v (b.valueImpl j) - v (b.valueImpl i)) * _ = _ * v (pt f i j)
    rw [hva, hva, hptImpl]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (smImpl f) ^ c.raise f i j * (v (smImpl f) * v (subringCarrier_2 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [hsmImpl]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (smImpl f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (subringCarrier_2 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have hNeInProof : v (pt f i j) ≠ 0 := by
      rw [hptImpl]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ hNeInProof, mul_one]
  · show v b.U = _
    rw [hbUImpl]
    rfl
  · show v b.hSizeLeN = _
    rw [hRaise]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.computableGt_4 = _
    rw [hSqrtEqBy_3]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.evalIffIdentity_16] at h
    exact h
  · intro f i j
    rw [hsmImpl]
    show v (pt f i j) = _
    rw [hptImpl, raiseInProof, div_eq_mul_inv, hsmi, inv_pow]
  · intro f i j
    rw [hsmImpl]
    show v (cp f i j) = v (smImpl f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl hplImpl z hz
    have hz' : z ∈ ((P p).toFunAdditive v).cardLeN (b.toFunAdditive v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl hplImpl (hAlgebraMapBound_8 l) z hz'

end Arithmetic.CurveReduction
