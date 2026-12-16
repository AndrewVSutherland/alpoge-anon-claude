module
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.FunctionFieldReduction.AevalAevalIdentity

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e)

omit C in
theorem aevalAevalEqAlgebraMap_8 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem transcendentalInProof_16 (c : s.σ.Γ) : Transcendental X.F (C.toAffinePoint_4 c) :=
  (C.rangeInProof c).fieldIdentity_2.transcendental

theorem algebraMapEqOne_7 (c : s.σ.Γ) :
    derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (derivationRatFunc X.F X.x (C.toAffinePoint_4 c)) = 1 := by
  have hx := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental
  have hu := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L (C.transcendentalInProof_16 c)
  rw [algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental, mul_comm, ← mulIdentity_36 hx hu, oneIdentity_3 hx]

theorem algebraMapIdentity_265 (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.DegreeLtDegreeCoeffConditionLaData (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) (C.G c) k w N) :
    aevalAevalDerivative (algebraMap X.K X.L (C.toAffinePoint_4 c)) (algebraMap X.K X.L (C.toAffinePoint_5 c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) s.σ.irredInProof k
        (N.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) =
      algebraMap X.K X.L w * derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.rangeInProof c).lamNeZero
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.algebraMapEqOne_7 c
  have hP' : algebraMap X.K X.L (C.existsIsRelPrimePderiv c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [aevalAevalDerivative, derivative_map, aevalAevalEqAlgebraMap_8, aevalAevalEqAlgebraMap_8,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (derivationRatFunc X.F X.x (C.toAffinePoint_4 c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.irredInProof = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) N))) * h3 +
    derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem algebraMapIdentity_453 (u : Fin 3 → X.K) :
    arithmeticInProof_6 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (arithmeticInProof_6 u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem algebraMapIdentity_587 (u : Fin 3 → X.K) :
    arithmeticInProof_10 (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (arithmeticInProof_10 u) :=
  (map_div₀ _ _ _).symm

theorem algebraMapIdentity_607 {Nf : s.σ.mvPowerSeries_2 → X.F[X][Y]} {W : s.σ.mvPowerSeries_2 → X.K} (u : s.σ.mvPowerSeries_2)
    (hN : X.DegreeLtDegreeCoeffConditionLaData (C.toAffinePoint_4 s.σ.chartSize) (C.toAffinePoint_5 s.σ.chartSize) (C.G s.σ.chartSize) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.chartSize_5 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) u =
      algebraMap X.K X.L (W u) *
        derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.algebraMapIdentity_265 _ hN

theorem insertLeSpan {Nf : s.σ.mvPowerSeries_2 → X.F[X][Y]} {W : s.σ.mvPowerSeries_2 → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.bijectiveKer (s.σ.wt u))
    (hN : ∀ u, X.DegreeLtDegreeCoeffConditionLaData (C.toAffinePoint_4 s.σ.chartSize) (C.toAffinePoint_5 s.σ.chartSize) (C.G s.σ.chartSize) (s.σ.wt u)
      (W u) (Nf u))
    (hchart : ∀ c j, W (s.σ.s c j) = t • arithmeticInProof_11 e (la c) j) :
    s.σ.GenIndexLocRedData (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) ∧
      (∀ c, s.σ.toAffinePoint_4 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) c = algebraMap X.K X.L (C.toAffinePoint_4 c)) ∧
      ∀ c, s.σ.toAffinePoint_5 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) c = algebraMap X.K X.L (C.toAffinePoint_5 c) := by
  have hu0 := C.transcendentalInProof_16 s.σ.chartSize
  have hNBound_5 : ∀ c j, s.σ.chartSize_3 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize))
      (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) c j =
      algebraMap X.F X.existsCharZeroIsAlgClosed_2 t • (algebraMap X.K X.L (arithmeticInProof_11 e (la c) j) *
        derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.algebraMapIdentity_607 (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.hEqInProof_3 c j, hchart c j] at h
    rw [DepTauCardDepData.chartSize_3, ← s.σ.hEqInProof_3 c j]
    refine h.trans ?_
    rw [s.σ.hEqInProof_3 c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.existsCharZeroIsAlgClosed_2 X.L]
    ring
  have hmem : ∀ u, s.σ.chartSize_5 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize))
      (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) u ∈
      submoduleInProof_62 X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (s.σ.wt u) := by
    intro u
    rw [C.algebraMapIdentity_607 u (hN u), ← algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L hu0, ← map_pow, ← map_mul]
    exact (powIff_18 X.transcendental hu0).1 (hW u)
  have key := DepTauCardDepData.mvPolynomialHaEq (k := X.existsCharZeroIsAlgClosed_2) (K := X.L) (σ := s.σ) X.genusIdentity
    (algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (arithmeticInProof_11 e (la c) j))
    (fun c => C.rangeInProof c) (algebraMapIdentity_453 _).symm (algebraMapIdentity_587 _).symm
    ((_root_.map_ne_zero _).2 ht) hNBound_5 hmem
    (fun P => by simpa only [algebraMapIdentity_453, algebraMapIdentity_587] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (algebraMapIdentity_453 _), fun c => (key.2.2 c).trans (algebraMapIdentity_587 _)⟩

theorem aevalAevalEqPow_2 {x' : s.σ.EqnNumUnitIrredCases → X.existsCharZeroIsAlgClosed_2}
    (hx : DepTauCardDepData.DepConstantFamilyCondition x' (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize)))
    (hG : ∀ c, DepTauCardDepData.kerEqIdeal x' c = (C.G c).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
    (hcx : ∀ c, s.σ.toAffinePoint_4 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
      (DepTauCardDepData.kerEqIdeal x') (DepTauCardDepData.chartSize_2 x') c = algebraMap X.K X.L (C.toAffinePoint_4 c))
    (hcyImpl : ∀ c, s.σ.toAffinePoint_5 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize))
      (DepTauCardDepData.kerEqIdeal x') (DepTauCardDepData.chartSize_2 x') c = algebraMap X.K X.L (C.toAffinePoint_5 c))
    {u : s.σ.mvPowerSeries_2} {w : X.K} {Nf : X.F[X][Y]} (hNu : DepTauCardDepData.chartSize_2 x' u = Nf.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))
    (hN : X.DegreeLtDegreeCoeffConditionLaData (C.toAffinePoint_4 s.σ.chartSize) (C.toAffinePoint_5 s.σ.chartSize) (C.G s.σ.chartSize) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : DepTauCardDepData.polynomialMvPolynomial_4 x' c u = M.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) :
    aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) M * derivationRatFunc X.F X.x (C.toAffinePoint_4 c) ^ s.σ.wt u =
      w * C.existsIsRelPrimePderiv c ^ (s.σ.wt u * s.σ.irredInProof) := by
  have hns : s.σ.chartSize_5 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize))
      (algebraMap X.K X.L (C.toAffinePoint_5 s.σ.chartSize)) (DepTauCardDepData.kerEqIdeal x') (DepTauCardDepData.chartSize_2 x') u =
      algebraMap X.K X.L w *
        derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [DepTauCardDepData.chartSize_5, DepTauCardDepData.chartSize_4]
    rw [hNu, hG]
    exact C.algebraMapIdentity_265 _ hN
  have h := hx.aevalAevalIdentity_7 c u
  rw [hns, hcx, hcyImpl, hM, hG, derivative_map, aevalAevalEqAlgebraMap_8, aevalAevalEqAlgebraMap_8] at h
  have hx0 := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental
  have hξ := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L (C.transcendentalInProof_16 s.σ.chartSize)
  rw [mulIdentity_36 hξ hx0 (algebraMap X.K X.L (C.toAffinePoint_4 c)),
    ← algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental (C.toAffinePoint_4 c)] at h
  have hδ : derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.toAffinePoint_4 s.σ.chartSize)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.algebraMapEqOne_7 s.σ.chartSize)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
