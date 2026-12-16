import P.AbcPolynomialMethod.CurveEquationsModP.PderivGtSingle
import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl

variable {K : Type} [Field K]

theorem mvPolynomialIdentity_130 (p : ℕ) (u : mvPolynomialInProof_148 K) :
    derivationMvPolynomial_3 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [derivationMvPolynomial_3]

private theorem isWeightedHomogeneousGtSub {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : mvPolynomialInProof_148 K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) n) :
    (derivationMvPolynomial_3 p K u).IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) (n - a) := by
  have e0 : (explicitBoundsCurves_6 a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [explicitBoundsCurves_6, explicitBoundsCurves_5]
  have e1 : (explicitBoundsCurves_6 a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [explicitBoundsCurves_6, explicitBoundsCurves_5]
  have h0 := pderivGtSingle hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (pderivGtSingle hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [mvPolynomialIdentity_130]
  refine isWeightedHomogeneous h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem isWeightedHomogeneousGtAdd_3 {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : mvPolynomialInProof_148 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) e) (j : ℕ) :
    (explicitBoundsCurves_13 (derivationMvPolynomial_3 p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (explicitBoundsCurves_6 a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [explicitBoundsCurves_13] using isWeightedHomogeneousGtSub hp a hu
  | succ j ih =>
    have h1 := hg.mul (isWeightedHomogeneousGtSub hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((isWeightedHomogeneousGtSub hp a hg).mul ih)
    rw [map_natCast] at h2
    refine isWeightedHomogeneous ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem isWeightedHomogeneousGtAdd {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g finsuppStrictBound u : mvPolynomialInProof_148 K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) eg)
    (hw : finsuppStrictBound.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ)) e) :
    (unfoldProjIdentity p (derivationMvPolynomial_3 p K) g finsuppStrictBound u).IsWeightedHomogeneous (fun v => (explicitBoundsCurves_6 a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (sumMemIsWeightedHomogeneous _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((isWeightedHomogeneousMvPolynomial hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (isWeightedHomogeneousGtAdd_3 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end ExplicitBounds.CurvesImpl
