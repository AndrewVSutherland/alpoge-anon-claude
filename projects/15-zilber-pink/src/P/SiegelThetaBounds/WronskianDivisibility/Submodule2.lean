import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicIndependentIffTranscendentalMemSpanFiniteOfMemSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
open Matrix Complex MvPolynomial PureShimura PureShimura.Dt SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H
open PureShimura.HeckeWronskians hiding IsAlgebraicSubringCondition
open PureShimura.HeckeWronskians.P
open PureShimura.AdelicGaloisAction (pderivDivisibility SL SubringPderivDivisibilityCondition MinpolyIdentityPderivDivisibility expSym_2 isSymmInProof expSym_3 expSym_5 expSym_4)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard aevalIdentity_11)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open scoped IntermediateField

theorem powIdentity_498 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c : MatrixIsOpenConvexIsConnectedData D) {k R : ℕ} (wz : MinpolyIdentityPderivDivisibility) (disjointCen : SubringPderivDivisibilityCondition) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : PureShimuraBounds.submoduleInProof_11.matrixSubmodule C c k R z) (mvPolynomialInProof_7 : IsIntegralSubgroupCondition C ζ) (hK : PureShimuraBounds.submoduleInProof_11.FractionRingMvPolynomialCarrier R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : MatrixMvPolynomialCondition D.n ℝ) (e : σ ζ = ζ)
    (h : C.CoreConditionGeneralPosition σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := aevalEqPolynomial_2 C c wz disjointCen three_pos dvd_rfl w (eqLocusFieldRingHomEq mvPolynomialInProof_7.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, countableAlgebraicNumbers, eQImpl⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact eqLocusFieldRingHomEq (hK (IntermediateField.subset_adjoin _ _ (countableAlgebraicNumbers ν))) e
  have h1 := eQImpl x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, RelAevalAllRelData.mvPolynomialIdentity_2 hQ, ← mQ, ← aevalIdentity_11, ← eQImpl x hx,
    show PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) x' = r * σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem submoduleInProof_490 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (wo : MonodromyFramework.SubringMatrixCondition) (wz : MinpolyIdentityPderivDivisibility) (disjointCen : SubringPderivDivisibilityCondition) (sl : SL) :
    PureShimuraBounds.submoduleInProof_11.MeasurableConditionSubsemiringDep := fun D C c k w R z ζ hq mvPolynomialInProof_7 hK => by
  have H := powIdentity_498 C c wz disjointCen w hq mvPolynomialInProof_7 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨mvPolynomialInProof_7, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.SrcTgtCoreConditionToRData σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := subringPos c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := subringPos c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.subringInProof_4 (M₁ * M₂ * M) k (polynomialMvPolynomial C i) := fun i => subringInProof_77 lv d₃ (subringGt w i)
  replace f₁ := fun i => subringInProof_77 lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => subringInProof_77 lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.CoreConditionGeneralPosition σ u M x x' → ∀ w (ι : Type) (F F' : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), 
      (∀ i, D.subringInProof_4 (M₁ * M₂ * M) w (F i) ∧ D.subringInProof_4 (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.CoreConditionGeneralPosition σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (F ∘ I) x) * PureShimura.AdelicGaloisAction.pderivDivisibility c (F' ∘ J) x' = σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (F ∘ J) x) * PureShimura.AdelicGaloisAction.pderivDivisibility c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    disjointCen D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', expSym_2 g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (matrixSubmodule_3 cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (valuationStrictBound D α x) (valuationStrictBound D β x') s r → ∀ i, sNeMass β k (polynomialMvPolynomial C i) x' =
      s * σ (D.castGt (idealEqFinrank α) x) ^ k / D.castGt (idealEqFinrank β) x' ^ k * σ (sNeMass α k (polynomialMvPolynomial C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [PureShimura.HeckeWronskians.sNeMass, PureShimura.HeckeWronskians.sNeMass, show polynomialMvPolynomial C i (valuationStrictBound D β x') = s * σ (polynomialMvPolynomial C i (valuationStrictBound D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have submoduleMatrix : ∀ x x', C.CoreConditionGeneralPosition σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, sNeMass β k (polynomialMvPolynomial C i) x' = s * σ (sNeMass α k (polynomialMvPolynomial C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, polynomialMvPolynomial C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, polynomialMvPolynomial C i (valuationStrictBound D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (shiftBoundSubtype a hx))
    obtain ⟨I, hI⟩ := wz _ (shiftBoundSubtype a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => polynomialMvPolynomial C p.1 x * sNeMass α k (polynomialMvPolynomial C p.2) x)
      (fun p x => polynomialMvPolynomial C p.1 x * sNeMass β k (polynomialMvPolynomial C p.2) x) (fun p => ⟨subringGtMul (f₀ _) (f₁ _), subringGtMul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (matrixSubmodule_3 cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show polynomialMvPolynomial C p.1 y' = s * σ (polynomialMvPolynomial C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have w1Impl : ∀ γ, (∀ i, D.OpensDifferentiableAtToMulData (sNeMass γ k (polynomialMvPolynomial C i))) → D.subsemiringDep D γ → ∀ y ∈ D.X,
        PureShimura.AdelicGaloisAction.pderivDivisibility c ((fun (p : _ × _) x => polynomialMvPolynomial C p.1 x * sNeMass γ k (polynomialMvPolynomial C p.2) x) ∘ fun l => (I' l, j)) y =
          sNeMass γ k (polynomialMvPolynomial C j) y ^ (c.N + 1) * PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I') y ∧
        PureShimura.AdelicGaloisAction.pderivDivisibility c ((fun (p : _ × _) x => polynomialMvPolynomial C p.1 x * sNeMass γ k (polynomialMvPolynomial C p.2) x) ∘ fun l => (i, I l)) y = matrixGtEval C 3 i y ^ (c.N + 1) *
          (PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I) (valuationStrictBound D γ y) / D.castGt (idealEqFinrank γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(pderivDivisibilityIdentity c (fun _ _ _ => mul_comm _ _) h).trans (matrixEqCard_2 c hc ce cn (F := polynomialMvPolynomial C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (matrixEqCard_2 c hc ce cn (F := fun l => sNeMass γ k (polynomialMvPolynomial C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (pderivDivisibilityIdentity_2 c hc ce cn (F := polynomialMvPolynomial C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := w1Impl α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨e3Impl, e4⟩ := w1Impl β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, e3Impl, e4, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (detIdentity_6 q.1 q₁.1 (n x hx) (matrixSubmodule_3 cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (matrixSubmodule_3 cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.castGt (idealEqFinrank α) x) ^ k / D.castGt (idealEqFinrank β) x' ^ k = t at E ⊢
    change σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I) (valuationStrictBound D α x) * PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I') x * (matrixGtEval C 3 i x * sNeMass α k (polynomialMvPolynomial C j) x) ^ (c.N + 1)) * _ =
      σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I) (valuationStrictBound D α x) * PureShimura.AdelicGaloisAction.pderivDivisibility c (matrixGtEval C 3 ∘ I') x * (matrixGtEval C 3 i x * sNeMass α k (polynomialMvPolynomial C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := submoduleMatrix x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := matrixEqMul_12 (J x x' m k _ (Sum.elim (polynomialMvPolynomial C) fun i => sNeMass α k (polynomialMvPolynomial C i)) (Sum.elim (polynomialMvPolynomial C) fun i => sNeMass β k (polynomialMvPolynomial C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := submoduleMatrix y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [PureShimura.HeckeWronskians.bbImpl, PureShimura.HeckeWronskians.bbImpl, show PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ a.1) x' = r * σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ a.1) x) from q.2.2.2 _, show PureShimura.AdelicGaloisAction.pderivDivisibility c (Function.update (polynomialMvPolynomial C ∘ a.1) a.2.1
    (sNeMass β (k + 1) (polynomialMvPolynomial C a.2.2))) x' = r * σ (PureShimura.AdelicGaloisAction.pderivDivisibility c (Function.update (polynomialMvPolynomial C ∘ a.1) a.2.1 (sNeMass α (k + 1) (polynomialMvPolynomial C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
