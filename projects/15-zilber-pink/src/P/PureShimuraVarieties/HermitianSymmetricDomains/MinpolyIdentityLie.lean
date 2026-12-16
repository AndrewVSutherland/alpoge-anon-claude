import P.PureShimuraVarieties.HermitianSymmetricDomains.EventuallyAnalyticAtFderiv
import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeWronskians.Q
open Matrix Complex Filter Topology PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H PureShimura.HeckeWronskians.P
open PureShimura.L (lieInProof_3 lieInProof_6)
open PureShimura.AdelicGaloisAction (pderivDivisibility)
variable {D : Dt} {g g' : FlipCondition D.n ℝ}

theorem ofRealIdentity_16 (g g' : FlipCondition D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem ofRealEqOne_2 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← ofRealIdentity_16, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem detMulMulVecMulVec (h : StarCastGtCondition D g) (h' : StarCastGtCondition D g') : StarCastGtCondition D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.MvPolynomialIsHomogeneousCondition.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem ofRealIdentity_19 (a : N.IsUnitCondition D g) (x y : MatrixMvPolynomialCondition D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (ofRealInProof_3 a).1
  have p := ofRealIdentity_15 a
  have c := L.comapIdentityEqOfReal g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [Dt.co, Dt.co, e, c, mulVec_mulVec (comapIdentity x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem valueEqZero_208 (x : MatrixMvPolynomialCondition D.n ℝ) : D.co x x = 0 := by
  have : D.ofRealIdentity_2 x *ᵥ comapIdentity x = 0 := L.valueEqZero_5 _
  rw [Dt.co, show D.pm x *ᵥ comapIdentity x = 0 by
    rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem minpolyIdentityLie (cn : BasisAevalIdentityCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) : ElimCardSubalgebraCondition := by
  intro D c y hy
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', StarCastGtCondition D h ∧ StarCastGtCondition D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (lieInProof_3 _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.expMembership_2 D Y, ((cn D).2.1 _ (L.expMembership_2 D Y)).1, mul_nonsing_inv _ (L.expMembership_2 D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := finrankIdentity c lieInProof_3 lieInProof_6 mvPolynomialEqSum
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ mvPolynomialEqSum
  rw [c.op.2.2.2.1 (z.trans ((valueEqZero_208 _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have analyticAtGtPolynomial : ∀ f : subalgebraInProof_6 D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (differentiableAtGtTop _).1 (bijMulVecLinMem c lieInProof_3 lieInProof_6 a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : subalgebraInProof_6 D →ₐ[ℂ] subalgebraInProof_69 c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, analyticAtGtPolynomial f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : subalgebraInProof_6 D, E.1 = D.castGt (h'.map ofReal) := ⟨⟨_, castGtMembership cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.castGt (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (castGtDistinct cn a m).2, ofRealEqOne_2 u', castGtEqOne cn m]
  obtain ⟨A, _, _, R, π, zilberPinkConjectureEqToL, lo, eq, r, sub⟩ := aevalEqZero_7 c.N
  have finrankEqSubmodule : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have evalIffAeval_2 : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, zilberPinkConjectureEqToL, lo, ?_, ?_,
    (evalIffAeval_2 E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ mvPolynomialEqSum)), fun f => ⟨evalIffAeval_2 f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, ofRealEqOne_2 u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, ofRealIdentity_15 a.1, mul_assoc, ofRealEqOne_2 u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (analyticAtGtPolynomial f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [finrankEqSubmodule]
    rw [show (R.matrixMvPolynomial fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => ddImpl p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := pderivDivisibilityIdentity_5 c lieInProof_3 lieInProof_6 a m.1 (bijMulVecLinMem c lieInProof_3 lieInProof_6 a (E ^ k).2).1 fun i => (f i).2.1
    have s' : pderivDivisibility c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => ddImpl p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.castGt _ _), e1 _ m.1, mul_one]
  · have b := detMulMulVecMulVec (detMulMulVecMulVec a' (aevalMemSubmodule i)) a
    have hg : ∀ x, h *ᵥ (h' * matrixInProof_4 g * h) *ᵥ x = valuationStrictBound D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have pairIdentity : (h' * matrixInProof_4 g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show matrixInProof_4 g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have j1Impl : ∀ x ∈ D.X, D.castGt ((h' * matrixInProof_4 g * h).map ofReal) x =
        E.1 (valuationStrictBound D g (h *ᵥ x)) * D.castGt (idealEqFinrank g) (h *ᵥ x) * D.castGt (h.map ofReal) x := fun x m => by
      rw [ofRealIdentity_16, ofRealIdentity_16, (castGtDistinct cn a m).2, (castGtDistinct cn (aevalMemSubmodule i) (a.2 x m)).2, hE, matrixIdentity_303]; rfl
    rw [show G * h'.map ofReal * idealEqFinrank g * (h.map ofReal * c.B) = G * ((h' * matrixInProof_4 g * h).map ofReal * c.B) by
      simp only [ofRealIdentity_16, matrixIdentity_303, Matrix.mul_assoc]]
    generalize h' * matrixInProof_4 g * h = s at b hg pairIdentity j1Impl
    have prodEvalIdentity : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := ofRealIdentity_15 b.1 D.y₀
      rw [pairIdentity] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at prodEvalIdentity
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' efImpl => ?_⟩
    rw [finrankEqSubmodule, finrankEqSubmodule, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, q1Impl, q2Impl⟩ := c.bij.2 _ (b.2 _ m.1)
    have q3Impl := ofRealIdentity_19 b.1 D.y₀ (c.pt v)
    rw [pairIdentity, ← q2Impl, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← prodEvalIdentity, ← mulVec_mulVec] at q3Impl
    have j2Impl := arithmeticEqMvPolynomial c lieInProof_3 lieInProof_6 b m.1 (A := T) (by
      rw [Matrix.mul_assoc, prodEvalIdentity, ← Matrix.mul_assoc, ← ofRealIdentity_15 b.1, Matrix.mul_assoc])
    rw [j1Impl _ m.1] at j2Impl
    rw [← c.op.2.2.2.1 q3Impl, q1Impl, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (valuationStrictBound D g (h *ᵥ c.pt v)) ^ k * f.1 (valuationStrictBound D g (h *ᵥ c.pt v)))
    rw [efImpl, HeckeWronskians.sNeMass, mul_div_assoc', div_eq_iff (pow_ne_zero _ (matrixSubmodule_3 cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (valuationStrictBound D g (h *ᵥ c.pt v)) * D.castGt (idealEqFinrank g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (valuationStrictBound D g (h *ᵥ c.pt v)) * D.castGt (idealEqFinrank g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * j2Impl]
    ring

end PureShimura.HeckeWronskians.Q
