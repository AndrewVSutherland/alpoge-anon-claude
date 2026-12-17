import P.PureShimuraBounds.CongruenceSpans.Szpiro
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate
variable {T : subgroupInProof} {a : Fin (T.n + 1) → T.R} {J : T.R}

def MatrixSuccCondition (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.matrixInProof_16 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.integralIdentity t
theorem MatrixSuccCondition.map (h : MatrixSuccCondition a J) {σ Φ} (s : T.AlgebraicNumbersAlgebraMapCondition σ Φ) : MatrixSuccCondition (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => matrixIdentity_3 (h.1 b.succ) (h.1 0)
  rw [← isFractionRingRingEquivOfRingEquivEq, h.2 t ht, map_mul, map_pow, isFractionRingRingEquivOfRingEquivEq, s.2.2 t t' fun b => by rw [e, ht, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq]]⟩
theorem MatrixSuccCondition.eq (h : MatrixSuccCondition a J) {a' J'} (h' : MatrixSuccCondition a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := injectiveInProof_4 (by
  choose t ht using fun b : Fin T.n => matrixIdentity_3 (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ injectiveInProof_4).2 n) ((map_ne_zero_iff _ injectiveInProof_4).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem MatrixSuccCondition.ringHomEqSupport (h : MatrixSuccCondition a J) : T.matrixInProof_16 (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => matrixIdentity_3 (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.rangeIff _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [integralIdentity, e] at q
  by_cases c : g = 0
  · rw [injectiveInProof_4 (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := totalDegreeLeC (totalDegreeLeC (diagonalIdentity (h.1 0) (T.k * (T.n + 1))) T.hNeInProof_2.2) u
  rw [one_mul, ← injectiveInProof_4 (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 c), mul_assoc])] at d
  have := gamEqMonomial d
  rw [map_mul, gamEqMonomial v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using matrixGam J (T.k * (T.n + 1) + 1)

theorem aevalDistinct_5 (fn : YUCondition) : HeckeFrobenius.ExpSymMatCondition := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨starIdentity_2, subringInProof_8, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 → g ∈ m.Γ := fun g γ a e => (is.subMembership g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := totImpMem matrixEqZero_4 (T := linExpSym C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (linExpSym C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := valuationStrictBound fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((idealSpanIff w.c w.c).1 li) n n' e
      (expSym_2 (expSym_5 e' expSym_3) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (expSym_2 c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := subMembershipAddIff h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (starIdentity_2.2.1 _ _ (matrixInProof_130 (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← mulIdentity_26, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, mulIdentity_26, b (g * a * g⁻¹) r])
    rw [smulInvSmulMulIdentityEq g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [smulInvSmulMulIdentityEq, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have mulLeCast := fun y i => (key y).choose_spec.2 1 _ (m.fMembership_2 i) (m.z1Impl i) (subringInProof_8 i)
  refine fun i => (T.ρ g').injective ((fIdentity_2 fun y => ?_).trans (fIdentity_3 g' _).symm)
  obtain ⟨I, n, -⟩ := m.imm y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : MatrixSuccCondition (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.z1Impl _, m.jac I⟩
  have j1Impl := j.map starIdentity_2
  simp only [subringInProof_8] at j1Impl
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map starIdentity_2).map (o.can.1 g')) n0 (by simpa using n0) fun b => fIdentity_2 fun x =>
    (map_mul _ _ _).trans (((congrArg _ (mulLeCast x _)).trans (by ring)).trans ((congrArg (· * _) (mulLeCast x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.matrixMorGt I) j.ringHomEqSupport (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq j1Impl n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (mulLeCast y _)))
  rw [mulLeCast, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem matrixInProof_862 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (g0Impl : SiegelModularVarieties.F.IdealMvPolynomialCondition_11) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) (mkHu : F.CardMvPolynomialCondition) (ib : IdealMvPolynomialCondition_7) (singleMembership : IsDomainIsIntegrallyClosedCondition)
    (detMatrix : MatrixMatrixCondition_3) (sg : AlgSubfieldCondition) (b2Impl : ValuationSubringExpSymCondition) : matrixInProof_3.SubmoduleMatrixCondition_20 := fun ⟨_, _, _, _, fn, mapMulMulNeZeroEq, _, dep, _, _, _, _, _, sp, _⟩ =>
  have injectiveIdentity := lieClosureMkHu auImpl lieClosure mkHu (valuationDistinct_9 c2) mapMulMulNeZeroEq (pNeNatDegree sp)
  szpiro auImpl lieClosure (valuationDistinct_9 c2) detMatrix sg vEqAlgebraicIndependent powDvdIdeal ringHomCoeCoe hk2Impl mulIdentityAevalIdentity b2Impl (move fn) injectiveIdentity (mkHuLieClosure auImpl mkHu lieClosure detMatrix sg vEqAlgebraicIndependent powDvdIdeal star subtypeEqIdeal mulIdentityAevalIdentity matrixStarIdentity injectiveIdentity)
    (mulPosThreePos auImpl (move fn) (addBound_82 dep singleMembership detMatrix subtypeEqIdeal (logHeightBound p1 g0Impl ib) mulIdentityAevalIdentity))

end PureShimura.MBImpl
