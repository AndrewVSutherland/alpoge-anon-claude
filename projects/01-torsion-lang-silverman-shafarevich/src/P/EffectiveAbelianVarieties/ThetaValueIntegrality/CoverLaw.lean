import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.RationalPeriodLattices.EvalIff
import P.EffectiveAbelianVarieties.RiemannForms.ExistsDim
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IdealMvPolynomialCutMoveDataTor
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ExistsIsThetaCastSmulEqNsmul
import P.EffectiveAbelianVarieties.RiemannForms.TorsionCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K CategoryTheory AlgebraicGeometry Matrix

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))}

private theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionEqY_3 (cover : F.ChartMvPolynomialChartAtSourceData X) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)} {s : DualCondition K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, Pt.map A e rfl P = y :=
    AllData.pIdentity_3 (A := ThetaConstants.repEqZero.comapIffValuation A) (AllData.isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl n₀ hy
  refine Pt.ext ?_
  conv_rhs => rw [← h P (AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
    ((map_nsmul (Pt.map A e rfl) n P).trans (hy.trans (map_zero (Pt.map A e rfl)).symm)))]
  rw [cover.2]
  change specMapImpl (σ.1 : ℂ →+* ℂ) ≫ specMapImpl e ≫ P.xIdentity_2 = specMapImpl e ≫ specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMapImpl · ≫ P.xIdentity_2) (RingHom.ext hs)

private theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.existsAlgebraMapAlgebraicNumbers [Fintype ι] (cover : F.ChartMvPolynomialChartAtSourceData X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.IsThetaGenEvalIdentityActionData ψ) : ∃ (B : OverSpecGrpGaloisData K) (c : MatrixLinearIndependentCondition B.X ι) (u : V (Fin g) →+ Pt B (e.comp (algebraMap K AlgebraicNumbers))),
      IsomorphicImpl A B ∧ Function.Surjective u ∧ ∀ a, c.AevalIdentityCondition (u a).xIdentity_2 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have isAlgebraicAdjoin (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := aMemRange 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.subsingletonElimInProof
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).mulSmulAIdentityEq n₀ (fun y => cover.actionEqY_3 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) isAlgebraicAdjoin
  obtain ⟨B, c, u, hu⟩ := tor.rangeIdentity_10 K fun σ hσ =>
    h.existsToRingHomPre s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (mapsToIdentity X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, linearUnit.isomorphicInProof_2 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := ComplexTori.T.existsHeightOneSpectrumAsIdeal e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.overSpec (g := γ) hσ (hQ'.trans ha') _).2 (h.symIdentity_5 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (Pt.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMapImpl (σ : ℂ →+* ℂ) ≫ specMapImpl e ≫ Q.xIdentity_2 = specMapImpl e ≫ specMapImpl (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ Q.xIdentity_2
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMapImpl · ≫ Q.xIdentity_2) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem coverLaw : NumberFieldAlgebraicNumbersCondition_8 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := existsDim_3 A e
  obtain ⟨Y, law⟩ := X.existsMassInt
  have fix {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)} {s : DualCondition K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.hActionIff σ a a).2 (cover.actionEqY_3 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (AllData.E3.pIdentity_2 (AllData.E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (ThetaConstants.repEqZero.comapIffValuation A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := ComplexTori.T.existsIsAlgClosureAlgebraicNumbers e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : DualCondition K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((AllData.RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form genInProof fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, gEqInl, co⟩ := AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.existsAlgebraMapAlgebraicNumbers (F := F) (X := X.evalIff t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [smulFstSmulSndEq, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.evalIffGtMul t₀ form genInProof fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, gEqInl.comp fun a => ⟨_, aIdentity_8 t₀ a⟩, fun a => ?_⟩
  change c.AevalIdentityCondition (u (t • a)).xIdentity_2 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), aIdentity_8 s₀] using co (t • a)

end ExplicitAbelianVarieties
