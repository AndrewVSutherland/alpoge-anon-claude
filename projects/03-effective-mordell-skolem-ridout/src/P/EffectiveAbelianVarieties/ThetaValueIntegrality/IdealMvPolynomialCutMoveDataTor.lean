import P.EffectiveAbelianVarieties.RiemannForms.OriginPoints
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trans
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.GMembership
import P.EffectiveAbelianVarieties.ComplexUniformization.RangeIdentity

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K CategoryTheory AlgebraicGeometry

variable {K : snocLast} [NumberField K] {A A' : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.tor (h : X.IdealMvPolynomialCutMoveData ψ f Λ)
    (isAlgebraicAdjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : ChartsAndUniformization.DimFinrankCondition e Λ f := by
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => xIdentity_10 e
    (isAlgebraicAdjoin i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.symIdentity_5 (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ChartsAndUniformization.RingAutCondition f σ.1 (mapsToIdentity X.Ω a) (mapsToIdentity X.Ω a') := by
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (mapsToIdentity X.Ω (n • b')) (mapsToIdentity X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.subsingletonElimInProof σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem UniformlyEncardCondition.IdealMvPolynomialCutMoveData.existsToRingHomPre (h : X.IdealMvPolynomialCutMoveData ψ f Λ) (s : X.IsThetaGenEvalIdentityActionData ψ) (tor : ChartsAndUniformization.DimFinrankCondition e Λ f) (σ : Γ) :
    ∃ φ, ChartsAndUniformization.AddSubgroupCondition_3 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨γ, hγ⟩ := ThetaCharacteristics.existsRingAutAlgebraicNumbers_2 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine ThetaConstants.lab_2.existsZeroSmulEval tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.symIdentity_5 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.symIdentity_5 s n₀ ha ha', h.symIdentity_5 s n₀ hb hb', h.symIdentity_5 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem flatLeCard [Fintype ι] (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition) {F : AlgebraicNumbersChartOpensComplex A e g}
    {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.IsThetaGenEvalIdentityActionData ψ) (h : X.IdealMvPolynomialCutMoveData ψ f Λ)
    (isAlgebraicAdjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : OverSpecGrpGaloisData K) (c : MatrixLinearIndependentCondition A'.X ι), IsomorphicImpl A A' ∧
      (∀ y : ι → AlgebraicNumbers, (e ∘ y = fun i => ψ i 0) → c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A').xIdentity_2 y) ∧
      ∀ y : ι → AlgebraicNumbers, (∃ P : MatrixMvPolynomialMatrixZeroLocus A', c.AevalIdentityCondition P.xIdentity_2 y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) isAlgebraicAdjoin
  obtain ⟨B, c, u, hu⟩ := tor.rangeIdentity_10 K fun σ hσ =>
    h.existsToRingHomPre s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (mapsToIdentity X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → AlgebraicNumbers) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : AllData.MatrixMvPolynomialMatrixZeroLocus B, c.IsHomogeneousCoordsOf Q.xIdentity_2 y ∧ AllData.Pt.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (algebraMap K AlgebraicNumbers) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, AllData.Pt.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.isomorphicInProof_2 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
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
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := ChartsAndUniformization.injectiveTensorProduct B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (AllData.Pt.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end ExplicitAbelianVarieties
