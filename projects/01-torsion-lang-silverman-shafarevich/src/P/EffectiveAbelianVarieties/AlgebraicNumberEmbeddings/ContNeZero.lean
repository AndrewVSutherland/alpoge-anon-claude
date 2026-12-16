import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NsmulMemExistsMemIcoZpow
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EvalGtIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.ZMemRange
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.GMembership
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClEqOne
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.AMemRange

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K ChartsAndUniformization

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem normIdentity_48 {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) {e : AlgebraicNumbers →+* ℂ} (L : snocLast)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : DualCondition L), (∀ z, σ (e z) = e (s.1 z)) → SubalgebraMatrixCondition ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ := aMemRange 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by simp
  rw [one_pow, pow_one] at hy
  have := ComplexTori.T.countableAlgebraicNumbers_2
  refine ⟨y, hy, AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.intermediateFieldInProof_22 L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := algebraicNumbersIdentity_3 e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem SubgroupRingAutMatrixActionData.intermediateFieldIdentity_27 (X : SubgroupRingAutMatrixActionData g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : ZmultiplesCarrier (Fin g)} (ha : m • a ∈ submoduleInProof_19 _)
    (hb : m • b ∈ submoduleInProof_19 _) : σ.1 (intermediateFieldInProof X.Ω (existsEncArr a) / intermediateFieldInProof X.Ω (existsEncArr b)) = intermediateFieldInProof X.Ω (existsEncArr a) / intermediateFieldInProof X.Ω (existsEncArr b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : VectorCondition X.lattice 2 0 := fun _ _ => ⟨0, by simp [subIsSymm]⟩
  obtain ⟨d, d₀, hd⟩ := dNeLattice (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : ZmultiplesCarrier (Fin g)} (ha : m • a ∈ submoduleInProof_19 _) : σ.1 (intermediateFieldInProof X.Ω (existsEncArr a)) = d * intermediateFieldInProof X.Ω (existsEncArr a) := by
    obtain ⟨c, rfl⟩ := subgroupInProof_3.aIdentity_19 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := lMembership_2 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [isOfFinOrderEqValuationIdentity, algebraicIndependentEqZero, sym, valueEqZero_101, SpanBoundArithmeticActionCondition.oneIdentity, actionEq, -nsmul_eq_mul] using oneNeZeroOneSmulEq (a' := c)
      ((submoduleInProof_79 _ _ _).smul_mem d (latticeInProof even_two dual)) (hd 0 dual) n₀ mem (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          aIdentity_9 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem yIdentity_49 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem contNeZero (hr : 2 ≤ r) : NumberFieldAlgebraicNumbersCondition_12 r := fun K _ e g k X p _ ι nd existsMvPolynomialTotalDegree cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ := not_forall.1 (mt (fEqZero X.pNeEval X.pNeEval.differentiableAtGtTop) fun z =>
    valueNeZero_52 X.pNeEval one_ne_zero 0 (funext fun a => by simp [isOfFinOrderEqValuationIdentity, algebraicIndependentEqZero, z]))
  obtain ⟨m, m₀, hm⟩ := submoduleMembership_32 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) : ∃ (L : snocLast) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ submoduleInProof_19 _ →
      ∃ y, e y = intermediateFieldInProof X.Ω (existsEncArr a) / intermediateFieldInProof X.Ω (existsEncArr a₀) ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers)) := IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : snocLast) := ⟨⟩
    refine ⟨_, this, fun a j ha => normIdentity_48 ι _ fun σ s h f => X.intermediateFieldIdentity_27 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by positivity)
      (fun y hy => yIdentity_49 A₀ (fix _ fun z hz => ?_) (existsMvPolynomialTotalDegree _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (lMembership_2 ha (dvd_mul_left _ _)) (lMembership_2 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = intermediateFieldInProof X.Ω (existsEncArr a) / intermediateFieldInProof X.Ω (existsEncArr a₀) by
    obtain ⟨N, N₀, hN⟩ := submoduleMembership_32 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : intermediateFieldInProof X.Ω (existsEncArr a) = intermediateFieldInProof X.Ω (existsEncArr a₀) * e (θ a) := by rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  have matrixInProof_21 : EvenSubmoduleCardZmultiplesData r (fun t => ι (E t)) fun a => ι (θ a) :=
    EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective ι c₀ (by simpa only [hE, ← value] using intermediateFieldGt_2 X.pNeEval r₀)
  obtain ⟨a₁, z₁, top⟩ := matrixInProof_21.valueEqZero_7 hr (subgroupInProof_3.padicAlgClEqOne nd) (mulNeZeroTwoNeZeroGt_2 X.pNeEval hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (PadicAlgClRingAutTheory.metricStrictBound ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) : (intermediateFieldInProof X.Ω (existsEncArr a₁))⁻¹ * intermediateFieldInProof X.Ω (existsEncArr a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(intermediateFieldInProof X.Ω (existsEncArr a₁))⁻¹, ⟨(r : AlgebraicNumbers)⁻¹, abcAndLogarithmicRadicalBoundIffIs.2 (by simp [subgroupInProof_3.padicAlgClEqOne nd]), by simp⟩,
    fun t => ⟨E t, abcAndLogarithmicRadicalBoundIffIs.2 (ExistsMemIcoZpowMemISupOfDirectedTheory.normEqOne_12 matrixInProof_21 t).le, hE t⟩, fun a => ⟨one_ne_zero, fun b => ⟨_, abcAndLogarithmicRadicalBoundIffIs.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 r₀ hb
  have := congrArg norm (matrixInProof_21.mapsToIdentity (a + natDegreeEqEval c) _ hc)
  rw [add_add_sub_cancel, norm_mul, ExistsMemIcoZpowMemISupOfDirectedTheory.normEqOne_12 matrixInProof_21, one_mul, eq] at this
  have one : ‖ι (θ (a + natDegreeEqEval c) / θ a₁)‖ = 1 := by rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + natDegreeEqEval c) / θ a₁)⁻¹, abcAndLogarithmicRadicalBoundIffIs.2 ?_, by simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end ExplicitAbelianVarieties
