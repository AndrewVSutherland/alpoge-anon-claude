import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.EtaleCoordinates.IntermediateField
import P.EffectiveAbelianVarieties.ComplexUniformization.AnalyticOnNhdGtSum

namespace TotalDegreeMatrixCondition.B.G

open AlgebraicNumberSetting AllData Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open MulLeProductMapTheory hSubmoduleZModEqLeAddLeft in
theorem xIdentityIdentity_8 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ Pt A σ} (k : OpensSurjSurjectiveData t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).xIdentity_2 ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V ∧ p z = q z * ev (u z).xIdentity_2 V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).xIdentity_2 (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := topLeRange (S := R) θ
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.isOpen_iff.1 (k.differentiableAtGtTop U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(idealBound_2 (R := R) θ (u a).xIdentity_2 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self tendstoGtAtTop) (Set.mem_univ x)))).choose⟩
  choose! Z hZImpl using fun z (m : z ∈ Metric.ball a r) => idealBound_2 (R := R) θ (u z).xIdentity_2 (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have analyticAtGtPolynomial : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((ThetaCharacteristics.K.analyticOnNhdInProof (k.differentiableAtGtTop U s').1 (k.differentiableAtGtTop U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [hZImpl z m]
        exact (depEqEval h₁ _).2 s'
  refine ⟨r, tendstoGtAtTop, fun b m v => ?_⟩
  obtain ⟨f, g, pairIdentity, e⟩ := notIsUnitConstantCoeff (S := R) θ (z₀ := Z b) (hZImpl b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨analyticAtGtPolynomial g z n, analyticAtGtPolynomial f z n, fun q => pairIdentity
    ((analyticAtGtPolynomial f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [hZImpl z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem intermediateFieldGtXIdentity {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ Pt A σ} (k : OpensSurjSurjectiveData t u)
    (s : Γ(A.X.left, V)) : intermediateFieldInProof_8 fun z => ev (u z).xIdentity_2 V s := by
  choose r tendstoGtAtTop h using xIdentityIdentity_8 k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).xIdentity_2 ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (tendstoGtAtTop a))
  have c : closure {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, tendstoGtAtTop a, fun z q => by
      obtain ⟨b, b1Impl, b2Impl⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b b1Impl b2Impl
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, b1Impl, b2Impl⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b b1Impl b2Impl
  have := e a (Metric.mem_ball_self (tendstoGtAtTop a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (tendstoGtAtTop a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem isCompactMemAdd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end TotalDegreeMatrixCondition.B.G
