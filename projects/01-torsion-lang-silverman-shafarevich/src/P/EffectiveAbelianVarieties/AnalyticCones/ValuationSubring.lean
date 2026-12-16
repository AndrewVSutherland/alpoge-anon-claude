import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix
import P.EffectiveAbelianVarieties.ComplexTori.ExistsIsAlgebraic
import P.EffectiveAbelianVarieties.AnalyticCones.SubmoduleMatrixConj

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}

variable (ε A) in
def subgroupRingAut (γ : DualCondition K) : Prop := (∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def valuationSubringInProof_5 (γ : DualCondition K) : Prop := ∃ F, OpensDifferentiableAtToMulData X.Ω 1 F ∧ (∀ l, π l = 0 → algebraicIndependentEqZero 1 (existsEncArr (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (existsEncArr (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (subIsSymm a b)) = ε (subIsSymm (U a) (U b))

open CategoryTheory in
theorem KerIsOfFinAddOrderRangeKerData.valuationSubringInProof_3 [NumberField K] (h : KerIsOfFinAddOrderRangeKerData A X π) {γ : DualCondition K} (f : subgroupRingAut A ε γ) : valuationSubringInProof_5 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.analyticAtGtPolynomial
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AllData.Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl
  replace hπ : ∀ a, io (π a) = j (existsEncArr a) := hπ
  have inj : Function.Injective io := AllData.injectiveInProof_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : EncArrTopEncData A e} (q : n • y = 0) : ∃ P, io P = y :=
    AllData.pIdentity_3 (AllData.isAlgebraicAlgebraicNumbers finInf) rfl z q
  have fx (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (EncArrTopEncData A e) :=
    { toFun σ := (cjImpl A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl (RingHom.id ℂ) ≫ P.xIdentity_2 = _
        simp [AllData.specMapImpl])
      map_mul' σ τ := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.xIdentity_2 =
          AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl (τ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2
        simp [AllData.specMapImpl]) }
  have existsCastSubmatrix (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) (ν : DualCondition K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AllData.Pt.ext (by
    change AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl e ≫ _ =
      AllData.specMapImpl e ≫ AllData.specMapImpl (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2]
    congr 2
    exact RingHom.ext q)
  have ga : J.ValuationMvPolynomialCondition X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.gEqInl _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AllData.expLtMatrix P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsIsAlgClosureAlgebraicNumbers e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.FinrankIdentityCondition_2 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := existsRingAut_2 e γ.1
  have isHomogeneousIdentity : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := submoduleMatrixConj ga ⟨σ, J.MatrixFrameConeData.rangeIdentity_2 isHomogeneousIdentity⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, existsCastSubmatrix _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.minpolyIdentity.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.MatrixFrameConeData.conj ga isHomogeneousIdentity
  obtain rfl := J.MatrixFrameConeData.bIdentity_9 ga isHomogeneousIdentity (J.MatrixFrameConeData.mapPowMapNsmul isHomogeneousIdentity a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N inlInr_2 => ?_⟩
  · rw [normedFieldEq_2, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • existsEncArr a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← normedFieldEq_2, ← hπ, ha, map_zero]
  have l2Impl : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := submoduleMembership_37 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (l2Impl _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, existsEncArr (((m : ℚ)⁻¹ • U₁) a) = U (existsEncArr a) := fun a => by
    rw [LinearMap.smul_apply, symEq_5, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.minpolyIdentity.sg.intermediateFieldNeZero_2
    (X.minpolyIdentity.sg.differentiableAtGtTop.continuousInProof.ext_on denseIsRat continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 hx
      exact (X.minpolyIdentity.polynomialMvPolynomial a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (existsEncArr a) (l2Impl _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← normedFieldEq_2, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (existsCastSubmatrix _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.minpolyIdentity.polynomialMvPolynomial, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [ExtBasisNsmulRightInjectiveTheory.constantCoeffEqAdd, LinearMap.mk₂_apply] at this
    simp only [map_smul, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3] at this
    rw [← hσ, X.minpolyIdentity.ex, X.minpolyIdentity.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← symIdentity_28,
      ← symIdentity_28, v, v]
    convert this using 3 <;> push_cast <;> ring

end ThetaConstants.repEqZero

end
