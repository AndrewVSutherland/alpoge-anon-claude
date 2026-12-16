import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubgroupMemPts

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix

section Gen
open PureShimura.L PureShimura.LT PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.SpecialClosureComplexity.R
variable {D : Dt}

theorem cenIff_9 {W : CoeffConstantZeroCondition D.n} {w : MatrixMvPolynomialCondition D.n ℚ} : w ∈ D.cenImpl W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [Dt.cenImpl, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem cenIff_7 {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {w : MatrixMvPolynomialCondition D.n ℚ} :
    w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t ↔ w ∈ D.cenImpl U ∧ ad D.L ℚ (zeroLocusGt t) *ᵥ w = 0 := by
  simp only [PureShimura.SpecialClosureComplexity.algebraMapIdentity_3, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem vEqZero_41 {v : MatrixMvPolynomialCondition D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem addIdentity_698 (a b : MatrixMvPolynomialCondition D.n ℚ) : isAdicCompleteIdeal (a + b) = isAdicCompleteIdeal a + isAdicCompleteIdeal b := by funext i; simp [isAdicCompleteIdeal]

theorem aevalIdentityMembership_16 {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ}
    (hsub : ∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U)
    (hc : ∀ s ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ w ∈ D.cenImpl U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ∀ w' ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ∀ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t,
      ad D.L ℚ a *ᵥ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (cenIff_7.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [mulVecDotProductEq, hc s' hs' w (cenIff_7.1 hw).1, neg_zero]
  rw [addIdentity_2, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem mulIdentity_971 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ pts D.L) : D.ofRealIdentity_2 y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := comapIdentityIdentity hy
  simp only [Dt.pm]
  calc D.ofRealIdentity_2 y * ((2 : ℂ)⁻¹ • (Complex.I • D.ofRealIdentity_2 y - D.ofRealIdentity_2 y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.ofRealIdentity_2 y * D.ofRealIdentity_2 y) - D.ofRealIdentity_2 y * D.ofRealIdentity_2 y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.ofRealIdentity_2 y ^ 2 + D.ofRealIdentity_2 y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.ofRealIdentity_2 y - D.ofRealIdentity_2 y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem aevalIdentityIdentity_83 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (commuteRefl : ValuationConditionLieCondition) (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ)
    (h : PureShimura.SpecialClosureComplexity.subgroupInProof_4 D y U t B) :
    (D.IntegralIdentityLogCondition (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) y ∧ zeroLocusGt t ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t ∧
      (∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0) ∧
      (∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, (∀ a' ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.aevalEqPolynomial (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) = PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ∧
    ∀ x, D.IntegralIdentityLogCondition (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) x → x ∈ D.submoduleSubmodule (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y := by
  have hT : D.valuationPrimes U y := h.evalInProof_2.1.1
  have hN : D.SubSubmoduleCondition U y := hT.1
  have hNsImpl : D.SubSubmoduleCondition (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y := (PureShimura.SpecialClosureComplexity.R.valuationPrimesAevalIdentity hT).1
  have hcen : D.cenImpl (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = D.cenImpl U := (commuteRefl D U y hT).2.1
  have ht : zeroLocusGt t ∈ D.cenImpl U := h.fullEqSingle.1.1
  have hc : ∀ s ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ w ∈ D.cenImpl U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    cenIff_9.1 (hcen ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ∀ w' ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.fullEqSingle.2.2 w hw w' (cenIff_7.1 hw').2
  have hy0 : ∀ w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℝ y *ᵥ isAdicCompleteIdeal w = 0 := fun w hw =>
    h.fullEqSingle.1.2 w (cenIff_7.1 hw).1 (by rw [mulVecDotProductEq, (cenIff_7.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U := hNsImpl.2.1
  have hbrImpl := aevalIdentityMembership_16 hsub hc hab
  have hSub : D.Sub (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (hbrImpl a ha b hb)
  have hCenIffIdentity : zeroLocusGt t ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t := cenIff_7.2 ⟨ht, valueEqZero_5 _⟩
  have hyV : y ∈ submoduleInProof_2 (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) := by
    obtain ⟨a, ha, hz⟩ := (addBound_3 D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := vEqZero_41 fun φ => by
      rw [matrixIdentityMapNegEq]; exact (cenIff_9.1 ht) _ (toRMemSubmodule.1 ha φ)
    have hytImpl : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := h.fullEqSingle.1.2 _ ht (valueEqZero_5 _)
    have hz' : y - a ∈ submoduleInProof_2 (PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) := toRMemSubmodule.2 fun φ => cenIff_7.2 ⟨toRMemSubmodule.1 hz φ, by
      rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, subIdentity, Matrix.sub_mulVec, hytImpl, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (submoduleIff_2.2 (PureShimura.SpecialClosureComplexity.R.uLeAevalIdentity.trans le_sup_left) ha) (submoduleIff_2.2 le_sup_right hz')
  have hz0Impl : ∀ s ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, (∀ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine PureShimura.TorCondition.wEqZero hNsImpl hs fun a ha => ?_
    have hd : D.aevalEqPolynomial (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U := ((dimInProof_2 D (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y).2 (PureShimura.SpecialClosureComplexity.R.valuationPrimesAevalIdentity hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := vecMulTransposeDotProductMulVecEq (L := D.L) x s x'
      rw [mulVecDotProductEq, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right hCenIffIdentity, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, mulVecDotProductEq, hc s hs _ ht, neg_zero, (cenIff_7.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := hz0Impl s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [addIdentity_2, Matrix.add_mulVec, mulVecDotProductEq w, hc a' ha' w (cenIff_7.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.fullEqSingle.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hbrImpl a ha b hb
    · have hd : D.aevalEqPolynomial (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U := ((dimInProof_2 D (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y).2 (PureShimura.SpecialClosureComplexity.R.valuationPrimesAevalIdentity hT)).2.1
      calc PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U = D.aevalEqPolynomial (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have hNV : D.SubSubmoduleCondition (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) y := ⟨hN.1, hSub, fun v hvImpl => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hvImpl
      rw [addIdentity_698, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact submoduleIff_2.2 le_sup_left (hNsImpl.2.2 s hs)⟩
    have hAddBoundIdentity_8 := (addBound_3 D _ y hNV).2.2.2.2.2.1
    have hAddBoundIdentity_11 := (addBound_3 D _ y hNsImpl).2.2.2.2.2.1
    have hxV : x ∈ D.submoduleSubmodule (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.ofRealIdentity_2 y *ᵥ linearMapCompLeft D.n a = comapIdentity (ad D.L ℝ y *ᵥ isAdicCompleteIdeal a) := fun a => by
      rw [Dt.ofRealIdentity_2, comapIdentityIdentity_6, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal]
    have hslImpl : D.slice (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) y ≤ D.slice (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y := by
      intro z hz
      obtain ⟨hzV, v, hvImpl⟩ := Submodule.mem_inf.1 hz
      have hle : integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) ≤ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) ⊔ integralBound (PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) :=
        PureShimura.SpecialClosureComplexity.R.integralBoundLeLinearMap.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (PureShimura.SpecialClosureComplexity.R.qParamIff hs)) (Submodule.mem_sup_right (PureShimura.SpecialClosureComplexity.R.qParamIff hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.ofRealIdentity_2 y *ᵥ w = 0 := by
        have := PureShimura.SpecialClosureComplexity.R.integralBoundBound (V := ⊥) (A := D.ofRealIdentity_2 y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [comapIdentity]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.ofRealIdentity_2 y *ᵥ u ∈ integralBound (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) :=
        PureShimura.SpecialClosureComplexity.R.integralBoundBound (A := D.ofRealIdentity_2 y) (fun a ha => by rw [hac]; exact PureShimura.SpecialClosureComplexity.R.comapIdentityMemIntegralBound (hNsImpl.2.2 a ha)) u hu
      have hz1Impl : D.ofRealIdentity_2 y *ᵥ z = -Complex.I • z := by
        rw [← hvImpl, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mulIdentity_971 (PureShimura.TorCondition.xMemPts hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at hz1Impl
      have hw1 : w = Complex.I • (D.ofRealIdentity_2 y *ᵥ u + Complex.I • u) := by
        rw [hz1Impl, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, hvImpl⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (hAddBoundIdentity_11 x hx.1).2 (hslImpl ((hAddBoundIdentity_8 x hx.1).1 hxV))
theorem existsMulVecLinLinearMap {n : ℕ} (A T : FlipCondition n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let periodPair_4 := T.mulVecLin
  let R := LinearMap.range periodPair_4
  have hTR : ∀ x ∈ R, periodPair_4 x ∈ R := fun x _ => LinearMap.mem_range_self periodPair_4 x
  have supportCoeff_37 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [periodPair_4, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have aevalCoeff_5 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let FlipClosedCondition : R →ₗ[ℚ] R := periodPair_4.restrict hTR
  let LamIsAlgebraicCondition : R →ₗ[ℚ] R := A.mulVecLin.restrict supportCoeff_37
  have inj : Function.Injective FlipClosedCondition := by
    intro x y hxy
    have : T *ᵥ ((x : MatrixMvPolynomialCondition n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (aevalCoeff_5 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo FlipClosedCondition inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ LamIsAlgebraicCondition
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : MatrixMvPolynomialCondition n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : MatrixMvPolynomialCondition n ℚ) + (m : ℚ) • (T *ᵥ (r : MatrixMvPolynomialCondition n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (supportCoeff_37 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have hEvalGtInl : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := aevalCoeff_5 _ hxR hEvalGtInl
  have hAr : A *ᵥ (r : MatrixMvPolynomialCondition n ℚ) + (m : ℚ) • (T *ᵥ (r : MatrixMvPolynomialCondition n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra hNeInProof
    have hCr : C r = (-(m : ℚ)) • r := by
      have h1 : LamIsAlgebraicCondition r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : MatrixMvPolynomialCondition n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : MatrixMvPolynomialCondition n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, hAr]
      show e.symm (LamIsAlgebraicCondition r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have logHeightLeFinrank : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hCr, hNeInProof⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 logHeightLeFinrank)))
  have hTransport : (r : MatrixMvPolynomialCondition n ℚ) = 0 := by rw [hr0]; rfl
  rw [hTransport, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [hTransport, sub_zero] at hx0; exact hx0

theorem valueEqZero_888 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (t : MatrixMvPolynomialCondition D.n ℚ) (hytImpl : ad D.L ℝ y *ᵥ isAdicCompleteIdeal t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v hvImpl
  have hcqImpl : ∀ u : MatrixMvPolynomialCondition D.n ℚ, isAdicCompleteIdeal (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ isAdicCompleteIdeal u := fun u => by rw [PureShimura.TorCondition.matrixIdentity_12, PureShimura.TorCondition.matrixIdentity_113]
  have hw : ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) = 0 := by rw [← hcqImpl, hvImpl]; funext i; simp [isAdicCompleteIdeal]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (isAdicCompleteIdeal t)) := by
    have := mulIdentity_3 (L := D.L) y (isAdicCompleteIdeal t); rw [hytImpl, valueEqZero] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (matrixInProof_21 D.L y) (ad D.L ℝ (isAdicCompleteIdeal t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ (ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ isAdicCompleteIdeal v) = 0 := by
    rw [Matrix.mulVec_mulVec (isAdicCompleteIdeal v) (matrixInProof_21 D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := vecMulTransposeDotProductMulVecEq (L := D.L) (isAdicCompleteIdeal t) (isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v)) (matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.summableGtExp y *ᵥ isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [PureShimura.TorCondition.traceIdentity_2, show matrixInProof_21 D.L y *ᵥ isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) = matrixInProof_21 D.L y *ᵥ (ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ isAdicCompleteIdeal v) by rw [hcqImpl],
      key, neg_zero]
  by_contra hNeInProof
  have hne' : isAdicCompleteIdeal (ad D.L ℚ t *ᵥ v) ≠ 0 := fun h0Impl => hNeInProof (funext fun i => by
    have := congrFun h0Impl i; simpa [isAdicCompleteIdeal] using this)
  have := (PureShimura.TorCondition.posDefInProof hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem bMemAevalIdentity (commuteRefl : ValuationConditionLieCondition) (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ) (h : PureShimura.SpecialClosureComplexity.subgroupInProof_4 D y U t B)
    (hMLeR_2 : PureShimura.E.CoreConditionGeneralPosition D (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U)) :
    ∃ a ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t := by
  have hT : D.valuationPrimes U y := h.evalInProof_2.1.1
  have hN : D.SubSubmoduleCondition U y := hT.1
  have hcen : D.cenImpl (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = D.cenImpl U := (commuteRefl D U y hT).2.1
  have ht : zeroLocusGt t ∈ D.cenImpl U := h.fullEqSingle.1.1
  have ht' : zeroLocusGt t ∈ D.cenImpl (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) := hcen.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := hMLeR_2
  have hat : ad D.L ℚ a₀ *ᵥ zeroLocusGt t = 0 := cenIff_9.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (zeroLocusGt t) = ad D.L ℚ (zeroLocusGt t) * ad D.L ℚ a₀ := by
    have := mulIdentity_3 (L := D.L) a₀ (zeroLocusGt t); rw [hat, valueEqZero] at this; exact sub_eq_zero.1 this.symm
  have hytImpl : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := h.fullEqSingle.1.2 _ ht (valueEqZero_5 _)
  obtain ⟨m, hm⟩ := existsMulVecLinLinearMap _ _ hcomm (valueEqZero_888 hN.1 (zeroLocusGt t) hytImpl)
  refine ⟨a₀ + (m : ℚ) • zeroLocusGt t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (cenIff_7.2 ⟨ht, valueEqZero_5 _⟩))), fun b hb => ?_⟩
  rw [addIdentity_2, matrixMapSmulEq] at hb
  obtain ⟨hA, hEqInProof_35⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have htsImpl : ad D.L ℚ (zeroLocusGt t) *ᵥ s = 0 := by rw [mulVecDotProductEq, cenIff_9.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, cenIff_7.2 ⟨hcen ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, htsImpl, zero_add] at hEqInProof_35; exact hEqInProof_35
theorem mulPos_11 {P Q : CoeffConstantZeroCondition D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ q = 0)
    (d1 : D.MatrixSubmoduleCondition P N₁) (d2 : D.MatrixSubmoduleCondition Q N₂) : D.MatrixSubmoduleCondition (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : zeroLocusGt ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • zeroLocusGt b₁ + (N₁ : ℚ) • zeroLocusGt b₂ := by
    funext i; simp [zeroLocusGt]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : MatrixMvPolynomialCondition D.n ℚ, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = v ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ u := fun u v => traceIdentityTraceMulCommEq (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have e3Impl : zeroLocusGt b₂ ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have e4 : zeroLocusGt b₁ ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * e3Impl + (N₁ : ℚ) * e2 - (N₂ : ℚ) * e4

theorem existsAevalIdentity_3 (dimInProof_2 : F.LieValuationPrimesCondition) (commuteRefl : ValuationConditionLieCondition) (c : ℕ)
    (hc : ∀ (U : CoeffConstantZeroCondition D.n) (X : ℕ), PureShimura.AdelicGaloisAction.SubmoduleSpanCondition U X → (∀ y, D.SubSubmoduleCondition U y → ∃ N ≤ (X + 2) ^ c, D.MatrixSubmoduleCondition U N) ∧
      ∀ V, PureShimura.AdelicGaloisAction.SubmoduleSpanCondition V X → PureShimura.AdelicGaloisAction.SubmoduleSpanCondition (U ⊓ V) ((X + 2) ^ c) ∧ PureShimura.AdelicGaloisAction.SubmoduleSpanCondition (PureShimura.AdelicGaloisAction.matrixInProof_96 D U V) ((X + 2) ^ c))
    (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ) (h : PureShimura.SpecialClosureComplexity.subgroupInProof_4 D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.MatrixSubmoduleCondition (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U ⊔ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) N := by
  have hT : D.valuationPrimes U y := h.evalInProof_2.1.1
  have hN : D.SubSubmoduleCondition U y := hT.1
  have hcen : D.cenImpl (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = D.cenImpl U := (commuteRefl D U y hT).2.1
  have ht : zeroLocusGt t ∈ D.cenImpl U := h.fullEqSingle.1.1
  have hcs : ∀ s ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ w ∈ D.cenImpl U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    cenIff_9.1 (hcen ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ∀ w' ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.fullEqSingle.2.2 w hw w' (cenIff_7.1 hw').2
  have hy0 : ∀ w ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, ad D.L ℝ y *ᵥ isAdicCompleteIdeal w = 0 := fun w hw =>
    h.fullEqSingle.1.2 w (cenIff_7.1 hw).1 (by rw [mulVecDotProductEq, (cenIff_7.1 hw).2, neg_zero])
  set Z := PureShimura.AdelicGaloisAction.matrixInProof_96 D (Submodule.span ℚ {zeroLocusGt t}) ⊥ with hZImpl
  have hByIdentity_302 : ∀ b, b ∈ Z ↔ ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 := by
    intro b
    simp only [hZImpl, PureShimura.AdelicGaloisAction.matrixInProof_96, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [matrixMapSmulEq, Matrix.smul_mulVec, hb, smul_zero]
  have hSubgroupZModIdentity_5 : PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t = PureShimura.AdelicGaloisAction.matrixInProof_96 D Z ⊥ := by
    ext b
    simp only [PureShimura.AdelicGaloisAction.matrixInProof_96, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [mulVecDotProductEq, h.fullEqSingle.2.2 b hb x ((hByIdentity_302 x).1 hx), neg_zero]
    · intro hb
      refine cenIff_7.2 ⟨cenIff_9.2 fun u hu => hb u ((hByIdentity_302 u).2 ?_), hb _ ((hByIdentity_302 _).2 (valueEqZero_5 _))⟩
      rw [mulVecDotProductEq, cenIff_9.1 ht u hu, neg_zero]
  obtain ⟨N₁, hEval_10, hd1Impl⟩ := h.evalInProof_2.2
  have hSubgroupZModEqSubmodule_2 : PureShimura.AdelicGaloisAction.SubmoduleSpanCondition (Submodule.span ℚ {zeroLocusGt t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.fullEqSingle.2.1⟩))
  have hSubmoduleIdentity_70 : ∀ X, PureShimura.AdelicGaloisAction.SubmoduleSpanCondition (⊥ : CoeffConstantZeroCondition D.n) X := fun X => bot_le
  have sZ := ((hc _ B hSubgroupZModEqSubmodule_2).2 ⊥ (hSubmoduleIdentity_70 B)).2
  have hTMembership := ((hc Z _ sZ).2 ⊥ (hSubmoduleIdentity_70 _)).2
  rw [← hSubgroupZModIdentity_5] at hTMembership
  have hZeroMemIdentity : D.SubSubmoduleCondition (PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, hd2Impl⟩ := (hc _ _ hTMembership).1 y hZeroMemIdentity
  have hPQ : ∀ p ∈ PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U, ∀ q ∈ PureShimura.SpecialClosureComplexity.algebraMapIdentity_3 D U t, p ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.aevalEqPolynomial (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) = PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U := ((dimInProof_2 D (PureShimura.SpecialClosureComplexity.aevalIdentity_2 D U) y).2 (PureShimura.SpecialClosureComplexity.R.valuationPrimesAevalIdentity hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [vecMulTransposeDotProductMulVecEq, hcs x (hd ▸ hx) q (cenIff_7.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, mulPos_11 hPQ hd1Impl hd2Impl⟩
  have hq3 : 3 ≤ B + 2 := by have := hd1Impl.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have s3Impl := aux _ _ s2
  have s4Impl : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s3Impl c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans s4Impl)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem SubringContainsSpecialLinear_7 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (commuteRefl : ValuationConditionLieCondition) (smImpl : PureShimura.AdelicGaloisAction.MatrixCondition_3) : SubfieldSubringCondition := by
  intro D
  obtain ⟨c, hc⟩ := smImpl D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h hMLeR_2 => ?_⟩
  have r := aevalIdentityIdentity_83 addBound_3 dimInProof_2 commuteRefl y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, bMemAevalIdentity commuteRefl y U t B h hMLeR_2⟩, existsAevalIdentity_3 dimInProof_2 commuteRefl c hc y U t B h, r.2.1, r.2.2⟩

theorem addBound_432 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (smImpl : PureShimura.AdelicGaloisAction.MatrixCondition_3) : SubfieldSubringCondition := SubringContainsSpecialLinear_7 addBound_3 dimInProof_2 (CardConditionSubmonoidEndCondition dimInProof_2) smImpl

end PureShimura.GaloisRepresentations
