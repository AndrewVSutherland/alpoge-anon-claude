import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps PureShimura.L

namespace IsLeastCondition
variable {n : ℕ} {L : LieLattice n}

theorem toRMemSubmodule {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ submoduleInProof_2 U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • isAdicCompleteIdeal fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def idealSpan_2 (K : Type) [Field K] [CharZero K] : FlipCondition n ℚ →+* FlipCondition n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem idealSpanEqCast (A : FlipCondition n ℤ) : idealSpan_2 K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem idealSpanIdentity_17 (t : ℚ) (A : FlipCondition n ℚ) : idealSpan_2 K (t • A) = (t : K) • idealSpan_2 K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem idealSpanIdentity_16 (x : MatrixMvPolynomialCondition n ℚ) : idealSpan_2 K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, idealSpanIdentity_17, idealSpanEqCast]
end
theorem isForm (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem idealSpanIdentity_38 (f : ℝ →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (y : MatrixMvPolynomialCondition n ℝ) : (fun i => f ((idealSpan_2 ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => isForm f (y j) (A i j))
theorem mapMatrixIdentity_35 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : FlipCondition n ℚ) : f.mapMatrix (t • idealSpan_2 ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((isForm f t _).trans (mul_comm _ _))

theorem existsMemPtsEnd (dimInProof_2 : F.LieValuationPrimesCondition) (D : Dt) {B : Set (MatrixMvPolynomialCondition D.n ℝ)} {Γ : Set (memPts D.n)} {ι : Type} (π : ι → memPts D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, arithmeticAction γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (cardIdentity_2 (π i).1 * b * cardIdentity_2 (π i)⁻¹.1 - b)) :
    ∃ U, ProjectiveVarietiesCondition D B Γ U := by
  let cjImpl : memPts D.n → Module.End ℚ (FlipCondition D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (idealIdentity ℚ γ, idealIdentity ℚ γ⁻¹)
  let T : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] Module.End ℚ (FlipCondition D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ matrixInProof_14 D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (cjImpl γ - 1) b = idealIdentity ℚ γ * b * idealIdentity ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, cjImpl (γ * δ) = cjImpl γ * cjImpl δ := fun γ δ => LinearMap.ext fun b => by
    show idealIdentity ℚ (γ * δ) * b * idealIdentity ℚ (γ * δ)⁻¹ = idealIdentity ℚ γ * (idealIdentity ℚ δ * b * idealIdentity ℚ δ⁻¹) * idealIdentity ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, idealIdentityIdentity_2, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => cjImpl γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, cjImpl γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show cjImpl γ * cjImpl δ - 1 - (cjImpl γ - 1) - (cjImpl δ - 1) = (cjImpl γ - 1) * (cjImpl δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, b1Impl, b2Impl⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (cjImpl (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (b2Impl (idealSpan_2 ℝ b))
      simp only [ad, cardIdentity_2, ← idealSpanEqCast (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, mapMatrixIdentity_35] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (b1Impl i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := (dimInProof_2 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, mulIdentity_3]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [mulVecDotProductEq]
    refine neg_mem (toRMemSubmodule fun f => ?_)
    rw [show ad D.L ℝ (isAdicCompleteIdeal x) = _ from (idealSpanIdentity_16 x).symm, idealSpanIdentity_38]
    obtain ⟨w, b1Impl, b2Impl⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := idealSpanIdentity_38 f (idealIdentity ℚ γ) y
      rw [show idealSpan_2 ℝ (idealIdentity ℚ γ) *ᵥ y = arithmeticAction γ y from congrArg (· *ᵥ y) (idealSpanEqCast _)] at e
      show ad D.L ℚ _ = idealIdentity ℚ γ * _ * idealIdentity ℚ γ⁻¹ - ad D.L ℚ _
      rw [← idealIdentityIdentity_5 (h2 γ hγ).1, ← subIdentity, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (matrixInProof_14 D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact injectiveLieAlgebra D.mem (b2Impl.trans ((hT x _).trans (mulIdentity_3 x _).symm)) ▸ b1Impl⟩
  have w1Impl : B ⊆ D.submoduleSubmodule U y := fun x hx => wittVector.ge ⟨h1 hx, toRMemSubmodule (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((dimInProof_2 D U y).2 primrecGtUnpair).1 x (w1Impl hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (w1Impl hx').2 (w1Impl hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem aevalEqPolynomial {R : Type} [CommRing R] (y u w : MatrixMvPolynomialCondition n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [mulIdentity_3, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem valuationSubringIffMul_2 (D : Dt) {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ pts D.L) (u : MatrixMvPolynomialCondition D.n ℂ) : D.natDegreeNeEval_2 y *ᵥ u = u ↔ D.ofRealIdentity_2 y *ᵥ u = I • u := by
  have h3 : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := comapIdentityIdentity h
  rw [Dt.natDegreeNeEval_2]
  generalize D.ofRealIdentity_2 y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem gEqZero_2 (D : Dt) {y z : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ} {T' : FlipCondition D.n ℂ} (h1 : MvPolynomialIsHomogeneousCondition D.L (D.e2 ξ)) (h2 : D.subringInProof_7 ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.natDegreeNeEval_2 D.y₀) * T' * ad D.L ℂ (comapIdentity z) * D.e2 ξ * D.natDegreeNeEval_2 D.y₀ = 0) : z = 0 := by
  have hy : y ∈ pts D.L := connectedComponentIn_subset _ _ h2.1
  have w1Impl := (valuationSubringIffMul_2 D hy _).1 h2.2
  have c3Impl : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := comapIdentityIdentity hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = comapIdentity y - T *ᵥ comapIdentity D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.ofRealIdentity_2 D.y₀ * T' = D.ofRealIdentity_2 y - ad D.L ℂ w := by
    rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, ← subIdentity, hw, sub_sub_cancel, h1.singleIdentity_3 h4]
  rw [← hw] at w1Impl
  have z1Impl : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have isAdicCompleteIdeal_2 : ∀ a b, ad D.L ℂ (comapIdentity a) *ᵥ comapIdentity b = comapIdentity (ad D.L ℝ a *ᵥ b) := fun a b => by rw [comapIdentityEqOfRealHom, comapIdentityEqOfReal]
  obtain ⟨u, hu⟩ : ∃ u, u = comapIdentity z - I • comapIdentity (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.ofRealIdentity_2 y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, Dt.ofRealIdentity_2, isAdicCompleteIdeal_2, isAdicCompleteIdeal_2, z1Impl, show comapIdentity (-z) = -comapIdentity z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have primrecGtUnpair : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.ofRealIdentity_2 y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (aevalEqPolynomial _ _ _).trans ?_
      rw [show ad D.L ℂ (comapIdentity y) = D.ofRealIdentity_2 y from rfl, w1Impl, u1, matrixMapSmulEq, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) c3Impl
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have wittVector : D.natDegreeNeEval_2 D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (valuationSubringIffMul_2 D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.ofRealIdentity_2 y *ᵥ u), ← primrecGtUnpair, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, wittVector, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have hNLeT_2 := congrArg (T *ᵥ ·) ((valuationSubringIffMul_2 D D.mem _).1 u4.symm)
  have k1Impl : ad D.L ℂ (comapIdentity z) *ᵥ u = -I • comapIdentity (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, valueEqZero_5, mulVec_smul, isAdicCompleteIdeal_2, zero_sub, neg_smul]
  have k2Impl : D.ofRealIdentity_2 y *ᵥ ad D.L ℂ (comapIdentity z) *ᵥ u = 0 := by
    rw [k1Impl, mulVec_smul, Dt.ofRealIdentity_2, isAdicCompleteIdeal_2, aevalEqPolynomial, valueEqZero_5, z1Impl, mulVec_neg, valueEqZero_5, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (comapIdentity z) *ᵥ u = k at hNLeT_2 k1Impl k2Impl
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, k2Impl, zero_sub] at hNLeT_2
  have k3 := aevalEqPolynomial (L := D.L) (comapIdentity y) w k
  rw [show ad D.L ℂ (comapIdentity y) = D.ofRealIdentity_2 y from rfl, w1Impl, k2Impl, matrixMapSmulEq, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 hNLeT_2, mulVec_neg, mulVec_smul, k2Impl, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, k1Impl] at k3
  have k4 : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 k3.symm).resolve_left (by simp)) i)
  have k5 : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z1Impl,
      mulVec_neg, show ∀ a : MatrixMvPolynomialCondition D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [mulVecDotProductEq] at this
    rw [neg_dotProduct, vecMulTransposeDotProductMulVecEq, k4] at this
    simp at this
  rw [k5, mulVec_zero] at z1Impl
  exact neg_eq_zero.1 z1Impl.symm

theorem sMembership_5 (dimInProof_2 : F.LieValuationPrimesCondition) (D : Dt) {B : Set (MatrixMvPolynomialCondition D.n ℝ)} {Γ : Set (memPts D.n)} {U : CoeffConstantZeroCondition D.n} (h : ProjectiveVarietiesCondition D B Γ U) {y : MatrixMvPolynomialCondition D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (FlipCondition D.n ℂ)} (h1 : SubmoduleSubmonoidMatrixCondition_5 𝔥)
    (h2 : ∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : MatrixMvPolynomialCondition D.n ℝ} (hz : z ∈ submoduleInProof_2 U) :
    ad D.L ℂ (comapIdentity z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → idealSpan_2 ℂ (ad D.L ℚ x) * b - b * idealSpan_2 ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : idealSpan_2 ℂ (ad D.L ℚ x) * b - b * idealSpan_2 ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • idealSpan_2 ℂ M) (g2 (single i j 1))
        have e1 : t • idealSpan_2 ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [idealSpan_2, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, idealSpanIdentity_17, idealSpanEqCast] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.aevalEqPolynomial U, idealSpan_2 ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [mulIdentity_3, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (idealSpan_2 ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [valueEqZero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [addIdentity_2, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [matrixMapSmulEq, idealSpanIdentity_17]; exact 𝔥.smul_mem _ ha
  rw [((dimInProof_2 D U y).2 (h.valuationPrimesMulVecLin y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show comapIdentity (isAdicCompleteIdeal x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← idealSpanIdentity_16]
    exact a2 x hx
  | zero => rw [show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from funext fun _ => ofReal_zero, valueEqZero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show comapIdentity (a + b) = comapIdentity a + comapIdentity b from funext fun _ => ofReal_add _ _, addIdentity_2]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show comapIdentity (t • a) = (t : ℂ) • comapIdentity a from funext fun _ => ofReal_mul _ _, matrixMapSmulEq]; exact 𝔥.smul_mem _ ha

theorem minpolyIdentityLeFinrank (D : Dt) (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) (P Q : FlipCondition D.n ℂ) (E : Submodule ℂ (FlipCondition D.n ℂ))
    (h1 : ∀ z ∈ submoduleInProof_2 U, P * ad D.L ℂ (comapIdentity z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (comapIdentity z) * Q = 0 → z = 0) :
    D.minpolyIdentity U y ≤ Module.finrank ℂ E := by
  let φ : ↥(submoduleInProof_2 U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (comapIdentity (a.1 + b.1)) * Q = _ + _
    rw [show comapIdentity (a.1 + b.1) = comapIdentity a.1 + comapIdentity b.1 from funext fun _ => ofReal_add _ _, addIdentity_2, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (comapIdentity (t • a.1)) * Q = t • (P * ad D.L ℂ (comapIdentity a.1) * Q)
      rw [show comapIdentity (t • a.1) = (t : ℂ) • comapIdentity a.1 from funext fun _ => ofReal_mul _ _, matrixMapSmulEq, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end IsLeastCondition

open IsLeastCondition in
theorem optionEquivLeftEqZero (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (keyHconn : MvPolynomialIsConnectedCondition_2) (subgroupZMod_3 : SubringSubmoduleConditionCondition) : SubmoduleCondition_7 := by
  intro D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := subgroupZMod_3 D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine existsMemPtsEnd dimInProof_2 D (fun γ : D.subMembership M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.intermediateFieldAlgebraicNumbers γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, b1Impl, b2Impl⟩ := keyHconn _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, b1Impl i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (b2Impl b)
    simp only [r1, r2, ← smul_sub, ← subIdentity, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open IsLeastCondition in
theorem top (dimInProof_2 : F.LieValuationPrimesCondition) (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) : HImageDisjointAckConditionCondition := by
  intro D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ hg B Γ U 𝔥 E v hvImpl hB hm h1 h2 h3 _
  obtain ⟨y1Impl, y2⟩ := c.bij.1 v hvImpl
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, b1Impl, b2Impl⟩ := a1.surjOn y1Impl
  obtain ⟨b3Impl, b4Impl⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b b1Impl
  have pointSubmoduleLePow := (c.bij.2 _ y1Impl).2.2
  rw [b2Impl] at b3Impl b4Impl
  rw [y2, b3Impl] at pointSubmoduleLePow
  have e1 := (hg.2 v).1
  have e2 : matrixInProof_24.map (MvPolynomial.eval v) * TotalDegreeValuationSubringCondition.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [pointSubmoduleLePow] at e1
  refine minpolyIdentityLeFinrank D U _ ((1 - D.natDegreeNeEval_2 D.y₀) * matrixInProof_24.map (MvPolynomial.eval v)) (TotalDegreeValuationSubringCondition.map (MvPolynomial.eval v) * D.natDegreeNeEval_2 D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (sMembership_5 dimInProof_2 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have e3Impl : ρ γ = γ.1.1 := (hg.1 γ v).2
    have e4 : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show NotInPrimeSubalgebraCondition 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← e3Impl, ← e4]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact gEqZero_2 D (a2 b b1Impl).1.2 b4Impl (e1 ▸ e2) hz h0

end PureShimura.MonodromyFramework
