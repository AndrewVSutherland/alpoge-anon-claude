import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.VecMulVecLift

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.artinLSeries
open Matrix Complex SiegelModularVarieties
open SubdomainZilberPink.ColIdentityBallData (singleIdentity_8 coneImpl valuationStrictBound RelEvalCondition OfRealSingleIdentityCondition ArithmeticActionOrderOfCondition ZilberPinkHolds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace D
section
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
def ratFuncEqTop (u : V) : V →ₗ[ℚ] V := LinearMap.id - (B u).smulRight ((2 / B u u) • u)
theorem subIdentity_111 (u v : V) : ratFuncEqTop B u v = v - (2 * B u v / B u u) • u := by
  rw [ratFuncEqTop, LinearMap.sub_apply, LinearMap.smulRight_apply, smul_smul, LinearMap.id_apply]
  congr 2
  ring

theorem natAbsEqAdd_3 [Fintype ι] (hB : ∀ v w, B v w = B w v) (e : ι → V) (hs : Submodule.span ℚ (Set.range e) = ⊤)
    (ho : ∀ i j, i ≠ j → B (e i) (e j) = 0) (hd : ∀ i, B (e i) (e i) ≠ 0) (G : (V →ₗ[ℚ] V) → Prop)
    (submonoidInProof : G LinearMap.id) (subgroupInProof_8 : ∀ u f, B u u ≠ 0 → G f → G (ratFuncEqTop B u ∘ₗ f)) (f : V →ₗ[ℚ] V)
    (hf : ∀ v w, B (f v) (f w) = B v w) : G f := by
  classical
  have r1 : ∀ u, B u u ≠ 0 → ∀ v w, B (ratFuncEqTop B u v) (ratFuncEqTop B u w) = B v w := fun u hu v w => by
    simp only [subIdentity_111, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB v u]
    field_simp
    ring
  have r2 : ∀ u f, B u u ≠ 0 → G (ratFuncEqTop B u ∘ₗ f) → G f := fun u f hu h => by
    have h1 : ratFuncEqTop B u ∘ₗ (ratFuncEqTop B u ∘ₗ f) = f := LinearMap.ext fun v => by
      have h2 : 2 * B u (f v) / B u u + 2 * (B u (f v) - 2 * B u (f v) / B u u * B u u) / B u u = 0 := by
        field_simp
        ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply, subIdentity_111, subIdentity_111, map_sub, map_smul, smul_eq_mul, sub_sub,
        ← add_smul, h2, zero_smul, sub_zero]
    exact h1 ▸ subgroupInProof_8 u _ hu h
  have addBound : ∀ u v, B u v = 0 → ratFuncEqTop B u v = v := fun u v h => by simp [subIdentity_111, h]
  have zMod_4 : ∀ v w, B v v = B w w → B (v - w) (v - w) ≠ 0 → ratFuncEqTop B (v - w) v = w := fun v w h h0 => by
    have h1 : 2 * B (v - w) v = B (v - w) (v - w) := by
      simp only [map_sub, LinearMap.sub_apply, h, hB w v]
      ring
    rw [subIdentity_111, h1, div_self h0, one_smul, sub_sub_cancel]
  suffices H : ∀ (s : Finset ι) (f : V →ₗ[ℚ] V), (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ s, f (e i) = e i) → G f from
    H Finset.univ f hf fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f _ h
    have : f = LinearMap.id := LinearMap.ext_on_range hs fun i => h i (Finset.notMem_empty i)
    exact this ▸ submonoidInProof
  | insert a s ha ih =>
    have key : ∀ f : V →ₗ[ℚ] V, (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ insert a s, f (e i) = e i) →
        B (f (e a) - e a) (f (e a) - e a) ≠ 0 → G f := fun f hf h h0 => by
      refine r2 _ f h0 (ih _ (fun v w => (r1 _ h0 _ _).trans (hf v w)) fun i hi => ?_)
      by_cases hia : i = a
      · rw [hia]; exact zMod_4 _ _ (hf _ _) h0
      · have h1 := h i (by simp [hia, hi])
        rw [LinearMap.comp_apply, h1]
        refine addBound _ _ ?_
        have h2 := hf (e a) (e i)
        rw [h1] at h2
        rw [map_sub, LinearMap.sub_apply, h2, sub_self]
    intro f hf h
    by_cases h0 : B (f (e a) - e a) (f (e a) - e a) = 0
    · refine r2 _ f (hd a) (key _ (fun v w => (r1 _ (hd a) _ _).trans (hf v w)) (fun i hi => ?_) ?_)
      · rw [LinearMap.comp_apply, h i hi]
        exact addBound _ _ (ho _ _ fun h1 => hi (h1 ▸ Finset.mem_insert_self a s))
      · have h1 := hf (e a) (e a)
        have h2 := hd a
        simp only [map_sub, LinearMap.sub_apply, h1, hB (f (e a)) (e a)] at h0
        have h3 : B (e a) (f (e a)) = B (e a) (e a) := by linarith
        simp only [LinearMap.comp_apply, subIdentity_111, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, h1, hB (f (e a)) (e a), h3, mul_div_assoc, div_self h2]
        intro h4
        exact h2 (by linarith)
    · exact key f hf h h0

theorem polynomialIdentity_2 {g : ℕ} (c : V →ₗ[ℚ] matrixSymplecticGroup g ℚ) (h1 : ∀ v, SubringIsHomogeneousOneData (c v))
    (h2 : ∀ v w, c v * c w + c w * c v = (-2 * B v w) • 1) (u : V) (f : V →ₗ[ℚ] V) (hu : B u u ≠ 0)
    (h : ∃ (x : matrixSymplecticGroup g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c (f v) * x) :
    ∃ (x : matrixSymplecticGroup g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c ((ratFuncEqTop B u ∘ₗ f) v) * x := by
  obtain ⟨x, ε, ν, a1, a2, a3, a4Impl⟩ := h
  have b1Impl : c u * c u = (-B u u) • 1 := by
    have := h2 u u
    linear_combination (norm := module) (2 : ℚ)⁻¹ • this
  refine ⟨c u * x, -ε, _, mul_ne_zero hu a1, ?_, by rcases a3 with rfl | rfl <;> simp, fun v => ?_⟩
  · have b2Impl : (c u)ᵀ * J (Fin g) ℚ * c u = B u u • J (Fin g) ℚ := by
      rw [eq_neg_of_add_eq_zero_left (h1 u), neg_mul, mul_assoc, b1Impl, mul_smul_comm, mul_one, neg_smul, neg_neg]
    calc (c u * x)ᵀ * J (Fin g) ℚ * (c u * x) = xᵀ * ((c u)ᵀ * J (Fin g) ℚ * c u) * x := by
          simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [b2Impl, mul_smul_comm, smul_mul_assoc, a2, smul_smul]
  · have b3Impl : c u * (ε • c (f v)) = (-ε) • c ((ratFuncEqTop B u ∘ₗ f) v) * c u := by
      rw [LinearMap.comp_apply, subIdentity_111, map_sub, map_smul, smul_mul_assoc, sub_mul, smul_mul_assoc, b1Impl, smul_smul,
        mul_neg, div_mul_cancel₀ _ hu, mul_smul_comm, eq_sub_of_add_eq (h2 u (f v))]
      module
    rw [mul_assoc, a4Impl, ← mul_assoc, b3Impl, mul_assoc]
end

theorem pNeNatDegree_2 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem coeffMemW {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

variable {m g : ℕ} {Q : subalgebraInProof_3 m ℤ} {K : CardSubMembershipCondition Q g}
theorem mulIdentity_835 (R : Type) [Field R] (h k : subalgebraInProof_3 m ℤ) : atTopElim R (h * k) = atTopElim R h * atTopElim R k :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem subalgebraEqOne (R : Type) [Field R] : atTopElim R (1 : subalgebraInProof_3 m ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem liftIdentity_2 {x y : matrixSymplecticGroup g ℚ} {h k : subalgebraInProof_3 m ℤ} {ε η : ℚ} (a : K.Lift x h ε) (b : K.Lift y k η) :
    K.Lift (x * y) (h * k) (ε * η) := fun v => by
  rw [mul_assoc, b, ← mul_assoc, mul_smul_comm, a, mulIdentity_835, ← mulVec_mulVec, ← smul_mul_assoc, smul_smul, mul_comm η,
    mul_assoc]
theorem mulEqDet {x y : matrixSymplecticGroup g ℚ} {h k : subalgebraInProof_3 m ℤ} {ε : ℚ} (a : K.Lift x h ε) (he : ε * ε = 1) (idealQuotient : x * y = 1)
    (yx : y * x = 1) (hk : h * k = 1) : K.Lift y k ε := fun v => by
  have h1 := congrArg (fun Z => ε • (y * Z * y)) (a (atTopElim ℚ k *ᵥ v))
  simp only [mulVec_mulVec, ← mulIdentity_835, hk, subalgebraEqOne, one_mulVec, smul_mul_assoc, mul_smul_comm, smul_smul, he,
    one_smul] at h1
  rw [← mul_assoc, yx, one_mul, ← mul_assoc, mul_assoc _ x, idealQuotient, mul_one] at h1
  rw [smul_mul_assoc, h1]
theorem isUnitIdentity {x : matrixSymplecticGroup g ℚ} {ν : ℚ} (hν : ν ≠ 0) (h : xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ) :
    x * x⁻¹ = 1 ∧ x⁻¹ * x = 1 := by
  have h1 : (-ν⁻¹ • (J (Fin g) ℚ * (xᵀ * J (Fin g) ℚ))) * x = 1 := by
    rw [smul_mul_assoc, mul_assoc, h, mul_smul_comm, J_squared, smul_smul, neg_mul, inv_mul_cancel₀ hν]
    simp
  have h2 := isUnit_det_of_left_inverse h1
  exact ⟨mul_nonsing_inv _ h2, nonsing_inv_mul _ h2⟩

theorem toRIdentity_19 {x : matrixSymplecticGroup g ℚ} {h : subalgebraInProof_3 m ℤ} {ε : ℚ} (a : K.Lift x h ε) (v : Fin m → ℝ) :
    toR x * K.comapIffValuation ℝ v = (ε : ℝ) • K.comapIffValuation ℝ (atTopElim ℝ h *ᵥ v) * toR x := by
  have c : ∀ u : Fin m → ℚ, toR (K.comapIffValuation ℚ u) = K.comapIffValuation ℝ fun i => (u i : ℝ) := fun u => by
    ext p q
    simp [toR, CardSubMembershipCondition.comapIffValuation, Fintype.linearCombination_apply, Matrix.sum_apply]
  have tm : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have b : ∀ j, toR x * K.comapIffValuation ℝ (Pi.single j 1) = (ε : ℝ) • K.comapIffValuation ℝ (atTopElim ℝ h *ᵥ Pi.single j 1) * toR x := fun j => by
    have h1 := congrArg toR (a (Pi.single j 1))
    rw [tm, tm, ← map_smul, c, c] at h1
    rw [← map_smul]
    convert h1 using 3
    · ext i
      simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · ext i
      simp [atTopElim]
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    mul_smul_comm, b, smul_mul_assoc, smul_comm (ε : ℝ)]

theorem singleIdentityIdentity_17 {h : GL (Fin m) ℤ} (hh : h.1ᵀ * Q * h.1 = Q) (z : Fin m → ℂ) :
    singleIdentity_8 Q (valuationStrictBound h z) (star (valuationStrictBound h z)) = singleIdentity_8 Q z (star z) := by
  have h1 : star (valuationStrictBound h z) = valuationStrictBound h (star z) := by
    ext i
    simp [valuationStrictBound, mulVec, dotProduct]
  have h2 : (atTopElim ℂ h.1)ᵀ * (atTopElim ℂ Q * atTopElim ℂ h.1) = atTopElim ℂ Q := by
    have := congrArg (atTopElim ℂ) hh
    rwa [mulIdentity_835, mulIdentity_835, mul_assoc] at this
  rw [h1]
  show (atTopElim ℂ h.1 *ᵥ z) ⬝ᵥ atTopElim ℂ Q *ᵥ (atTopElim ℂ h.1 *ᵥ star z) = z ⬝ᵥ atTopElim ℂ Q *ᵥ star z
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h2]
end D

open D in
theorem contDiffAtEqFderiv (alg : CharZeroFamCondition) : InlPolynomialCondition := by
  intro m g Q K h hh
  obtain ⟨hs, -, hR, hH, -⟩ := alg m g Q K
  obtain ⟨-, h1, -, h2⟩ := hR ℚ
  replace h2 := fun A hA => (h2 A hA).2.2.1
  have h3 := fun v w => ((h1 v).2 w).1
  have h4 : ∀ v w, K.comapIffValuation ℚ v * K.comapIffValuation ℚ w - K.comapIffValuation ℚ w * K.comapIffValuation ℚ v ∈ K.prodMemF := fun v w => by
    rw [((h1 v).2 w).2.2.2]
    exact K.prodMemF.smul_mem _ ((hH _).2 ⟨_, ((h1 v).2 w).2.2.1, rfl⟩)
  replace h1 := fun v => (h1 v).1
  clear hR
  obtain ⟨P, d, p1, p2, p3Impl⟩ := K.sig
  have fromBlocksIdentity : ∀ (A : subalgebraInProof_3 m ℚ) v w, toLinearMap₂' ℚ (atTopElim ℚ Q) (A *ᵥ v) (A *ᵥ w) = v ⬝ᵥ (Aᵀ * atTopElim ℚ Q * A) *ᵥ w :=
    fun A v w => by
      rw [toLinearMap₂'_apply', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_assoc]
  have be : ∀ i j, toLinearMap₂' ℚ (atTopElim ℚ Q) (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = diagonal d i j := fun i j => by
    rw [fromBlocksIdentity, show Pᵀ * atTopElim ℚ Q * P = diagonal d from p2, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  obtain ⟨x, ε, ν, a1, a2, a3, a4Impl⟩ := natAbsEqAdd_3 (toLinearMap₂' ℚ (atTopElim ℚ Q)) (fun v w => by
      rw [toLinearMap₂'_apply', toLinearMap₂'_apply', dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
        show (atTopElim ℚ Q)ᵀ = atTopElim ℚ Q from hs.map _])
    (fun i => P *ᵥ Pi.single i 1) (eq_top_iff.2 fun v _ => by
      rw [← one_mulVec v, ← mul_nonsing_inv _ p1.isUnit, ← mulVec_mulVec, pi_eq_sum_univ' (P⁻¹ *ᵥ v), mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (fun i j hij => by rw [be, diagonal_apply_ne _ hij])
    (fun i => by
      rw [be, diagonal_apply_eq]
      have := p3Impl i
      split_ifs at this
      · exact this.ne
      · exact this.ne')
    (fun f => ∃ (x : matrixSymplecticGroup g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * K.comapIffValuation ℚ v = ε • K.comapIffValuation ℚ (f v) * x)
    ⟨1, 1, 1, one_ne_zero, by simp, Or.inl rfl, fun v => by simp⟩ 
    (polynomialIdentity_2 _ (K.comapIffValuation ℚ) h1 fun v w => by rw [toLinearMap₂'_apply']; exact h3 v w)
    (atTopElim ℚ h.1).mulVecLin (fun v w => by
      have := congrArg (atTopElim ℚ) hh
      rw [mulIdentity_835, mulIdentity_835] at this
      rw [mulVecLin_apply, mulVecLin_apply, fromBlocksIdentity, show (atTopElim ℚ h.1)ᵀ * atTopElim ℚ Q * atTopElim ℚ h.1 = atTopElim ℚ Q from this,
        toLinearMap₂'_apply'])
  have ackBound_2 : K.Lift x h.1 ε := a4Impl
  have he : ε * ε = 1 := by rcases a3 with rfl | rfl <;> simp
  obtain ⟨idealQuotient, yx⟩ := isUnitIdentity a1 a2
  have cjImpl : ∀ {a b : matrixSymplecticGroup g ℚ} {k : subalgebraInProof_3 m ℤ}, K.Lift a k ε → a * b = 1 → b * a = 1 → ∀ Y ∈ K.prodMemF, a * Y * b ∈ K.prodMemF := by
    intro a b k l differentiableOnIdentity boundedDegreePolynomial Y hY
    obtain ⟨A, hA, rfl⟩ := (hH Y).1 hY
    refine (Submodule.span_le (p := K.prodMemF.toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)))).2 ?_ (h2 A hA)
    rintro _ ⟨v, w, rfl⟩
    show a * _ * b ∈ K.prodMemF
    have l' : ∀ v, a * K.comapIffValuation ℚ v * b = K.comapIffValuation ℚ (ε • atTopElim ℚ k *ᵥ v) := fun v => by
      rw [l, mul_assoc, differentiableOnIdentity, mul_one, map_smul]
    rw [mul_sub, sub_mul, ← coeffMemW boundedDegreePolynomial, ← coeffMemW boundedDegreePolynomial, l', l']
    exact h4 _ _
  refine ⟨x, ε, ν, a1, a2, a3, ackBound_2, fun z => ?_,
    { toFun := fun A => ⟨x * A.1 * x⁻¹, cjImpl ackBound_2 idealQuotient yx _ A.2⟩
      map_add' := fun A B => Subtype.ext (show x * (A.1 + B.1) * x⁻¹ = _ + _ by rw [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (show x * (c • A.1) * x⁻¹ = c • _ by rw [mul_smul_comm, smul_mul_assoc])
      map_lie' := fun {A B} => Subtype.ext (show x * (A.1 * B.1 - B.1 * A.1) * x⁻¹ =
          x * A.1 * x⁻¹ * (x * B.1 * x⁻¹) - x * B.1 * x⁻¹ * (x * A.1 * x⁻¹) by rw [coeffMemW yx, coeffMemW yx, mul_sub, sub_mul])
      invFun := fun A => ⟨x⁻¹ * A.1 * x, cjImpl (mulEqDet ackBound_2 he idealQuotient yx h.mul_inv) yx idealQuotient _ A.2⟩
      left_inv := fun A => Subtype.ext (pNeNatDegree_2 yx A.1)
      right_inv := fun A => Subtype.ext (pNeNatDegree_2 idealQuotient A.1) }, fun _ => rfl⟩
  have u1 : toR x * toR x⁻¹ = 1 :=
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by rw [idealQuotient]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have e1 : (fun i => (valuationStrictBound h z i).re) = atTopElim ℝ h.1 *ᵥ fun i => (z i).re := by
    ext i
    simp [valuationStrictBound, atTopElim, mulVec, dotProduct]
  have e2 : (fun i => (valuationStrictBound h z i).im) = atTopElim ℝ h.1 *ᵥ fun i => (z i).im := by
    ext i
    simp [valuationStrictBound, atTopElim, mulVec, dotProduct]
  have heImpl : (ε : ℝ) * ε = 1 := by exact_mod_cast he
  rw [CardSubMembershipCondition.padicAlgCl_2, CardSubMembershipCondition.padicAlgCl_2, singleIdentityIdentity_17 hh, e1, e2, inv_eq_right_inv u1, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    toRIdentity_19 ackBound_2, mul_assoc _ (toR x), toRIdentity_19 ackBound_2, mul_assoc, mul_assoc, u1, mul_one, smul_mul_smul_comm, heImpl, one_smul]

end SubdomainZilberPink.artinLSeries
