import P.PureShimuraVarieties.GaloisActionOnPoints.MapMatrixMapTrace
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory MapTraceIntCastEqIntCastIffDvdSubTheory
variable {D : Dt} {N M : ℕ} {u v : FlipCondition D.n ℤ} {γ β : memPts D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem vEqAlgebraicIndependent (c2 : F.C2Impl) (h : γ ∈ D.subMembership 3) (hy : y ∈ D.X) (e : arithmeticAction γ y = y) : γ = 1 := by
  have b : submoduleInProof_2 (⊥ : CoeffConstantZeroCondition D.n) = ⊥ := le_bot_iff.1 (submoduleIff.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.submoduleSubmodule ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, valueEqZero, zero_mulVec]; rfl, fun x a => by
    rw [show isAdicCompleteIdeal x = 0 from b.le (submoduleMembership a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (cenIff.2 fun x a => by
    rw [show x = 0 from a, valueEqZero, zero_mulVec])).trans (one_mulVec z).symm)).trans idealIdentityEqOne.symm))
def addSubgroupLam (D : Dt) (a : MatrixMvPolynomialCondition D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0
def submoduleInProof_53 {R : Type} [CommRing R] (z : FlipCondition D.n R) : Prop := PureShimura.N.IsUnitCondition D z ∧ ∀ a, addSubgroupLam D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : FlipCondition D.n R}
theorem submoduleInProof_53.mul (a : submoduleInProof_53 z) (b : submoduleInProof_53 z') : submoduleInProof_53 (z * z') := ⟨endMulApply a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem submoduleInProof_53.fderivIdentity (a : submoduleInProof_53 z) : submoduleInProof_53 z⁻¹ := ⟨isUnitNonsingInvDetIsUnit a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem submoduleInProof_338 (el : IsAlgebraicSubDepCondition) (h : γ ∈ D.subMembership 3) : submoduleInProof_53 (isAlgebraicIff R γ.1) :=
  ⟨mapMatrixInProof_5 _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((canonicalHeights D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (zeroLocusGt a) k
    rw [mapMatrixIdentity, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (mapMatrixIdentity (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem subDivisibility_3 : submoduleInProof_53 (isAlgebraicIff (ZMod N) u) ↔ IsUnit (isAlgebraicIff (ZMod N) u) ∧ ∀ a, expSym N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (addSubgroupLam D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, isAlgebraicIff (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [mapMatrixIdentity, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨isUnitInProof_9 h.1, fun a => ⟨subalgebraIffIdeal.2 (by rw [map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, ← mapMatrixIdentity, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (EventuallyMemNhdsWithinIffEqOrNeTheory.mapMatrixIff _ u).2 fun j => subalgebraIffIdeal.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem ratLog (h : γ ∈ D.subMembership 3) (e : isAlgebraicIff (ZMod N) γ.1 = 1) : γ ∈ D.subMembership N :=
  ((canonicalHeights D N).1 γ).2 ⟨(((canonicalHeights D 3).1 γ).1 h).1, subalgebraIffIdeal.2 (e.trans (map_one _).symm)⟩
theorem transitionMapImpl (h : M ∣ N) (e : isAlgebraicIff (ZMod N) u = isAlgebraicIff (ZMod N) v) : isAlgebraicIff (ZMod M) u = isAlgebraicIff (ZMod M) v :=
  subalgebraIffIdeal.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (subalgebraIffIdeal.2 e i j)

theorem existsMemPtsSubMembership (addBound_3 : F.LieSubmoduleCondition) (valuationLePow : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (D : Dt) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → memPts D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.subMembership 3) ∧ ∀ M u v, submoduleInProof_53 (isAlgebraicIff (ZMod (N₁ * M)) u) → submoduleInProof_53 (isAlgebraicIff (ZMod (N₁ * M)) v) → (∀ i, ∃ b : FlipCondition D.n (ZMod (N₁ * M)),
      isAlgebraicIff (ZMod (N₁ * M)) u * isAlgebraicIff (ZMod (N₁ * M)) (γ i).1 = b * isAlgebraicIff (ZMod (N₁ * M)) u ∧
        isAlgebraicIff (ZMod (N₁ * M)) v * isAlgebraicIff (ZMod (N₁ * M)) (γ i).1 = b * isAlgebraicIff (ZMod (N₁ * M)) v) → expSym M u v := by
  obtain ⟨e, he, -⟩ := epImpl D
  obtain ⟨V, t, s, sp⟩ := valuationLePow D 3 three_pos dvd_rfl
  obtain ⟨π, h, coeffIffRange⟩ := inlGtInr addBound_3 epImpl epsilonMulVecMulVec he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (coeffIffRange (Pi.single i 1)))
  choose γ gcdInProof_2 gcdInProof_3 using fun i j => (g i j).2
  obtain ⟨⟨b, b0Impl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have mvPolynomialInProof : (isKillingDistinct D.L ℤ).det ≠ 0 := fun k => detNeZero (R := ℚ) D.mem (by
    rw [show isKillingDistinct D.L ℚ = isAlgebraicIff ℚ (isKillingDistinct D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have inlInr_2 := Int.natAbs_pos.2 (mul_ne_zero mvPolynomialInProof (nonZeroDivisors.ne_zero b0Impl))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, inlInr_2, fun p => gcdInProof_2 _ _, fun M u v hu hvImpl H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : MatrixMvPolynomialCondition D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show isAlgebraicIff ℚ _ = isAlgebraicIff ℚ _
    rw [algebraMapIdentity_2, ha, matrixIdentity_13, map_zsmul, ← matrixIdentity_13, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← gcdInProof_3, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : addSubgroupLam D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : zeroLocusGt (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← singleIdentity_18 (Int.castRingHom ℚ)]
      exact funext fun k => by simp [zeroLocusGt]
    have := (he.2 (isAdicCompleteIdeal (zeroLocusGt (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← matrixIdentity_8, mulVec_mulVec, show matrixInProof_4 (1 - π) = matrixInProof_4 1 - matrixInProof_4 π from map_sub (mvPolynomialInProof_5 ℝ) _ _, matrixEqOne, mul_sub,
      mul_one, h.epImpl, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 inlInr_2.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((isKillingDistinct D.L ℤ).det * b).natAbs * M = N at *
  have w := hvImpl.fderivIdentity.mul hu
  have finsuppStrictBound := mul_nonsing_inv_cancel_left _ (isAlgebraicIff (ZMod N) u) hvImpl.1.1
  have w1Impl : ∀ j, (isAlgebraicIff (ZMod N) v)⁻¹ * isAlgebraicIff (ZMod N) u * isAlgebraicIff (ZMod N) (γ i j).1 = isAlgebraicIff (ZMod N) (γ i j).1 * ((isAlgebraicIff (ZMod N) v)⁻¹ * isAlgebraicIff (ZMod N) u) := fun j =>
    (isUnitInProof_9 hvImpl.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, finsuppStrictBound, ← mul_assoc, c1, c2, mul_assoc, finsuppStrictBound])
  generalize (isAlgebraicIff (ZMod N) v)⁻¹ * isAlgebraicIff (ZMod N) u = x at *
  have w2Impl : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, subIdentity, sub_eq_zero]
    refine (isUnitInProof_9 w.1).mul_right_cancel ?_
    rw [← w.1.2, ← algebraMapIdentity_2, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, w1Impl, mul_one, one_mul]
  have submoduleExpSym : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← singleIdentity_18 (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have submoduleInProof_20 := congrArg (fun t => (isAlgebraicIff (ZMod N) v *ᵥ (isKillingDistinct D.L (ZMod N)).adjugate *ᵥ t) l)
    (show isKillingDistinct D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), traceIdentity, ← submoduleExpSym, w2Impl, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at submoduleInProof_20
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, finsuppStrictBound,
    mul_one, ← map_sub, mulVec_single_one, show isKillingDistinct D.L (ZMod N) = isAlgebraicIff (ZMod N) (isKillingDistinct D.L ℤ) from rfl, ← RingHom.map_det] at submoduleInProof_20
  simpa [mul_assoc] using submoduleInProof_20

theorem monicEqAlgebraMap (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory
