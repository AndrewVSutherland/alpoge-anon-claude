import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights
import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.MixedShimuraVarieties.AlgebraicSpecialization.SubringIdentity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelOptimalBounds (E ContainsSpecialLinearImpl Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def matrixInProof_328 (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem IBImpl.totalDegreeEqTrace [Fintype n] {A : Matrix n n ℚ} (h : IBImpl X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem orthogonalInProof [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : SubmoduleSpanCondition U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, IBImpl X x → SmoothHypersurfacesImpl Y (β x)) : MvPolynomialTotalDegreeCondition_2 (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | IBImpl X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem toSubmoduleCard_2 {Y : ℕ} {t : matrixSymplecticGroup g ℚ} (h : IBImpl Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    MvPolynomialTotalDegreeCondition_2 𝔷.toSubmodule (Fintype.card (idealMvPowerSeries_2 g) * (1 * Y) + Fintype.card (idealMvPowerSeries_2 g) * (Y * 1)) :=
  ⟨Set.range fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact iffMatrixMono.2 fun a b => iffMatrixMono.1 (((singleInProof_9 a b).mul h).intermediateFieldGt (h.mul (singleInProof_9 a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem valuationBoundToSubmodule (m1 : SubringSubalgebraCondition) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, LowLieCondition A) (hw : submatrixIdentity_2 g r ∈ 𝔮) {X : ℕ}
    (h : SubmoduleSpanCondition 𝔮.toSubmodule X) : SubmoduleSpanCondition (valuationBound_7 𝔮).toSubmodule X ∧ SubmoduleSpanCondition (valuationEqOne_3 𝔮) X ∧ SubmoduleSpanCondition (subInProof_7 𝔮) X := by
  have e0 : ∀ c a v S, matrixInProof_328 (fun i => e3Impl g r (.inl i)) (fun i => e3Impl g r (.inl i)) (analyticAtIdentity c a v S) = a :=
    fun c a v S => by ext i j; change analyticAtIdentity c a v S (e3Impl g r _) (e3Impl g r _) = _; rw [analyticAtIdentity, fromBlocksIdentity_4]; rfl
  have e1 : ∀ c a v S, matrixInProof_328 (fun i => e3Impl g r (.inl i)) (fun i => e3Impl g r (.inr (.inr i))) (analyticAtIdentity c a v S) = v :=
    fun c a v S => by ext i j; change analyticAtIdentity c a v S (e3Impl g r _) (e3Impl g r _) = _; rw [analyticAtIdentity, fromBlocksIdentity_4]; rfl
  have e2 : ∀ c a v S, matrixInProof_328 (fun i => e3Impl g r (.inr (.inl i))) (fun i => e3Impl g r (.inr (.inr i))) (analyticAtIdentity c a v S) = S :=
    fun c a v S => by ext i j; change analyticAtIdentity c a v S (e3Impl g r _) (e3Impl g r _) = _; rw [analyticAtIdentity, fromBlocksIdentity_4]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ valuationBound_7 𝔮, ∃ v ∈ valuationEqOne_3 𝔮, ∃ S ∈ subInProof_7 𝔮, A = analyticAtIdentity c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (aevalIff_7 m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := submoduleIdentity m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (valuationBoundIff_2 m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change subringSubalgebra_2 ℚ m1 (0, a, 0, 0) = subringSubalgebra_2 ℚ m1 (c, a, 0, 0) - c • subringSubalgebra_2 ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((valuationBoundIff_2 m1 hp).1 ha)
    refine ⟨?_, IBImpl.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((iffSubmoduleSpanLe_2 m1).1 ha)
    refine ⟨?_, IBImpl.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((iffSubmoduleSpanLe m1).1 ha)
    refine ⟨?_, IBImpl.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def SubmoduleSubmoduleToRCondition (𝔫 : Lie g) (t : matrixSymplecticGroup g ℚ) : Prop := ∀ τ, SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ → ∃ τ' ∈ SiegelModularVarieties.submoduleSubmodule 𝔫 τ, ofRealIdentity τ' * toR t = toR t * ofRealIdentity τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → ofRealIdentity τ' * toR A = toR A * ofRealIdentity τ'
theorem existsValuationSubringLie_3 (addBound_3 : LieSubmoduleCondition) (t1 : MumfordTateBounds.LieCastCondition) (g R : ℕ) (d1 : Fintype.card (idealMvPowerSeries_2 g) ≤ R) (d2 : Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ≤ R) :
    ∃ f, valuationSubringInProof 18 R f ∧ ∀ (𝔫 : Lie g) X, SubmoduleSpanCondition 𝔫.toSubmodule X → ∃ t ∈ 𝔫, IBImpl (f X) t ∧ SubmoduleSubmoduleToRCondition 𝔫 t := by
  have k := valuationSubringCardFactorial R (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  have n := valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((valuationSubringInProof.const R 1).mul (valuationSubringInProof.idImpl R))))).add
    (valuationSubringInProof.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (matrixSymplecticGroup g ℚ) := (LinearMap.mul ℚ (matrixSymplecticGroup g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := cardFactorial_7 (orthogonalInProof h β fun x hx => iffMatrixMono.2 fun i j => ((singleInProof_9 i j).mul hx).totalDegreeEqTrace)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize cardFactorial (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (Fintype.card (idealMvPowerSeries_2 g) * _) = Y at s1 ⊢
  have s2 : SubmoduleSpanCondition (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, IBImpl.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      matrixOneApply.mono (Nat.le_add_left 1 Y)⟩))
  have s3Impl := cardFactorial_7 ((cardFactorial_8 h).degreeOfLeN (cardFactorial_8 s2))
  generalize cardFactorial (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (cardFactorial (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) X + _) = Z at s3Impl ⊢
  have jjImpl : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := aevalIdentityIdentity_22 ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), IBImpl Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, x2Impl⟩, ⟨B, b, rfl⟩, powBoundInProof_2⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 x2Impl
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact powBoundInProof_2 (by rwa [← e, zero_smul, add_zero]))
    have e1 : derivationInProof ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [derivationInProof, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, jjImpl, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have h6Impl : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → ofRealIdentity τ' * toR A = toR A * ofRealIdentity τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, h6Impl _ x1 rfl, h6Impl⟩
  · refine ⟨0, zero_mem _, matrixInProof_295, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (addBound_3 g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : derivationInProof t ∈ W := (s3Impl.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [jjImpl, neg_sub, sub_add_cancel]⟩⟩
    have z : derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', h6Impl, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • derivationInProof (J (Fin g) ℤ)) (derivationInProof t) ▸ W.add_mem h4 h5))
    have h8Impl : ∀ A ∈ 𝔫, A * 0 = 0 * A → ofRealIdentity τ' * toR A = toR A * ofRealIdentity τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', h6Impl, h8Impl _ (zero_mem _) rfl, h8Impl⟩
theorem valuationBoundIff_6 (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (m1 : SubringSubalgebraCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) {𝔮 𝔟 : Lie (g + r)}
    {T : Pt (g + r)} (hA : IntegralIdentityLogCondition 𝔮 T) (hw : submatrixIdentity_2 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : matrixSymplecticGroup g ℚ} (ht : SubmoduleSubmoduleToRCondition (valuationBound_7 𝔟) t) (L : Sub r) (hL : L = subInProof_7 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      ConstVarSaturationData (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L ∧
      LieSubNormalizerClsData 𝔮 𝔟 (mk true (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L) (L ⊓ subInProof_7 𝔟) := by
  have natDegreeEqEval := hA.2.1
  have pb : ∀ A ∈ 𝔟, LowLieCondition A := fun A h => natDegreeEqEval A (h1 h)
  obtain ⟨logBound_4, -, eq, -⟩ := (lieInProof_5 g r T hA.1).2.2.1 𝔮 natDegreeEqEval (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, IntegralIdentityLogCondition 𝔮 T → SubSubmoduleCondition 𝔟 T := fun T h =>
    (((sizeInProof g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((sizeInProof g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, IntegralIdentityLogCondition 𝔮 T → (SiegelModularVarieties.SubSubmoduleCondition (valuationBound_7 𝔟) (rankLeMinpoly T) ∧ ∀ b ∈ valuationEqOne_3 𝔟, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 b ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 𝔟)) ∧ _ := fun T h =>
    have a := (lieInProof_5 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((lieInProof_5 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := isComplSubringIdentity l1 hA.1.2 (gb T hA).1.2
  have aMemIntermediateField_2 : valuationBound_7 𝔟 ≤ valuationBound_7 𝔮 := fun _ h => (valuationBoundIff_2 m1 natDegreeEqEval).2 (h1 ((valuationBoundIff_2 m1 pb).1 h))
  have le1Impl : valuationEqOne_3 𝔟 ≤ valuationEqOne_3 𝔮 := fun _ h => (iffSubmoduleSpanLe_2 m1).2 (h1 ((iffSubmoduleSpanLe_2 m1).1 h))
  have le2Impl : subInProof_7 𝔟 ≤ subInProof_7 𝔮 := fun _ h => (iffSubmoduleSpanLe m1).2 (h1 ((iffSubmoduleSpanLe m1).1 h))
  have L2 := hL.le
  have SubmoduleFinrankCondition : subInProof_7 𝔮 ≤ L ⊔ subInProof_7 𝔟 := hL.ge.trans le_sup_left
  have ModelSequenceOfBlowupsCondition := fun x hx y hy => hL.ge (logBound_4.2.2.2 x hx y hy)
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (logLeMul g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at z1Impl z2Impl
  have tr : ConstVarSaturationData (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L := ⟨fun a h => logBound_4.1 a h.1, fun S h => logBound_4.2.1 S (L2 h),
    fun a ha v hvImpl => ⟨logBound_4.2.2.1 a ha.1 v hvImpl.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((valuationBoundIff_2 m1 natDegreeEqEval).1 ha.1)) _ ((iffSubmoduleSpanLe_2 m1).1 hx)
      rw [mulEqAdd_4 _ _ _ _ _ _ m1 (logBound_4.1 a ha.1) filterUpwardsEventuallyGeAtTopGt] at h4
      have h5 := (submoduleIdentity m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (subringIdentityIdentity_19 (logBound_4.1 a ha.1) x v).trans (neg_eq_zero.2 (hvImpl.2 _ h5))⟩, fun x hx y hy => ModelSequenceOfBlowupsCondition x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, hvImpl, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ logBound_4).1 A).2 ⟨c, hc, a, ha.1, v, hvImpl.1, S, L2 hS, e⟩)
  have hw' := normalizerMembership m1 tr true
  have sumBound := fun T h => ((lieInProof_5 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, z1Impl, tr, ?_⟩
  generalize mk true (valuationBound_7 𝔮 ⊓ 𝔷) (valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟)) L = lieInProof_139 at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(iffSubmoduleSpanLe m1).1 (e2.ge hS.1), (iffSubmoduleSpanLe m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((lieInProof_5 g r T h.1).2.1 _ _ _ logBound_4).1.1 (eq ▸ h :)
  obtain ⟨τ', b1Impl, b2Impl, b3Impl⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (submoduleMatrixBound_4 ℝ (A := valuationEqOne_3 𝔟) (B := valuationEqOne_3 𝔮 ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ le1Impl, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, mvPolynomialSubring⟩ := Submodule.mem_sup.1 (submoduleMatrixBound_4 ℂ SubmoduleFinrankCondition a2)
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (maxLeMaxRightMap g r).2.1 τ' b1Impl.1 v' s' (isSymmInProof_3 ℂ tr.2.1 _ hs')
  have d1 : IntegralIdentityLogCondition lieInProof_139 (mvPolynomialEqAeval τ' v' s') := sumBound _ c1 (by
    rw [c2, c3Impl, ofNatCond]
    refine ⟨⟨b1Impl.1, tr.1, ?_⟩, hv', hs'⟩
    have := (logLeMul g).1 {valuationBound_7 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (ofRealIdentity τ') (ofRealIdentity (rankLeMinpoly T)) ▸ (submoduleInProof_2 (valuationBound_7 𝔮)).add_mem (submoduleMatrixBound_2 ℝ (A := (valuationBound_7 𝔟).toSubmodule) aMemIntermediateField_2 b1Impl.2)
      a0.2.2, (z2Impl _).2 b2Impl⟩)
  have d2 : mvPolynomialEqAeval τ' v' s' ∈ submoduleSubmodule 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ b1Impl, ?_, ?_⟩
    · rw [c3Impl, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [ofNatCond, ← mvPolynomialSubring, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((modelInProof_5 g r _ _ (((sizeInProof g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((modelInProof_5 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have mulLePow := (((lieInProof_5 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(lieInProof_139.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : valuationEqOne_3 (lieInProof_139 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v hvImpl => cp.disjoint.le_bot
    ⟨(iffSubmoduleSpanLe_2 m1).2 ((iffSubmoduleSpanLe_2 m1).1 hvImpl).2, (e1.le ((iffSubmoduleSpanLe_2 m1).2 ((iffSubmoduleSpanLe_2 m1).1 hvImpl).1)).2⟩
  have f2 : subInProof_7 (lieInProof_139 ⊓ 𝔟) = L ⊓ subInProof_7 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, iffSubmoduleSpanLe m1, iffSubmoduleSpanLe m1, iffSubmoduleSpanLe m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, minpolyIdentityEqZero_2 l1 b1Impl.1 fun A hA => by
    have := (valuationBoundIff_2 m1 d3.2.1).1 hA
    exact b3Impl A ((valuationBoundIff_2 m1 pb).2 this.2) ((z1Impl A).1 (e0.le ((valuationBoundIff_2 m1 d1.2.1).2 this.1)).2)] at mulLePow
  exact ⟨_, d2, d1, by omega⟩
theorem pqMvPolynomial (l2Impl : TendstoFilterCondition) (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) {α : matrixSymplecticGroup (g + r) ℚ} (natDegreeEqEval : mapMatrixIdentity_2 α) {𝔮 𝔟 𝔨 subgroupSubmoduleSubmodule idealSheafData_10 modelLie : Lie (g + r)}
    {𝔲 : Sub r} (isAdicCompleteIdeal : numberFieldHeight α 𝔮 subgroupSubmoduleSubmodule) (cbImpl : numberFieldHeight α 𝔟 idealSheafData_10) (matrixInProof_23 : numberFieldHeight α 𝔨 modelLie) (s : LieSubNormalizerClsData subgroupSubmoduleSubmodule idealSheafData_10 modelLie 𝔲) : LieSubNormalizerClsData 𝔮 𝔟 𝔨 𝔲 := by
  have hu := isUnitDet_6 natDegreeEqEval
  obtain ⟨pq', isUnitComap, -, h6Impl⟩ := modelInProof_3 g r _ natDegreeEqEval
  obtain ⟨⟨mvPolynomialInProof, k1Impl, k2Impl, k3⟩, k4⟩ := s
  have ci : numberFieldHeight α (𝔨 ⊓ 𝔟) (modelLie ⊓ idealSheafData_10) := fun A => and_congr (matrixInProof_23 A) (cbImpl A)
  refine ⟨⟨(iffDerivationMatrix hu cbImpl isAdicCompleteIdeal).2 mvPolynomialInProof, (iffDerivationMatrix hu isAdicCompleteIdeal (normalizerInProof_2 hu cbImpl)).2 k1Impl, (iffDerivationMatrix hu matrixInProof_23 isAdicCompleteIdeal).2 k2Impl, (iffDerivationMatrix hu (isUnitComap 𝔲) ci).2 k3⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := k4 _ (((h6Impl _ _ isAdicCompleteIdeal).2.2 T h.1).2.1 h)
  rw [← ((h6Impl _ _ cbImpl).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have a4Impl := (((modelInProof_3 g r _ pq').2.2.2 _ _ (derivationInProof_5 hu matrixInProof_23)).2.2 _ a2.1).2.1 a2
  have ackBound_2 := tIdentity_7 l2Impl modelInProof modelInProof_3 pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at ackBound_2
  exact ⟨T', a1, ackBound_2 ▸ a4Impl, ((h6Impl _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem huFactorialBound (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (t1 : MumfordTateBounds.LieCastCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (fractionRingAlgebraMap : EffectiveLieBounds.submoduleInProof_154) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (mu : MixedSiegelBounds.ValuationConditionSubCondition_2) :
    MixedSiegelBounds.SubringSubCondition_6 := by
  intro g M lv r R₀ finiteTypeEqSpec 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := finiteTypeEqSpec.factorialBound lv
  obtain ⟨c, c1, c0, c2⟩ := fractionRingAlgebraMap g R₀ hB hg
  obtain ⟨e, heImpl, he⟩ := existsSubalgebraValuationIdentity l1 l2Impl addBound_3 s1 s3Impl m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 g r c0 _ (hB.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg) (SiegelOptimalBounds.cardLeMinpoly 1 hr) c1
    (E 10 R₀) (SiegelOptimalBounds.addIdentity_3 9 1 R₀).le
  have hd : subalgebraInProof_5 g r (E 10 R₀) := subalgebraInProof_51 hB hg hr (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (SiegelOptimalBounds.cardLeMinpoly 10 hr)
  have mvPolynomialBound_3 : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.subInProof_2 (SiegelOptimalBounds.rBound 10 R₀)).add Le.ackBound).pow heImpl
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := SiegelOptimalBounds.polynomialIdentity_2 hB
  generalize E 10 R₀ = R at hd d0 mvPolynomialBound_3 fin
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (sizeInProof g r).2.1
  obtain ⟨f, pf, hf⟩ := existsValuationSubringLie m1 prodEqMul g r R d1
  obtain ⟨fn, existsIsUnitFactorial_2, hn⟩ := existsValuationSubringLieSubalgebra (idealMvPowerSeries_2 (g + r)) R valuationIdentity_8 valueEqZero_18
  obtain ⟨singleMembership, pi, hi⟩ := existsValuationSubring_2 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨subringInProof_8, primrecGtEncode, hz⟩ := existsValuationSubringLie_3 addBound_3 t1 g R d1 d2
  have n := valuationSubringInProof.const R (Fintype.card (idealMvPowerSeries_2 g))
  have o := valuationSubringInProof.const R 1
  have BinaryPolynomialImpl := pi.comp (existsIsUnitFactorial_2.comp pf)
  have subIff := (valuationSubringCardFactorial R (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)).comp (((valuationSubringCardFactorial R (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)).comp BinaryPolynomialImpl).add
    ((n.mul (o.mul primrecGtEncode)).add (n.mul (primrecGtEncode.mul o))))
  have ModelSpecCondition := (valuationSubringCardFactorial R (idealMvPowerSeries_2 g × Fin r)).comp (((valuationSubringCardFactorial R (idealMvPowerSeries_2 g × Fin r)).comp BinaryPolynomialImpl).add
    ((valuationSubringInProof.const R (Fintype.card (Fin r))).mul (n.mul ((valuationSubringInProof.idImpl R).mul (n.mul (o.mul o))))))
  have toNNRealInProof_4 := fin ((valuationSubringInProof.mono (j := 57) (pf.comp ((((valuationSubringInProof.idImpl R).add BinaryPolynomialImpl).add subIff).add ModelSpecCondition))).val mvPolynomialBound_3).mono
  replace mvPolynomialBound_3 := fin mvPolynomialBound_3.mono
  obtain ⟨γ, hγ, hT⟩ := (maxLeMaxRightMap g r).2.2.2.2.2.2 c c2 T hN.1
  have hQDistinct := ((prodEqMul g r).2.2.1 γ hγ).1
  obtain ⟨hHQDistinct, cn⟩ := existsExistsDerivationIsUnitNonsing (isUnitDet_6 hQDistinct) 𝔫
  have liftExistsNatGe := (modelInProof_3 g r _ hQDistinct).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, q1Impl, hs, hvImpl, hs', cjImpl, hw, -, s0, s1, s2⟩ := he hHQDistinct _ R₀ hT
    (by rw [(l2Impl _).1]; exact (liftExistsNatGe.2.2 T hN.1).1 hN) (liftExistsNatGe.1 γ rfl _ hS)
  have lieLeNorm : IBImpl ((R₀ + 2) ^ e) (aevalIdentity_14 ℚ v) := ⟨v, by exact_mod_cast hvImpl, rfl⟩
  have is : IBImpl ((R₀ + 2) ^ e) (aevalIdentity_14 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at toNNRealInProof_4
  generalize (R₀ + 2) ^ e = X at q1Impl s0 s1 s2 lieLeNorm is mvPolynomialBound_3 toNNRealInProof_4
  obtain ⟨α, pa, cjImpl, key⟩ : ∃ α, mapMatrixIdentity_2 α ∧ numberFieldHeight α 𝔨 hHQDistinct ∧ ∀ ε 𝔥 B L (lieInProof_138 : Lie (g + r)) Y, ConstVarSaturationData 𝔥 B L → X ≤ Y →
      numberFieldHeight α (mk ε 𝔥 B L) lieInProof_138 → SubmoduleSpanCondition 𝔥.toSubmodule Y → SubmoduleSpanCondition B Y → SubmoduleSpanCondition L Y → SubmoduleSpanCondition lieInProof_138.toSubmodule (f Y) :=
    ⟨_, mulMembership_2 prodEqMul (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), cjImpl, fun ε 𝔥 B L lieInProof_138 Y t y1Impl =>
      hf ε 𝔥 B L lieInProof_138 q Y _ _ t q0 (q1Impl.trans y1Impl) (lieLeNorm.mono y1Impl) (is.mono y1Impl) (hs.map _)⟩
  have arithmeticActionDistBound := isUnitDet_6 pa
  have pa' := (modelInProof_3 g r _ pa).1
  have pb : mapMatrixIdentity_2 (α⁻¹ * derivationInProof γ.1) := ⟨mul_mem pa'.1 hQDistinct.1, fun j => by rw [← mulVec_mulVec, hQDistinct.2, pa'.2]⟩
  have matrixInProof_23 := aInProof_3 cn (derivationInProof_5 arithmeticActionDistBound cjImpl)
  have hu := isUnitDet_6 pb
  obtain ⟨pb', dvdRflAlg, -, h6Impl⟩ := modelInProof_3 g r _ pb
  have n1 := ((h6Impl _ _ matrixInProof_23).2.2 T hN.1).1 hN
  have ackBound_2 := tIdentity_7 l2Impl modelInProof modelInProof_3 pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at ackBound_2
  have back := fun 𝔩 lieInProof_138 (c : numberFieldHeight (α⁻¹ * derivationInProof γ.1) 𝔩 lieInProof_138) => ((modelInProof_3 g r _ pb').2.2.2 _ _ (derivationInProof_5 hu c)).2.2 _ n1.1
  rw [ackBound_2] at back
  generalize castToBlocks (α⁻¹ * derivationInProof γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := lieInProof_5 g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨n2Impl, w1Impl, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have wbImpl := normalizerMembership m1 u1 false
  have w2Impl := ((a3 _ n2Impl.2.1 wbImpl).2.2.2 n2Impl).2.1
  rw [e0, e1, e2, ← w1Impl] at w2Impl
  have constantCoeffEqAdd := hf false _ _ _ (mk false (valuationBound_7 𝔨) (valuationEqOne_3 𝔨) (subInProof_7 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le q1Impl) matrixInProof_295 matrixInProof_295 isSymm_zero (by
    rw [smul_zero, smul_zero, ((prodEqMul g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → ConstVarSaturationData 𝔥 B L → numberFieldHeight (α⁻¹ * derivationInProof γ.1) 𝔩 (mk ε 𝔥 B L) →
      SubmoduleSpanCondition 𝔥.toSubmodule Y → SubmoduleSpanCondition B Y → SubmoduleSpanCondition L Y → ∃ lieInProof_138, numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138 ∧ SubmoduleSpanCondition lieInProof_138.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y y1Impl y2 t c a b d => by
      obtain ⟨lieInProof_138, c'⟩ := existsExistsDerivationIsUnitNonsing arithmeticActionDistBound (mk ε 𝔥 B L)
      have := aInProof_3 c c'
      rw [mul_nonsing_inv_cancel_left _ _ arithmeticActionDistBound] at this
      exact ⟨lieInProof_138, this, wordInProof (key ε _ _ _ lieInProof_138 Y t y1Impl c' a b d) (SiegelOptimalBounds.up y2)⟩
  obtain ⟨𝔟, cbImpl⟩ := existsDerivation hu (mk false (valuationBound_7 𝔨) (valuationEqOne_3 𝔨) (subInProof_7 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) toNNRealInProof_4 u1 cbImpl (wordInProof s0 (by omega)) (wordInProof s1 (by omega)) (wordInProof s2 (by omega))
  have ub : detNeAlgebraMap g 𝔲 ≤ 𝔟 := (iffDerivationMatrix hu (dvdRflAlg 𝔲) cbImpl).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (iffSubmoduleSpanLe m1).2 ((iffDerivationMatrix hu (dvdRflAlg 𝔲) matrixInProof_23).1 hu' hA), rfl⟩
  have subIsSymm := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 subIsSymm
  generalize mk false (valuationBound_7 𝔨) (valuationEqOne_3 𝔨) (subInProof_7 𝔨) = valuationBound_152 at n2Impl wbImpl w2Impl constantCoeffEqAdd cbImpl s0 s1 s2 subIsSymm
  have am := (sizeInProof g r).2.2 _ n1.1
  have natDegreeEqEval : ∀ A ∈ valuationBound_152.normalizer ⊓ 𝔭, LowLieCondition A := fun A h => (hp1 A).1 h.2
  have aMembership : IntegralIdentityLogCondition (valuationBound_152.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, natDegreeEqEval, integralBoundBound_2 (le_inf ((am.2.2.2.1 _ n2Impl.2.1).1 n2Impl)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have mvPolynomialEqEval_3 : submatrixIdentity_2 g r ∈ valuationBound_152.normalizer ⊓ 𝔭 := ⟨wbImpl, (hp1 _).2 ((aevalIff_7 m1).2 ⟨1, 0, 0, 0, filterUpwardsEventuallyGeAtTopGt, isSymm_zero, rfl⟩)⟩
  have lb : valuationBound_152 ≤ valuationBound_152.normalizer ⊓ 𝔭 := le_inf valuationBound_152.le_normalizer fun A h => (hp1 A).2 (n2Impl.2.1 A h)
  have lq : valuationBound_152.normalizer ⊓ 𝔭 ≤ valuationBound_152.normalizer := inf_le_left
  obtain ⟨tendstoGtAtTop, r1, r2⟩ := valuationBoundToSubmodule m1 natDegreeEqEval mvPolynomialEqEval_3 (hi _ _ (hn _ _ constantCoeffEqAdd))
  generalize valuationBound_152.normalizer ⊓ 𝔭 = normalizerAMembership at natDegreeEqEval aMembership mvPolynomialEqEval_3 lb lq tendstoGtAtTop r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, z1Impl, tr, sl⟩ := valuationBoundIff_6 l1 logLeMul m1 maxLeMaxRightMap sizeInProof lieInProof_5 modelInProof_5 aMembership mvPolynomialEqEval_3 lb lq ht _ rfl
  rw [show subInProof_7 normalizerAMembership ⊓ subInProof_7 valuationBound_152 = subInProof_7 valuationBound_152 from inf_eq_right.2 fun _ h => (iffSubmoduleSpanLe m1).2 (lb ((iffSubmoduleSpanLe m1).1 h))] at sl
  obtain ⟨logBound_4, -, eq, -⟩ := a3 normalizerAMembership natDegreeEqEval (normalizerAMembership.le_normalizer mvPolynomialEqEval_3)
  obtain ⟨𝔮, isAdicCompleteIdeal⟩ := existsDerivation hu normalizerAMembership
  obtain ⟨lieInProof_139, hComputableGt_7⟩ := existsDerivation hu (mk true (valuationBound_7 normalizerAMembership ⊓ 𝔷) (valuationEqOne_3 normalizerAMembership ⊓ (subringIdentity g r ℚ).orthogonal (valuationEqOne_3 valuationBound_152)) (subInProof_7 normalizerAMembership))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (idealIdentity g M lv).good r _ _ (hB.E 11) (SiegelOptimalBounds.cardLeMinpoly 11 hg) (SiegelOptimalBounds.cardLeMinpoly 11 hr) (SiegelOptimalBounds.cardLeMinpoly 11 hM) subIsSymm
    (wordInProof s2 mvPolynomialBound_3)
  rw [SiegelOptimalBounds.addIdentity_3] at D1 D2
  refine ⟨𝔮, 𝔟, lieInProof_139, _, D, γ, (back _ _ isAdicCompleteIdeal).2.1 aMembership, ub, by rw [← (back _ _ cbImpl).2.2.1, w2Impl, (back _ _ matrixInProof_23).2.2.1],
    pqMvPolynomial l2Impl modelInProof modelInProof_3 pb isAdicCompleteIdeal cbImpl hComputableGt_7 sl, ⟨⟨SiegelOptimalBounds.cardLeMinpoly 20 finiteTypeEqSpec.1, SiegelOptimalBounds.cardLeMinpoly 20 finiteTypeEqSpec.2⟩, SiegelOptimalBounds.up D1, fun i => SiegelOptimalBounds.up (D2 i),
      wordInProof s2 (SiegelOptimalBounds.up mvPolynomialBound_3)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) toNNRealInProof_4 logBound_4 (eq mvPolynomialEqEval_3 ▸ isAdicCompleteIdeal :) (wordInProof tendstoGtAtTop (by omega)) (wordInProof r1 (by omega))
      (wordInProof r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) toNNRealInProof_4 tr hComputableGt_7 (wordInProof (cardFactorial_7 ((cardFactorial_8 tendstoGtAtTop).degreeOfLeN (toSubmoduleCard_2 it z1Impl)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (wordInProof (cardFactorial_7 ((cardFactorial_8 r1).degreeOfLeN (orthogonalInProof s1 (subringIdentity g r ℚ) fun x hx => iffMatrixMono.2 fun i j =>
        (hx.algebraicIndependentEqZero.mul (matrixOneApply.mul (singleInProof_9 i j))).totalDegreeEqTrace))) (Nat.le_add_left _ _)) (wordInProof r2 (by omega))
end OptimalSubvarieties.PolynomialBounds
