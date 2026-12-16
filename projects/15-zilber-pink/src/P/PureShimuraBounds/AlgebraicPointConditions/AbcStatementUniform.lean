import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition
import P.SiegelModularVarieties.UniformOptimalBounds.SubgroupRingAut
import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.SiegelModularVarieties.UniformOptimalBounds.Hrest
import P.SiegelModularVarieties.UniformOptimalBounds.ClosedCondition
import P.SiegelModularVarieties.UniformOptimalBounds.PowBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelOptimalBounds.SubmoduleCondition_4.K (subgroupRingAut)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial UniformlyEncardCondition)
variable {D : Dt} {M : ℕ} {Γ : Subgroup (memPts D.n)}

theorem dimLeW (f : subgroupRingAut) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : SiegelModularVarieties.F.ModelInProof X θ 𝒯) (h : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (SiegelOptimalBounds.naturalInProof_48.wSubsetX h.1 hτ))
  rw [(f.coeffX_2 A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.submoduleMatrix_25 κ _ (((f.coeffX_3 A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← SiegelOptimalBounds.TorCondition.mvPolynomialIdentity_21 p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem idealEqLog (lv : PureShimura.F.CanonicalHeightsImpl) : ∀ γ ∈ D.subMembership 1, ∀ s ∈ D.subMembership M, γ * s * γ⁻¹ ∈ D.subMembership M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨subgroupEquiv_2 lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem evalEqFderiv (lv : PureShimura.F.CanonicalHeightsImpl) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (M0 : 0 < M) {𝓕} (n : SiegelModularVarieties.F.EmptyClosedUnionDimData D.X 𝓕)
    (cl : ∀ W, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W ↔ SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc (D.subMembership M) W = W) (l : D.subMembership M ≤ Γ) (a : Γ ≤ D.subMembership 1) :
    UniformlyEncardCondition (fun γ : Γ => arithmeticAction γ.1) ((D.subMembership M).subgroupOf Γ) D.X 𝓕 (coeffEqSign D Γ) :=
  ⟨fun x u => ⟨TorCondition.arithmeticActionEqEval x, fun γ _ => ⟨arithmeticActionMembership lv (a γ.2) u, fun _ _ => TorCondition.arithmeticActionIdentity _ _ x⟩⟩,
    ⟨fun z => ((ixImpl D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := closedIffMvPolynomial.1 ((cl W).1 h).1
      refine (cl _).2 ⟨closedIffMvPolynomial.2 ⟨Set.forall_mem_image.2 fun x u => arithmeticActionMembership lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (subgroupIdentity_2 (idealEqLog lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, b1Impl, b2Impl, b3Impl⟩ := h2 _ (arithmeticActionMembership lv (a γ⁻¹.2) u) fun v => n ⟨_, v, arithmeticActionIdentity_2 γ.1⁻¹ x⟩
      exact ⟨_, arithmeticActionMemMinpolyIdentity ho (subgroupEquiv_2 lv (a γ⁻¹.2)) b1Impl, b2Impl, Set.forall_mem_image.2 fun y v =>
        (congrArg f (arithmeticActionIdentity_2 γ.1 y)).trans (b3Impl y v)⟩,
    fun W h s u => inrBoundIdentity.1 ((cl W).1 h).2 s.1 u, fun W => ((psImpl D Γ a).2.1 W).trans (by
      rw [topIdentity_2]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (inrBoundIdentity.2 fun γ u => inrBoundIdentity.1 e γ (l u)))).symm)⟩
theorem morGtBound (lv : PureShimura.F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (l : D.subMembership M ≤ Γ) {PP c} {b ω : ℝ} (re : SubMembershipArithmeticAction_5 D M PP c) (leCiSupBddAboveRangeLe : ∀ P ∈ PP, FlipConditionCondition D P c b)
    {S N} (h : SubMembershipArithmeticAction_9 D M S N) (o : b * N ^ 2 ≤ ω) : ComplexityAtMost D.L D.y₀ Γ ω (fixedFieldMemIcc Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction (subgroupEquiv_2 lv g) (TorCondition.submoduleSpanInduction a)
  obtain ⟨v, v1, v2⟩ := leCiSupBddAboveRangeLe P hP _ _ N r n (TorCondition.mulVecLinInProof (subgroupEquiv_2 lv g) d)
  rw [← (submoduleSubmoduleIdentity ⟨n.1, n.2.1, TorCondition.arithmeticActionMemSubmodule a.2.2⟩).2] at e
  generalize U.map (algebraMapIffMul γ).mulVecLin = U' at n e v2
  have s : ∀ j, zeroLocusGt (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [zeroLocusGt, Pi.single_apply]
  have : Submodule.span ℚ (zeroLocusGt '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (zeroLocusGt '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • zeroLocusGt (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (zeroLocusGt '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (TorCondition.wEqZero n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • zeroLocusGt (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (equivMulRight l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (fixedFieldMemIcc Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (TorCondition.arithmeticActionIdentity _ _ _).symm⟩
open IntermediateField in
theorem imageTopUnique {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', FinitelyGeneratedOfDegree d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem renameInProof_4 {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : SubfieldWittVectorCondition K δ P) (c : ι → κ) : SubfieldWittVectorCondition K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open SiegelOptimalBounds.submoduleTrace SiegelOptimalBounds.naturalInProof_48 SiegelOptimalBounds.SubmoduleCondition_4.K in
theorem fieldIdentity (f : subgroupRingAut) (lv : PureShimura.F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (subringInProof_18 : CharZeroFamCondition_2) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (fr : MatrixIsHomogeneousCondition) (rangeLeStar : SubMembershipIsAlgebraicCondition_2) : SequenceOfBlowupsSubmoduleCondition := by
  intro D M κ _ θ 𝒯 M0 M3Impl B ζ b C matrixInProof_62 hspImpl existsMvPolynomialIdeal hX hb hm Γ l g V hV
  classical
  have hmodImpl := B.model
  have hno := (f.coeffX_2 _ _ _ _ _ hmodImpl).1
  have c := evalEqFderiv lv ixImpl ho psImpl M0 hno (subringInProof_18 D M κ θ 𝒯 M0 M3Impl B) l g
  have e : Closed D.L D.y₀ Γ = SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) := funext fun W => propext (fr D Γ g W)
  have eSImpl : Subvariety D.L D.y₀ Γ = SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Γ) := by unfold Subvariety; rw [e]; rfl
  have oMembership : Optimal D.L D.y₀ Γ = SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) := by
    unfold Optimal defect dim chains; rw [eSImpl]; rfl
  rw [e] at hV
  rw [oMembership]
  refine ⟨?_, fun δ d e K he hK hζ hCutEqMin => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := SiegelOptimalBounds.pderivEqAeval hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := imageTopUnique k matrixInProof_62
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : SiegelOptimalBounds.SubmoduleCondition_4.AlgebraicIndependentGeneralCondition d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := isomRelIdentity (M := 1) hb (by omega) hm
  have hb0Impl : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => topEqLam (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) hb0Impl he hK'.aIdentity
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul primrecGtUnpair primrecGtUnpair) (Nat.le_succ _)) (by omega) u4 hNLeT_2
  have hO := fun e (he : 0 < e) => rangeLeStar D M κ θ 𝒯 M0 M3Impl B b C (δ + 1) (8 * e * b) existsMvPolynomialIdeal (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, a4Impl, ackBound_2⟩ := hnum e he
  obtain ⟨d₁, -, -, b2Impl, b3Impl, -⟩ := hnum 1 one_pos
  have hcnt := cardBound_38 f hmodImpl hspImpl one_pos hζ hK' hCutEqMin hb0Impl hX (hO e he) a3 a1 a4Impl
  have hfin : {W | SiegelModularVarieties.F.Optimal D.X (isHomogeneousIdentity θ) (subMembershipArithmeticAction_2 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := hcnt s fun W hW => h1 hW
    omega
  have hq := fun W' => isLeastEqDim (W' := W') c.cl f.submoduleMatrix_13 hno c.act c.arrGt (subMembershipSubalgebra := subMembershipArithmeticAction_2 D M) (setInProof_3 := Special D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := subIdentity_15 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (subgroupIdentity_2 (idealEqLog lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [topIdentity_2] using isSymmPowBound l S) (f.subIff_5 _ _ _ _ _ _ _ _ _ hmodImpl hspImpl).1 hV
  have hsub : {W | SiegelModularVarieties.F.Optimal D.X (coeffEqSign D Γ) (Special D.L D.y₀ Γ) V W} ⊆ _ '' {W | SiegelModularVarieties.F.Optimal D.X (isHomogeneousIdentity θ) (subMembershipArithmeticAction_2 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, powBoundInProof_193 he (ackBound_2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hcnt _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (MatrixMvPolynomialCondition D.n ℝ)), ∀ W, W ∈ s ↔ SiegelModularVarieties.F.Optimal D.X (isHomogeneousIdentity θ) (subMembershipArithmeticAction_2 D M) V W ∧
        SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W = SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q q1Impl q2Impl q3Impl using fun j : Fin (SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ SubfieldWittVectorCondition K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 p3Impl using fun W hW => (mvPolynomialNeCard f hmodImpl hspImpl one_pos hζ hK' hCutEqMin hb0Impl hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k k1Impl k2Impl using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ k1Impl).trans (Nat.mul_le_mul_right _
        (hcnt s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k k2Impl⟩,
        SiegelOptimalBounds.TorCondition.coeffMemK (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (p3Impl W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => renameInProof_4 (q2Impl j) j, rfl⟩, ?_⟩
    rw [Comp, eSImpl]
    refine ⟨⟨hW'.1, fun τ h => ⟨wSubsetX hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (q3Impl j τ h)⟩⟩,
      fun Y' ⟨y1Impl, y2⟩ le => by_contra fun z => ?_⟩
    have := dimStrictBound c.cl f.submoduleMatrix_13 hno c.act c.arrGt hW'.1 y1Impl ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := closedConditionIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt y1Impl
    have d1 := monotoneIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt ((c.cl W').1 hW'.1.1).2.le
    have constantCoeffEqAdd : Y ⊆ SiegelModularVarieties.F.inrBound (fun γ : Γ => arithmeticAction γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (TorCondition.arithmeticActionEqEval τ).symm⟩
    have d2 := dimIdentity_2 c.cl f.submoduleMatrix_13 hno c.act c.arrGt y
    rw [SiegelModularVarieties.F.dim, monotoneIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt ((c.cl _).1 y1Impl.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dimLeW (w := SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) W') f hmodImpl y fun j => let ⟨k, _, h⟩ := (q2Impl j).1; ⟨_, k, q1Impl j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (constantCoeffEqAdd h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, h6Impl⟩ := (mvPolynomialNeCard f hmodImpl hspImpl one_pos hζ hK' hCutEqMin hb0Impl hX (hO 1 one_pos) b3Impl h1 rfl).2
    obtain ⟨-, PP, c, -, re, leCiSupBddAboveRangeLe⟩ := existsMvPolynomialIdeal
    refine ⟨_, topIdentity_2 Γ _ ▸ h3 _ h4, morGtBound lv mulVecLinArithmeticAction l re (fun P h => (leCiSupBddAboveRangeLe P h).1) h6Impl ?_⟩
    exact_mod_cast (powBoundInProof_299 hb0Impl hK'.aIdentity (Nat.succ_pos _) primrecGtUnpair (by omega) b2Impl h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _))) _)

theorem singleMembershipCastMul {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ} {ζ C C'} (t : subgroupInProof D θ θ' ζ a)
    (h : SubMembershipClosedCondition_2 D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : NumberFieldFinrankCondition_5 D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨singleMembership, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨singleMembership, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, z1Impl, z2Impl⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 z1Impl
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, z2Impl⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem abcStatementUniform (fr : SequenceOfBlowupsSubmoduleCondition) (re : IntermediateFieldAdjoinCondition_11) (leCiSupBddAboveRangeLe : LieDerivationCondition) (sp : IntermediateFieldAdjoinCondition_6) (ofRealIdentity : SubMembershipCondition_2) (cn : SubMembershipIsAlgebraicCondition) (minpolyIdentity : AlgebraicNumbersIsAlgebraicCondition) {S : EvenAevalIdentityValuationData} (h : ToRCondition S) :
    UniformImpl := fun n L J M _ m _ M0 M3Impl _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 M3Impl
  have s₀ := sp S D M M0 M3Impl _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', finsuppAntidiagIffDegree, t⟩ := minpolyIdentity D M _ _ _ M0 M3Impl B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l leCiSupBddAboveRangeLe using fun P => leCiSupBddAboveRangeLe D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 M3Impl B P c c0
  obtain ⟨b₀, ofRealIdentity⟩ := ofRealIdentity S h D M M0 M3Impl
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, finsuppAntidiagIffDegree, singleMembershipCastMul t (fr D M _ _ _ M0 M3Impl B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 M3Impl ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (leCiSupBddAboveRangeLe P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (ofRealIdentity b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := finsuppAntidiagIffDegree.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end PureShimuraBounds.F
