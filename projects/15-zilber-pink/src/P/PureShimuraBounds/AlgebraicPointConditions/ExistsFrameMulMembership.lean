import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3
import P.PureShimuraBounds.AlgebraicPointConditions.AbcStatementUniform

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelOptimalBounds.SubmoduleCondition_4.K (subgroupRingAut)

open SiegelOptimalBounds.submoduleTrace SiegelOptimalBounds.naturalInProof_48 SiegelOptimalBounds.SubmoduleCondition_4.K in
theorem existsFrameMulMembership (f : subgroupRingAut) (lv : PureShimura.F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (subringInProof_18 : CharZeroFamCondition_2) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (fr : MatrixIsHomogeneousCondition) (rangeLeStar : SubMembershipIsAlgebraicCondition_2) : NeIffEvalMvPolynomialTheory.BaseConditionIsAlgebraicCondition := by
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
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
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
    refine ⟨_, ?_, wSubsetX hW'.1.1, fun j => ⟨Q j, q1Impl j, q2Impl j, q3Impl j⟩, fun Z z1Impl z2Impl => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (dimLeW f hmodImpl h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [Comp, eSImpl]
    refine ⟨⟨hW'.1, z1Impl⟩, fun Y' ⟨y1Impl, y2⟩ le => by_contra fun z => ?_⟩
    have := dimStrictBound c.cl f.submoduleMatrix_13 hno c.act c.arrGt hW'.1 y1Impl ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := closedConditionIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt y1Impl
    have d1 := monotoneIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt ((c.cl W').1 hW'.1.1).2.le
    have constantCoeffEqAdd : Y ⊆ SiegelModularVarieties.F.inrBound (fun γ : Γ => arithmeticAction γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (TorCondition.arithmeticActionEqEval τ).symm⟩
    have d2 := dimIdentity_2 c.cl f.submoduleMatrix_13 hno c.act c.arrGt y
    rw [SiegelModularVarieties.F.dim, monotoneIdentity c.cl f.submoduleMatrix_13 hno c.act c.arrGt ((c.cl _).1 y1Impl.1).2.le] at d2
    obtain ⟨ω', powMemAddSubmonoid⟩ := z2Impl Y (constantCoeffEqAdd.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dimLeW (w := SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) W') f hmodImpl y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := powMemAddSubmonoid j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, h6Impl⟩ := (mvPolynomialNeCard f hmodImpl hspImpl one_pos hζ hK' hCutEqMin hb0Impl hX (hO 1 one_pos) b3Impl h1 rfl).2
    obtain ⟨-, PP, c, -, re, leCiSupBddAboveRangeLe⟩ := existsMvPolynomialIdeal
    refine ⟨_, topIdentity_2 Γ _ ▸ h3 _ h4, morGtBound lv mulVecLinArithmeticAction l re (fun P h => (leCiSupBddAboveRangeLe P h).1) h6Impl ?_⟩
    exact_mod_cast (powBoundInProof_299 hb0Impl hK'.aIdentity (Nat.succ_pos _) primrecGtUnpair (by omega) b2Impl h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _))) _)

end PureShimuraBounds.F
