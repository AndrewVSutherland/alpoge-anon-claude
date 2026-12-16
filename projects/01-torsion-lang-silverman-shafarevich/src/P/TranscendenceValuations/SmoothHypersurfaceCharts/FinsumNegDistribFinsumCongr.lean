import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.OrdOfSupportFinite

noncomputable section

open Matrix IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.K

open AddValuationCondition in
theorem germInProof_2 : SmoothHypersurfacesProjectiveData → GenIndexLocRedData → AddSubgroupFinsuppCondition → IsAlgebraicValuationSubringCondition_2 → Germ → NumberFieldFinProdFinEquivCondition := by
  intro o varAtlas algebraMapEqSingle auImpl idealIdentity k E _ _ _ _ n q z D y μ a fixedFieldMemIcc l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := varAtlas k E n q z D y μ a fixedFieldMemIcc
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have singleMembership : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => singleMembership (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, factorialBoundIdentity⟩ := valuationLePow_3 o.vEqZero o.uniformBounds o.uniformBounds_2 o.subMembership a (fun p : 𝒜 => p.1) u i hd hf (singleMembership h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (fixedFieldMemIcc.2.1 _ hn)) x al
  rcases algebraMapEqSingle 𝒜 Γ H K H0 un with ⟨N, inlInr_2, γ, m, le⟩ | ⟨w, finsuppStrictBound, hAddSubgroupEqBy, expIdentity_19, wK⟩
  · obtain ⟨g, g0Impl, hg⟩ := factorialBoundIdentity N γ m le
    exact .inl ⟨N, inlInr_2, g, g0Impl, factorialBound fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have natDegreeBound := fun p : 𝒜 => o.uniformBounds k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v sumLeMul hπ hvImpl using fun p : {p : 𝒜 // 0 < w p} =>
    auImpl E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (natDegreeBound p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    idealIdentity k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (sumLeMul p) (hvImpl p)
  have le1Impl : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (hvImpl p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have hSubalgebraEqIffFg : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : AbsoluteValueIsNonarchimedeanNatData E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      sumLeMul := sumLeMul
      nat := fun p c c0 => by
        have hValueNonneg_32 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact valuationEqOne ((map_ne_zero _).2 hValueNonneg_32) ((natDegreeBound p.1).1.2 _) (by rw [← map_inv₀]; exact (natDegreeBound p.1).1.2 _)
        have := le_antisymm ((hvImpl p _ _).2 e.le) ((hvImpl p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (hSubalgebraEqIffFg (hf b)).subset fun p hp hb => absurd (le1Impl p b hb) (not_le.2 hp)
      prod := fun b b0Impl => by
        obtain ⟨γ, m, hγ⟩ := hΓ b b0Impl
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).valuationBound_8 (hπ p) (hvImpl p) b0Impl, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, sumIdentity_5 w finsuppStrictBound, hAddSubgroupEqBy γ m, neg_zero] }
  let X : ValuationSubringSubfieldDerivation k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := detNeLog o.vEqZero o.uniformBounds o.uniformBounds_2 a (hd p.1).1 (ho p.1) (hπ p) (hvImpl p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (hSubalgebraEqIffFg ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have n2Impl : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (le1Impl p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [n2Impl, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (SmoothHypersurfaces.ackMembership x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [algebraMapIdentity_275 (ht' p.1) (hvImpl p), (ho p.1).valuationBound_8 (hπ p) (hvImpl p) (homogeneousComponentNeZero (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((sumIdentity_5 w finsuppStrictBound H).trans expIdentity_19)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (idealEqLog (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (sumLeMul p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, sumIdentity_5 w finsuppStrictBound]

end ProjectiveVarieties.K
