import P.TranscendenceValuations.SmoothHypersurfaceCharts.DegBoundPositionResidueData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.RangeEqTop

noncomputable section
open MvPolynomial
open IntermediateField (adjoin algebra_adjoin_le_adjoin mem_adjoin_range_iff)
namespace ProjectiveVarieties.K
open IsOpenConvexCondition

theorem baseInProof_3 : D.IdealIdentitySummandData → B.CharZeroAlgebraicClosureCondition_2 → CharZeroAdjoinCondition_2 → CompactnessTopTheory.Base := by
  intro o fb aevalMemSubmodule_2 N n d K _ _ A _ I fg smImpl cut gt
  have := isNoetherianRing_of_fg fg
  obtain ⟨s, hs, rfl⟩ := rangeEqTop cut
  obtain ⟨T, rfl⟩ := fg
  have top : adjoin ℚ (T : Set K) = ⊤ := top_le_iff.1 fun z _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin ℚ (T : Set K)) z
    exact div_mem (algebra_adjoin_le_adjoin _ _ a.2) (algebra_adjoin_le_adjoin _ _ b.2)
  have e : inrBound (gen (toAffinePoint (algebraMap _ K) (Subtype.val : s → _))) = (inrBound (gen (Subtype.val : s → _))).map (map (algebraMap _ K)) := by
    rw [idealIdentity]
    exact (inrBoundBound_6 _).antisymm ((o.sat N _ _).2.2.2.2.2.2 K _).1
  have c : ∀ p : AddSubmonoidSubmoduleCarrier N (Algebra.adjoin ℚ (T : Set K)), map (algebraMap K (AlgebraicClosure K)) (map (algebraMap _ K) p) = map (algebraMap _ _) p :=
    fun p => by rw [map_map, ← IsScalarTower.algebraMap_eq]
  have e' : inrBound (gen (toAffinePoint (algebraMap K (AlgebraicClosure K)) (toAffinePoint (algebraMap _ K) (Subtype.val : s → _)))) =
      (inrBound (gen (Subtype.val : s → _))).map (map (algebraMap _ (AlgebraicClosure K))) := by
    rw [idealIdentity, (o.field N K _ _).2.1, e, Ideal.map_map]
    exact congrArg (Ideal.map · _) (RingHom.ext c)
  have b : toAffinePoint (algebraMap K (AlgebraicClosure K)) (toAffinePoint (algebraMap _ K) (Subtype.val : s → _)) = toAffinePoint (algebraMap _ _) (Subtype.val : s → _) := _root_.funext fun j => c j
  have f₀ := evalEqZero_3 o.sat o.gen smImpl o.adjoinEqTop_2 _ e hs
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.effectiveInProof_2 N n d K _ _ f₀ (by rw [b] at e' ⊢; exact (adjoinMembership_2 o.sat smImpl _ e').1)
  obtain ⟨pt, -, -, ex⟩ := o.effectiveInProof N d K R _ _ x f₀.1 g₀
  obtain ⟨R₁, _, _, j, l⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  have g₁ := ((ex _ _).2 R₁ j ge l).1
  obtain ⟨p, m, τ, π, i1Impl, i2Impl, i3Impl, i4Impl⟩ := fb N n d K R R₁ _ T Subtype.val _ x j (by rwa [Subtype.range_coe]) f₀ pt t₀ ge
    (gt R x ⟨fun f k h => e ▸ g₀.1.2 f k h, g₀.2⟩) l
  have sub : ∀ O : ValuationSubring K, SmoothHypersurfaces.Over ℚ O → (T : Set K) ⊆ O → ∀ a ∈ Algebra.adjoin ℚ (T : Set K), a ∈ O := fun O h t =>
    Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, h⟩) t
  obtain ⟨M, f, pairIdentity, h⟩ := aevalMemSubmodule_2 K p m {(T : Set K)} τ π ⟨T, top⟩ (Set.finite_singleton _) (forall_eq.2 ⟨T.finite_toSet, top⟩) i1Impl i2Impl fun O hO => by
    obtain ⟨q, z, t, a, r⟩ := i4Impl O hO
    refine ⟨q, z, t, fun i => ⟨(a i).1, ?_⟩, r⟩
    rintro ⟨_, rfl, y⟩
    exact (a i).2 ⟨fun i => y i.2, toAffinePoint ((algebraMap (Algebra.adjoin ℚ (T : Set K)) K).codRestrict O fun a => sub O hO y a a.2) Subtype.val, _root_.funext fun j => map_map _ _ _,
      fun k _ φ x w => (finrankLeMinpoly o.sat o.gen smImpl _ k φ x w).1⟩
  obtain ⟨t, χ, t1, t2, t3Impl⟩ := o.idealIdentity_8 n p _ R₁ _ (l.2.2.trans t₀) i3Impl
  have u : map (algebraMap K (AlgebraicClosure K)) (map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ) = _ := (map_map _ _ χ).trans (congrArg (map · χ)
    (ringHom_ext' (Subsingleton.elim _ _) fun i => (congrArg _ (aeval_X τ i)).trans (aeval_X (algebraMap K (AlgebraicClosure K) ∘ τ) i).symm))
  refine ⟨p, M, τ, f, map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ, i1Impl, pairIdentity, fun z => t2 (u.symm.trans (by rw [z, map_zero])),
    fun α => (mem_adjoin_range_iff _ _ _).2 ⟨χ.coeff α, 1, by rw [coeff_map, map_one, div_one]; rfl⟩,
    ⟨R₁, _, _, j ∘ x, t, ⟨fun f k h => e' ▸ g₁.1.2 f k h, g₁.2⟩, t1, (congrArg _ u).trans t3Impl⟩, fun O hO => ?_⟩
  obtain ⟨ρ, ⟨q, z, t, a, r⟩, w⟩ := h O hO
  exact ⟨ρ, ⟨q, z, t, fun i => ⟨(a i).1, fun y => (a i).2 ⟨_, rfl, Algebra.subset_adjoin.trans y⟩⟩, r⟩, mul_one f ▸ w 0, fun a => w a.succ⟩

end ProjectiveVarieties.K
