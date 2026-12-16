import P.ShafarevichVarieties.HypersurfaceFiniteness.FramesData
import P.ShafarevichVarieties.HypersurfaceFiniteness.ValuationConditionIff

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem charZeroAlgebraMapMap : InrGtFlowData → CharZeroAevalCondition → ValuationSubringSubgroupCondition → CharZeroValuationSubringCondition_16 → CharZeroIdealCondition_3 → AddSubmonoidEtaleCoordinates → MvPolynomialIsHomogeneousCondition_6 → SmoothHypersurfaces.CoeffEvalCondition →
    ∀ a b, 0 < a → ProjectiveVarietiesCondition_4 a b → MvPolynomialIdealCondition_3 a b := by
  intro evalEqPow existsCastSubmatrix fl fg idealIdentity co fb coeffIffRange a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ finsuppAntidiagIffDegree ln grImpl
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases idealIdentity N n d a b K I a0 finsuppAntidiagIffDegree ln with rfl | ⟨t, -, F, aMemIntermediateField, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : inrBound (⊥ : Ideal (AddSubmonoidSubmoduleCarrier N K)) = ⊥ := le_bot_iff.1 fun f h => (finsuppAntidiagIffDegree.cut f).2 ((evalEqPow.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (evalEqPow.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(evalEqPow.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, toSubmoduleInProof_2, tr⟩ := hm N n d (CardZModCondition t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have hAlgebraMapIdentity_38 := ((existsCastSubmatrix t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 aMemIntermediateField
  have key := SmoothHypersurfaces.hMap_59.oneLeValuation_5 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 toSubmoduleInProof_2 k K F _ ((hC K F).2 aMemIntermediateField) (SmoothHypersurfaces.hMap_59.toFiniteImage_2 e x fun l => aeval x (g l))
    fun T hT O hO hTO => by
      obtain ⟨g₁, m₁⟩ := grImpl O hO ((key O).1 ⟨T, hT, hTO⟩)
      obtain ⟨r₁, i₁⟩ := ((existsCastSubmatrix t N n d a b K F).1 aMemIntermediateField).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.valueEqZero_17).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((existsCastSubmatrix t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (SmoothHypersurfaces.hMap_59.valuationIff_45 O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos aMemIntermediateField.pos)
      have ackBound_4 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos aMemIntermediateField.pos).ne'])
      refine ⟨_, Units.mk0 ρ ackBound_4 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((evalEqPow.aevalInProof t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((evalEqPow.aevalInProof t N _ _).2.2.2.1 d hAlgebraMapIdentity_38.valueEqZero_17).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (evalEqPow.valueEqZero_11 t N d).1
    refine Or.inl ⟨h, Set.range (valueEqZero_11 d (aevalInProof h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact SmoothHypersurfaces.hMap_59.isAlgebraicInProof_17 _ _ (h3 _)
    · have e₁ : valueEqZero_11 d (map (algebraMap K (AlgebraicClosure K)) F) = toAffinePoint (algebraMap K _) (valueEqZero_11 d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, toAffinePoint, coeff_map, coeff_map, hj]
      have e₂ : (colLeSpan d F).map (map (algebraMap K (AlgebraicClosure K))) = colLeSpan d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [colLeSpan, colLeSpan, e₁, ((evalEqPow.gen N K _ (valueEqZero_11 d F)).2.2.2 _ _).1, (evalEqPow.field N K _ _).2.1]
      rw [e₂, ← (((existsCastSubmatrix t N n d a b _ _).1 hAlgebraMapIdentity_38).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * SmoothHypersurfaces.ackMembership τ i, hp, (coeffIffRange k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, h6Impl⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h8Impl, h9Impl⟩ := (coeffIffRange k K p m τ (f * SmoothHypersurfaces.ackMembership τ i)).2 O _ ρ hO h5 (h6Impl i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h8Impl a e i).1, fun hb => (h8Impl a e i).2 ((key O).2 hb)⟩, h9Impl⟩

end ProjectiveVarieties
