import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.HFNatCastMem

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem finAlgebraicIndependentEmptyTypeMap : CramerGeneratesSolutionsGlobalData → CharZeroValuationSubringCondition_4 → CharZeroIdealCondition_5 := by
  intro o fb N n d a b K _ _ I 𝒯 a0 b0Impl finsuppAntidiagIffDegree ln fin grImpl
  have existsCastSubmatrix := o.globalInProof
  rcases o.stabInProof_4 N n d a b K I a0 finsuppAntidiagIffDegree ln with rfl | ⟨t, -, F, aMemIntermediateField, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : inrBound (⊥ : Ideal (AddSubmonoidSubmoduleCarrier N K)) = ⊥ := le_bot_iff.1 fun f h => (finsuppAntidiagIffDegree.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [singleIdentity_2] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.stabInProof_7 t N d
  have hAlgebraMapIdentity_38 := ((existsCastSubmatrix t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 aMemIntermediateField
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 b0Impl aMemIntermediateField fin fun T hT O hO hTO => by
    obtain ⟨g₁, m₁⟩ := grImpl T hT O hO hTO
    obtain ⟨r₁, i₁⟩ := ((existsCastSubmatrix t N n d a b K F).1 aMemIntermediateField).1 g₁
    obtain ⟨u, pu⟩ := ((o.globalInProof_2 t N n d a b K O _ r₁.valueEqZero_17).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((existsCastSubmatrix t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (SmoothHypersurfaces.MatrixNatCastNatAbsTheory.valuationIff_15 O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos aMemIntermediateField.pos)
    have ackBound_4 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos aMemIntermediateField.pos).ne'])
    refine ⟨_, Units.mk0 ρ ackBound_4 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.aevalInProof t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.aevalInProof t N _ _).2.2.2.1 d hAlgebraMapIdentity_38.valueEqZero_17).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.valueEqZero_11 t N d).1
  refine ⟨p, m, τ, π, h, Set.range (valueEqZero_11 d (aevalInProof h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : valueEqZero_11 d (map (algebraMap K (AlgebraicClosure K)) F) = toAffinePoint (algebraMap K _) (valueEqZero_11 d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, toAffinePoint, coeff_map, coeff_map, hj]
    have e₂ : (colLeSpan d F).map (map (algebraMap K (AlgebraicClosure K))) = colLeSpan d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [colLeSpan, colLeSpan, e₁, ((o.gen N K _ (valueEqZero_11 d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((existsCastSubmatrix t N n d a b _ _).1 hAlgebraMapIdentity_38).1 h).2]
    exact Iff.rfl

end ProjectiveVarieties
