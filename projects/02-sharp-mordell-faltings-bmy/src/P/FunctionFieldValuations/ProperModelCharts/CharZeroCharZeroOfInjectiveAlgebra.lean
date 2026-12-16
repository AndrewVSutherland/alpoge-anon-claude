import P.FunctionFieldValuations.ProperModelCharts.Coord
import P.FunctionFieldValuations.ProperModelCharts.ExistsIso

namespace Arithmetic.FunctionFieldValuations
open CategoryTheory AlgebraicGeometry SmoothCurve StalkSpecializesFromSpecStalkTheory

namespace MapRatCastCoverTheory

theorem algebraMapMembership_2 {F : Type} [Field F] [CharZero F] (M : IrredInlCondition F) (y : M.X) (q : ℚ) : (q : F) ∈ M.idealMvPowerSeries y := by
  obtain ⟨h1, h2, -⟩ := constantsMembershipAddSubgroup ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (constants M.b)) q⟩

theorem comapInProof_9 {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : IrredInlCondition F} {M' : IrredInlCondition F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, StalkSpecializesFromSpecStalkTheory.detLog M' y (π.stalkMap y a) = i (StalkSpecializesFromSpecStalkTheory.detLog M (π y) a)) {W : ValuationSubring F'}
    (hW : SubmoduleMvPolynomialCondition M' W y) : SubmoduleMvPolynomialCondition M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (genMembership_2 M).1 hx
  · exact hW.1 ((genMembership_2 M').2 ⟨_, h a⟩)
  · have h2 := comapEqOne_2 W i h1
    obtain ⟨a', ha'⟩ := (genMembership_2 M').1 (hW.2 _ ((genMembership_2 M').2 ⟨_, h a⟩) h2)
    have h0 : i (StalkSpecializesFromSpecStalkTheory.detLog M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (injectiveDetLog M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (genMembership_2 M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end MapRatCastCoverTheory
open MapRatCastCoverTheory

theorem charZeroCharZeroOfInjectiveAlgebra_26 (h : CoordBlowupChartRingProjectiveData) : ValuationSubringDerivationCondition := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, hMulLeAdd, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ hMulLeAdd).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (coordImpl A) (Function.ne_iff.2 ⟨_, coordNeZero A hMulLeAdd false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.CommGroupTopologicalSpaceOpenData (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (natDegreeLtDerivative A.ρ j) b) := fun j hj b =>
    coordIdentity_19 A hj b ▸ hU _ (coordNeZero A hj b)
  choose W hW using degBoundInProof_8 X
  have evalEqFderiv (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (natDegreeLtDerivative A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (algebraMapMembership_2 X y q)
    exact ⟨j, hj, genLeDetLog (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := evalEqFderiv y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).zModIff (hU j hj b) le) (algebraMapMemGen ha)
  have dom (y : X.X) := comapInProof_9 (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).zModIff (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (algebraMapMemGen ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := genLeDetLog (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).zModIff (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := degBoundInProof_8 T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (algebraMapMembership_2 T t q)
    exact ⟨j, hj, hW'.zModIff (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := evalEqFderiv y
    obtain ⟨c, hc, le'⟩ := boxIdentity_2 (A.good j hj) _ le
    obtain ⟨O, hO, hO'⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (chartMemMem (A.good j hj) hc)
      ((A.good j hj).chartImpl b c hc).2.1.ne
    rw [subringIdentity_32 (A.good j hj) hc] at hO'
    exact ⟨j, hj, b, c, hc, O, (hW y).zModIff hO' le', hO, hO'⟩

end Arithmetic.FunctionFieldValuations
