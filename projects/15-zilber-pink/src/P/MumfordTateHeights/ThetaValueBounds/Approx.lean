import P.MumfordTateHeights.ThetaValueBounds.ExistsUnivFilter
import P.MumfordTateHeights.ThetaValueBounds.TriMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (closedBallMembership IsSymmSubCondition)
open ThetaFunctions (subalgebraEnd_2 isAlgebraicIff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (isAlgebraicIff (X L)) = w + isAlgebraicIff ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, isAlgebraicIff y ∈ U ∧ ThetaFunctions.CoreCondition L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (ThetaFunctions.mvPolynomialInProof ι).1 S
  refine ⟨n, n0, fun L hLNonneg => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (ThetaFunctions.matrixEqU_2 W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := ThetaFunctions.aevalIdentity_34 b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (isAlgebraicIff c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := ThetaFunctions.aevalIdentity_34 (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (isAlgebraicIff c * (m : ℚ) • φ (isAlgebraicIff x)).trace := fun x => by
    rw [← ThetaFunctions.traceIdentity_6, ThetaFunctions.mulIdentity_7, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((ThetaFunctions.evalIdentity_11 (RingHom.id ℚ) _ _).trans (ThetaFunctions.algebraMapIdentity_21 f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L hLNonneg => by
      obtain ⟨w, hw, z, hz⟩ := H L hLNonneg
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← ThetaFunctions.mulIdentity_7, ThetaFunctions.traceIdentity_6, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev evalIffAeval (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | LowLieCondition A}

theorem iffLieSubalgebraLieSpanEq (sizeInProof : LieIntegralBoundCondition) (A : matrixSymplecticGroup (g + r) ℚ) : A ∈ evalIffAeval g r ↔ LowLieCondition A := by
  obtain ⟨𝔭, h, -⟩ := (sizeInProof g r).2.1
  rw [evalIffAeval, show {A : matrixSymplecticGroup (g + r) ℚ | LowLieCondition A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem symplecticGroupSymplecticDet {α A : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (hA : LowLieCondition A) : LowLieCondition (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [SubringIsHomogeneousOneData, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem normalizerInProof_2 (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) {𝔪 submoduleInProof_681 : Lie (g + r)} (c : numberFieldHeight α 𝔪 submoduleInProof_681) :
    numberFieldHeight α (𝔪.normalizer ⊓ evalIffAeval g r) (submoduleInProof_681.normalizer ⊓ evalIffAeval g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, normalizerIffMul, iffLieSubalgebraLieSpanEq sizeInProof]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨symplecticGroupSymplecticDet h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using symplecticGroupSymplecticDet (modelInProof_3 g r α h).1 H

theorem sumIdentity_13 (x : Ext) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {𝔲 : Sub r} (subIsSymm : IsSymmSubCondition 𝔲) : ∃ v s U L, s.IsSymm ∧
    ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T)) U L ∧ numberFieldHeight (mulMembership 1 v s) (lieInProof_2 𝔲 T) (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (lieInProof_5 g r T hT).1
  have h1 := ((modelInProof g r T hT).2.2.2 _ (mulMembership_14 prodEqMul v hs)).1
  have c := (modelInProof_3 g r _ (mulMembership_14 prodEqMul v hs)).2.2.1 𝔲 T hT
  rw [← (coeffMembershipEqDerivation maxLeMaxRightMap f.hL2 hT v hs h1).1]
  generalize castToBlocks (mulMembership 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (lieInProof_5 g r T₁ h1).2.2.1 _ ((sizeInProof g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(lieInProof_5 g r T₁ h1).2.2.2 hw] at t q
  generalize valuationEqOne_3 (OptimalSubvarieties.subDep T₁) = U at t q
  generalize subInProof_7 (OptimalSubvarieties.subDep T₁) = L at t q
  have t' : ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (subIsSymm b hb), t.2.2.1, fun v hvImpl w hw => Submodule.mem_sup_left (t.2.2.2 v hvImpl w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : lieInProof_2 𝔲 T₁ = mk true (SiegelModularVarieties.subDep (rankLeMinpoly T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := OptimalSubvarieties.subDep T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := detNeAlgebraMap g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem lieIff (x : Ext) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {𝔲 : Sub r} (subIsSymm : IsSymmSubCondition 𝔲) {𝔩} (hl : PlaceSubmoduleCondition 𝔩 (rankLeMinpoly T)) (A) :
    (A ∈ closedBallMembership 𝔲 T → LowLieCondition A ∧ (∀ Y ∈ sMemEval (lieInProof_2 𝔲 T), A * Y - Y * A ∈ sMemEval (lieInProof_2 𝔲 T)) ∧ ∃ b ∈ 𝔩, coeffMembership A - b ∈ subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T))) ∧
    (LowLieCondition A → (∀ Y ∈ sMemEval (lieInProof_2 𝔲 T), A * Y - Y * A ∈ lieInProof_2 𝔲 T) → (∃ b ∈ 𝔩, coeffMembership A - b ∈ subalgebraEnd_2 (-ofRealIdentity (rankLeMinpoly T))) → A ∈ closedBallMembership 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := sumIdentity_13 x hT subIsSymm
  have l2Impl := triMem x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, prodEqMul, -, -, sizeInProof, modelInProof_3, -⟩, -⟩ := x
  have natDegreeEqEval := mulMembership_14 prodEqMul v hs
  have u := SymplecticGroup.symplectic_det natDegreeEqEval.1
  have valuationLtOne_3 := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have colIdentity := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, LowLieCondition A → ∃ c w S, SubringIsHomogeneousOneData (coeffMembership A) ∧ mulMembership 1 v s * A * (mulMembership 1 v s)⁻¹ = analyticAtIdentity c (coeffMembership A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (aevalIff_7 m1 sizeInProof A).1 ((iffLieSubalgebraLieSpanEq sizeInProof A).2 h)
    rw [valuationLtOne_3]
    exact ⟨_, _, _, sp, mulMembershipEqAdd_3 prodEqMul v hs c w S sp⟩
  have pm := (((sizeInProof g r).2.2 T hT).2.2.2.2.2 𝔲 subIsSymm).1.2.1
  have pb : ∀ A B : matrixSymplecticGroup (g + r) ℚ, LowLieCondition A → LowLieCondition B → coeffMembership (A * B - B * A) = coeffMembership A * coeffMembership B - coeffMembership B * coeffMembership A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (aevalIff_7 m1 sizeInProof A).1 ((iffLieSubalgebraLieSpanEq sizeInProof A).2 a)
    obtain ⟨c, a, w, S, hEqInProof_40, -, rfl⟩ := (aevalIff_7 m1 sizeInProof B).1 ((iffLieSubalgebraLieSpanEq sizeInProof B).2 b)
    rw [colIdentity _ _ _ _ _ _ _ _ sp hEqInProof_40, valuationLtOne_3, valuationLtOne_3, valuationLtOne_3]
  have lift : ∀ c, ∀ a ∈ SiegelModularVarieties.subDep (rankLeMinpoly T), ∀ w ∈ U, ∃ B ∈ lieInProof_2 𝔲 T, coeffMembership B = a ∧ mulMembership 1 v s * B * (mulMembership 1 v s)⁻¹ = analyticAtIdentity c a w 0 := by
    intro d a ha w hw
    have e : mulMembership 1 v s * ((mulMembership 1 v s)⁻¹ * analyticAtIdentity d a w 0 * mulMembership 1 v s) * (mulMembership 1 v s)⁻¹ = analyticAtIdentity d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (valuationLtOne_3 _ _ _ _).symm.trans ((congrArg coeffMembership (e'.symm.trans e)).trans (valuationLtOne_3 _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (normalizerInProof_2 sizeInProof modelInProof_3 natDegreeEqEval c A).2 ((l2Impl _).2 ?_)⟩
  · have p := (iffLieSubalgebraLieSpanEq sizeInProof A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (l2Impl _).1 ((normalizerInProof_2 sizeInProof modelInProof_3 natDegreeEqEval c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : coeffMembership A = a := (valuationLtOne_3 _ _ _ _).symm.trans ((congrArg coeffMembership (e'.symm.trans e)).trans (valuationLtOne_3 _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(normalizerIffMul _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : coeffMembership Y = y := (valuationLtOne_3 _ _ _ _).symm.trans ((congrArg coeffMembership (e.symm.trans e')).trans (valuationLtOne_3 _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(subalgebraEndIffSubDep f (τ := rankLeMinpoly T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, coeffMembership A * w' - (0 : matrixSymplecticGroup g ℚ) * w + c' • w - d • w' ∈ U ∧ bkImpl w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show mulMembership 1 v s * (A * Y - Y * A) * (mulMembership 1 v s)⁻¹ = analyticAtIdentity d (coeffMembership A) w S * analyticAtIdentity c' 0 w' 0 - analyticAtIdentity c' 0 w' 0 * analyticAtIdentity d (coeffMembership A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        colIdentity _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, e3Impl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, e3Impl ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [bkImpl] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end OptimalSubvarieties.ThetaValueBounds
