import P.MumfordTateHeights.ThetaValueBounds.LBound

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof addSubmonoidInProof Std subalgebraEnd_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lieEqSubDep (m1 : SubringSubalgebraCondition) (T : Pt (g + r)) : lieInProof_2 ⊥ T = OptimalSubvarieties.subDep T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem mulMembership_14 (prodEqMul : CharZeroSymplecticGroupCondition) (v : OptimalSubvarieties.subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (h : s.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 v s) :=
  (((prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem mulMembershipEqAdd_3 (prodEqMul : CharZeroSymplecticGroupCondition) (v : OptimalSubvarieties.subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : SubringIsHomogeneousOneData a) :
    mulMembership 1 v s * analyticAtIdentity t a w S * (mulMembership 1 v s)⁻¹ = analyticAtIdentity t a (w - a * v + t • v) (S + bkImpl v w - (2 : ℚ)⁻¹ • bkImpl v (a * v) + (2 * t) • s) := by
  rw [(((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (mulMembership_14 prodEqMul v h).1)]
  simp

theorem coeffMembershipEqDerivation (maxLeMaxRightMap : MorGtIsSymmCondition) (l2Impl : TendstoFilterCondition) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (v : OptimalSubvarieties.subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm)
    (hT : castToBlocks (mulMembership 1 v s) T ∈ detEqUniv g r) : rankLeMinpoly (castToBlocks (mulMembership 1 v s) T) = rankLeMinpoly T ∧ morGt (castToBlocks (mulMembership 1 v s) T) = morGt T + matrixInProof_4 v ∧
      ssImpl (castToBlocks (mulMembership 1 v s) T) = intermediateFieldBound T v + matrixInProof_12 (matrixInProof_4 s) := by
  obtain ⟨a1, a2, -⟩ := (maxLeMaxRightMap g r).1 T h
  have e := ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) h.2 (morGt T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show mvPolynomialEqAeval _ (morGt T) (ssImpl T) = T from a1, ((l2Impl g).2.2.1 _).1, show toR (1 : matrixSymplecticGroup g ℚ) = 1 from map_one ThetaFunctions.matrixInProof_82,
    Matrix.one_mul, show ssImpl T + matrixInProof_12 _ = intermediateFieldBound T v + matrixInProof_12 (matrixInProof_4 s) by
      rw [intermediateFieldBound, add_assoc, add_comm (matrixInProof_4 s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) h.2 (morGt T + matrixInProof_4 v) (intermediateFieldBound T v + matrixInProof_12 (matrixInProof_4 s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, bkImpl, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem existsUnivFilter (x : Ext) : MorGtMulMembershipCondition := by
  obtain ⟨f, -, -, ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU matrixInProof_89
  have cjImpl : ∀ T ∈ detEqUniv g r, ∀ v s, s.IsSymm → castToBlocks (mulMembership 1 v s) T ∈ detEqUniv g r ∧
      numberFieldHeight (mulMembership 1 v s) (OptimalSubvarieties.subDep T) (OptimalSubvarieties.subDep (castToBlocks (mulMembership 1 v s) T)) := fun T h v s hs =>
    ⟨((modelInProof g r T h).2.2.2 _ (mulMembership_14 prodEqMul v hs)).1, by simpa only [lieEqSubDep m1] using (modelInProof_3 g r _ (mulMembership_14 prodEqMul v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := cjImpl T hT v₀ s₀ matrixInProof_89.1
  obtain ⟨e1, e2, e3Impl⟩ := coeffMembershipEqDerivation maxLeMaxRightMap f.hL2 hT v₀ matrixInProof_89.1 h0
  generalize castToBlocks (mulMembership 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 e3Impl
  have am := ((f.frameInProof_5 g).2.2.2.2 (rankLeMinpoly T) hT.2).1
  have triImpl : ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T)) U L := ⟨am.2.1, matrixInProof_89.2.1, mU.1, matrixInProof_89.2.2.1⟩
  refine le_antisymm (((sizeInProof g r).2.2 T₀ h0).2.1 _ ((((lieInProof_5 g r T₀ h0).2.1 _ _ _ triImpl).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, e3Impl ▸ matrixInProof_89.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, subIsSymm, hw⟩ := (lieInProof_5 g r T₀ h0).1
  obtain ⟨h1, c1⟩ := cjImpl T₀ h0 v₁ s₁ subIsSymm
  obtain ⟨d1, d2, d3⟩ := coeffMembershipEqDerivation maxLeMaxRightMap f.hL2 h0 v₁ subIsSymm h1
  generalize castToBlocks (mulMembership 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((sizeInProof g r).2.2 T₁ h1).1
  obtain ⟨t1, -, q1Impl, -⟩ := (lieInProof_5 g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q1Impl := q1Impl hw
  rw [(lieInProof_5 g r T₁ h1).2.2.2 hw, d1, e1] at t1 q1Impl
  generalize valuationEqOne_3 (OptimalSubvarieties.subDep T₁) = U₁ at t1 q1Impl
  generalize subInProof_7 (OptimalSubvarieties.subDep T₁) = L₁ at t1 q1Impl
  rw [q1Impl] at a1 c1
  obtain ⟨-, b1Impl, b2Impl⟩ := ((lieInProof_5 g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at b1Impl
  have hUBound : U ≤ U₁ := uBound f (τ := rankLeMinpoly T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show matrixInProof_4 (v₀ + v₁) = matrixInProof_4 v₀ + matrixInProof_4 v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono hUBound) mU.2.1
  have u1 : v₁ ∈ U₁ := submoduleMatrixEqU (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 b1Impl)
  rw [d3, intermediateFieldBound, add_right_comm, Submodule.add_mem_iff_left _ (matrixMemSubmoduleMatrix_5 (Submodule.smul_mem _ _
    (matrixMemSubmoduleMatrix_2 (t1.2.2.2 _ u1) (e2 ▸ u0)))), e3Impl] at b2Impl
  have lL : L ≤ L₁ := lBound_16 matrixInProof_89 t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (hUBound hw) _ (hUBound hw')) (s₁ := s₀ + s₁) (by
    rwa [show matrixInProof_12 (matrixInProof_4 (s₀ + s₁)) = matrixInProof_12 (matrixInProof_4 s₀) + matrixInProof_12 (matrixInProof_4 s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have primrecGtUnpair : s₁ ∈ L₁ := submoduleMatrixEqU (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) matrixInProof_89.2.2.2.1)).1 b2Impl)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ triImpl).1 A).1 hA
  rw [c1, mulMembershipEqAdd_3 prodEqMul _ subIsSymm _ _ _ (triImpl.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (hUBound hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (hUBound hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ primrecGtUnpair), rfl⟩

end OptimalSubvarieties.ThetaValueBounds
