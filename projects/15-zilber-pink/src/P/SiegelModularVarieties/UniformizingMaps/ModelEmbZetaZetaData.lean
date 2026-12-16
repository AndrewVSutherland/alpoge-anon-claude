import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.IsWeightedHomogeneousCondition
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem subIdentity_216 {g r : ℕ} {R : Type} [Field R] (x y : subringInProof_9 g r R) : bkImpl x (y - x) = bkImpl x y := by
  simp only [bkImpl, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem matrixIffSubmoduleMatrix {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ submoduleMatrix_6 ℝ L) : matrixInProof_12 x ∈ submoduleMatrix_6 ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [matrixInProof_12]⟩
  | zero => exact (show matrixInProof_12 (0 : Matrix m n ℝ) = 0 by ext i j; simp [matrixInProof_12]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show matrixInProof_12 y + matrixInProof_12 z = matrixInProof_12 (y + z) by ext i j; simp [matrixInProof_12]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • matrixInProof_12 y = matrixInProof_12 (t • y) by ext i j; simp [matrixInProof_12]) ▸ Submodule.smul_mem _ _ hy

theorem derivationEqOne {G : ℕ} (γ : submoduleAddSubmonoid G) : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem mulEqOne_9 {G : ℕ} (γ : submoduleAddSubmonoid G) : (derivationInProof γ.1)⁻¹ = derivationInProof γ⁻¹.1 := Matrix.inv_eq_right_inv (derivationEqOne γ)

theorem mulVecMulVecMulVecSmul {g r : ℕ} {β β' Y : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 β) (h' : mapMatrixIdentity_2 β') (hb : β * β' = 1) (hY : LowLieCondition Y) :
    LowLieCondition (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have hJImpl := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← hJImpl, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← hJImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold SubringIsHomogeneousOneData at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule (g + r) d e)}
  {Γ : Subgroup (submoduleAddSubmonoid (g + r))}
def TotalDegreeValuationSubringCondition (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) (x : submoduleInProof_9 (g + r)) : Pt (g + r) := mvPolynomialEqAeval (sym (X.pr x)) (X.v x) (matrixInProof_12 (X.s₁ x) + I • matrixInProof_12 (X.s₂ x))
def ModelEmbZetaZetaData (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) (v : subringInProof_9 g r ℚ) (s : subalgebraInProof_3 r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = castToBlocks (mulMembership 1 v s) (TotalDegreeValuationSubringCondition X p.2.1)) ∧
    ∀ γ : Γ, derivationInProof γ.1.1 * mulMembership 1 v s = mulMembership 1 v s * mulMembership (castMatrix ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem matrixIsSymm_12 (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) {p : inrIdentitySubmodule (g + r) d e} (hp : p ∈ S) :
    (matrixInProof_12 (X.s₁ p.2.1) + I • matrixInProof_12 (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem mulMembership_2 (charZeroSymplecticGroup : CharZeroSymplecticGroupCondition) (v : subringInProof_9 g r ℚ) {s : subalgebraInProof_3 r ℚ} (hs : s.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 v s) :=
  (((charZeroSymplecticGroup g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem existsOneMemMatrix (l2Impl : TendstoFilterCondition) (connInProof_4 : SubringSubalgebraCondition) (charZeroSymplecticGroup : CharZeroSymplecticGroupCondition) (connInProof_3 : MorGtIsSymmCondition) (detFinsuppIdentity : DetMatrixCondition) {X Y : MvPolynomialSubgroupSubmoduleStab h S Γ g r} {v v₀ : subringInProof_9 g r ℚ}
    {s : subalgebraInProof_3 r ℚ} (hT : subringInProof_7 X Y v₀) (hF : ModelEmbZetaZetaData X v s) : ∃ v' s', ModelEmbZetaZetaData Y v' s' := by
  have hmul := ((charZeroSymplecticGroup g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg PderivGtCondition.pr hT.1
  have hπ : Y.π = X.π := congrArg PderivGtCondition.π hT.1
  refine ⟨v + (1 : matrixSymplecticGroup g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • bkImpl v ((1 : matrixSymplecticGroup g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((connInProof_4 g r).1 ℚ 0 0 0 0 0 v ((1 : matrixSymplecticGroup g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (connInProof_3 g r).2.1 _ (Y.analyticAtGtPolynomial p hp).2 (Y.v p.2.1) _ (matrixIsSymm_12 Y hp)
    rw [← e0, TotalDegreeValuationSubringCondition, ((detFinsuppIdentity g r _ hm).2.2.2 _ (mulMembership_2 charZeroSymplecticGroup v₀ isSymm_zero)).2.2 _ (mulMembership_2 charZeroSymplecticGroup v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, TotalDegreeValuationSubringCondition, ((l2Impl g).2.2.1 _).1, hpr,
      show toR (1 : matrixSymplecticGroup g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, subIdentity_216]
    congr 2
    ext i j
    simp [matrixInProof_12, matrixInProof_4]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (castMatrix ℚ (X.π γ)) ((l2Impl g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (castMatrix ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, subIdentity_216]
    congr 2 <;> abel
end

theorem monSpanBound : SubmoduleConditionSubmoduleCondition_4 := by
  intro l2Impl mulVecLinArithmeticAction connInProof_4 charZeroSymplecticGroup connInProof_3 detFinsuppIdentity symInProof_7 leastLie exactsSubmoduleIdentity mon valuationPrimesMulVecLin spanBound_4 perfectFieldResidueField pderivIdentity w1Impl w2Impl span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := pderivIdentity g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := w1Impl _ g r d e h S Γ hM.evalEqFderiv hM.conn X
  obtain ⟨𝔫, hn0Impl⟩ := mon _ d e h S Γ hM.evalEqFderiv hM.conn g Y.toPderivGtCondition
  obtain ⟨v₁, Z, L, hT', hZImpl, -⟩ := w2Impl _ g r d e h S Γ hM.evalEqFderiv hM.conn Y B y hW 𝔫 hn0Impl
  have hXMembership_2 : ∀ p ∈ S, sym (X.pr p.2.1) = rankLeMinpoly (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact symIdentity_2 (hM.mem p hp).2.1
  have hF0 : ModelEmbZetaZetaData X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((charZeroSymplecticGroup g r).1 ℚ).2.1, ((l2Impl _).2.2.1 _).1, TotalDegreeValuationSubringCondition, hXMembership_2 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((connInProof_3 g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [matrixInProof_12, mul_comm I]
    · rw [((charZeroSymplecticGroup g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, hF1Impl⟩ := existsOneMemMatrix l2Impl connInProof_4 charZeroSymplecticGroup connInProof_3 detFinsuppIdentity hT hF0
  obtain ⟨v, s, hs, hptImpl, addSubgroupOfInProof_3⟩ := existsOneMemMatrix l2Impl connInProof_4 charZeroSymplecticGroup connInProof_3 detFinsuppIdentity hT' hF1Impl
  have hper : Z.toPderivGtCondition = X.toPderivGtCondition := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, rankLeMinpoly (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg PderivGtCondition.pr hper, hXMembership_2 p hp]
  have hα := mulMembership_2 charZeroSymplecticGroup v hs
  set α := mulMembership 1 v s with hMvPolynomialIdentity_22
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, hSubsetAdjoinIdentity⟩ := (mulVecLinArithmeticAction _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨hmkImpl, e0, e1, e2⟩ := (connInProof_4 g r).2.2.2 false 𝔫 B L hZImpl.triImpl
  have hn := hZImpl.mon
  have hSymIdentity_4 : ∀ p ∈ S, SiegelModularVarieties.SubSubmoduleCondition 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.analyticAtGtPolynomial p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have hSymIdentity_3 : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ SiegelModularVarieties.submoduleSubmodule 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.analyticAtGtPolynomial q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, TotalDegreeValuationSubringCondition Z p.2.1 ∈ detEqUniv g r ∧ rankLeMinpoly (TotalDegreeValuationSubringCondition Z p.2.1) = sym (Z.pr p.2.1) ∧ morGt (TotalDegreeValuationSubringCondition Z p.2.1) = Z.v p.2.1 ∧
      ssImpl (TotalDegreeValuationSubringCondition Z p.2.1) = matrixInProof_12 (Z.s₁ p.2.1) + I • matrixInProof_12 (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (connInProof_3 g r).2.1 _ (Z.analyticAtGtPolynomial p hp).2 (Z.v p.2.1) _ (matrixIsSymm_12 Z hp)
    exact ⟨a, b, c, d⟩
  have hNormalIdentity : ∀ p ∈ S, OptimalSubvarieties.SubSubmoduleCondition (mk false 𝔫 B L) (TotalDegreeValuationSubringCondition Z p.2.1) := fun p hp => by
    rw [((leastLie g r _ (hc p hp).1).2.1 𝔫 B L hZImpl.triImpl).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨hSymIdentity_4 p hp, hZImpl.inlEqMvPolynomial p hp⟩
  have hww : submatrixIdentity_2 g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (hmkImpl A).1 hA
    rw [hc0 rfl, Ring.lie_def, submatrixIdentity_2, ((connInProof_4 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [SubringIsHomogeneousOneData]) (hZImpl.triImpl.1 a ha), hmkImpl]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [bkImpl] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, TotalDegreeValuationSubringCondition Z q.2.1 ∈ OptimalSubvarieties.submoduleSubmodule (mk false 𝔫 B L) (TotalDegreeValuationSubringCondition Z p.2.1) := fun p hp q hq => by
    rw [(((leastLie g r _ (hc p hp).1).2.2.1 _ (hNormalIdentity p hp).2.1 hww).2.2.2 (hNormalIdentity p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, a4Impl⟩ := hc q hq
    obtain ⟨-, b2Impl, b3Impl, b4Impl⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := hZImpl.aevalDistinct q hq p hp
    refine ⟨a1, by rw [a2, b2Impl]; exact hSymIdentity_3 p hp q hq, by rw [a3, b3Impl]; exact d1, ?_⟩
    rw [a4Impl, b4Impl]
    convert Submodule.add_mem _ (matrixIffSubmoduleMatrix d2) (Submodule.smul_mem _ I (matrixIffSubmoduleMatrix d3)) using 1
    ext i j
    simp [matrixInProof_12]
    ring
  obtain ⟨perfectFieldIsLocalRing, gam_3⟩ := perfectFieldResidueField _ d e h S Γ hM.evalEqFderiv hM.conn g Z.toPderivGtCondition 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, hZImpl.triImpl, hSubsetAdjoinIdentity⟩, perfectFieldIsLocalRing, fun γ hγ => ⟨hM.baseVarInProof_4 γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k1Impl, -, k3, -⟩ := ((symInProof_7 g r α hα).2.2.2 _ _ hSubsetAdjoinIdentity).2.2 _ (hc p hp).1
    rw [← hptImpl p hp] at k1Impl k3
    refine ⟨k1Impl (hNormalIdentity p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact k3 ▸ ⟨_, hws p hp q hq, (hptImpl q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨hSymIdentity_4 p hp, fun 𝔪 hm => valuationPrimesMulVecLin _ d e h S Γ hM.evalEqFderiv hM.conn g Z.toPderivGtCondition 𝔫 hn p hp 𝔪
        (by rw [evalIdentityIdentity_13] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact hSymIdentity_3 p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : matrixSymplecticGroup (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, hA0Impl⟩ := (hmkImpl _).1 ((hSubsetAdjoinIdentity (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at hA0Impl
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L hZImpl.canonicalHeights_4 a (hZImpl.triImpl.1 a ha)
      ((spanBound_4 _ d e h S Γ hM.evalEqFderiv hM.conn g Z.toPderivGtCondition).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (mulVecMulVecMulVecSmul (symInProof_7 g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, mulMembership (castMatrix ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * derivationInProof γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, addSubgroupOfInProof_3, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : matrixSymplecticGroup (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have h6Impl : ∀ γ : Γ, (α⁻¹ * derivationInProof γ.1.1 * α)⁻¹ = α⁻¹ * derivationInProof γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, derivationEqOne, Matrix.mul_one, h2])
    simp only [← hA0Impl, h4, h6Impl, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.evalEqFderiv.intermediateFieldAlgebraicNumbers _ hγ p hp, ((exactsSubmoduleIdentity _ _).2 _ ((hM.evalEqFderiv.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : coeffMembership γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg PderivGtCondition.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, mulEqOne_9]
    refine ⟨gam_3 ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := gam_3 (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := derivationEqOne (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, castMatrixMatrix, inv_inv] at h2
    change derivationInProof _ * _ * derivationInProof _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end OptimalSubvarieties.UniformizingMaps
