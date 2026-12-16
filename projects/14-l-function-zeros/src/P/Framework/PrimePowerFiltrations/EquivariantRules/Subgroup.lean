module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section

open Filter Topology

open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory

open RadialMetricAction IsCompleteCAT0

section Cone

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem projBound (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, conePairing z u ≤ conePairing z' u) :
    radius (proj 𝒦 z) ≤ radius (proj 𝒦 z') := by
  obtain ⟨hp, h₁, -⟩ := projIdentity h hc z
  obtain ⟨-, -, h₂', -⟩ := projIdentity h hc z'
  nlinarith [e _ hp, h₂' _ hp, valueNonneg (proj 𝒦 z'),
    (le_abs_self _).trans (matrixLeMul (proj 𝒦 z') (proj 𝒦 z))]

theorem projEqU (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, conePairing z v ≤ conePairing u v) (e' : radius u ^ 2 ≤ conePairing z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := projIdentity h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [integrableOnEqIoi]; linarith [e _ hp, h₂ u hu, matrixIdentity (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem powEqProj (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius z ^ 2 = radius (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [integrableOnEqIoi]; linarith [(projIdentity h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction mixedRenamingGroup X] [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X] {Δ : Type}

def subgroupInProof_23 (Z : MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup :=
  adjoinLeSubmodule (Setoid.ker Z) ⊓ (subgroupEquiv_7 J).subgroupOf (renamingGroup MixedAlphabetIndex)

theorem subgroupIffLoc {Z : MixedSampleSpace → Δ} {J : Finset MixedAlphabetIndex} {g : mixedRenamingGroup} :
    g ∈ subgroupInProof_23 Z J ↔ moveVar g Z = Z ∧ Renaming g.1 J := by
  rw [subgroupInProof_23, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← setoidIff_2]; rfl

theorem subgroupInProof_26 (Z : MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex) : Finite (subgroupInProof_23 Z J) := by
  have := subgroupEquiv_11 J
  exact Finite.of_injective (fun g : subgroupInProof_23 Z J => (⟨g.1.1, (subgroupIffLoc.1 g.2).2⟩ : subgroupEquiv_7 J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def subgroupInProof_79 (Z : MixedSampleSpace → Δ) (I₀ : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup where
  carrier := {g | ∃ J : Finset MixedAlphabetIndex, moveVar g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, hValueEqZero_21, hgJ, hgd⟩ ⟨J', hLieSubalgebraIdentity, hMulIdentity_92, hNatDegreeEqPolynomial⟩ =>
    ⟨J ∪ J', show moveVar g (moveVar h Z) = Z by rw [hLieSubalgebraIdentity, hValueEqZero_21],
      (hgJ.mono Finset.subset_union_left).mul (hMulIdentity_92.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, hNatDegreeEqPolynomial⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.ackMembership ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, hValueEqZero_21, hgJ, hgd⟩ => ⟨J,
    (congrArg (moveVar g⁻¹) hValueEqZero_21).symm.trans (congrArg (moveVar · Z) (inv_mul_cancel g)), hgJ.fderivIdentity, hgd⟩

private theorem projMemC (H : Subgroup mixedRenamingGroup) {C : Set X} (hC : IsClosedConvexNonempty C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : IsClosedConvexNonempty F := (isClosedIdentity_2 (H : Set mixedRenamingGroup)).1.projIdentitySmul (isClosedIdentity_2 (H : Set mixedRenamingGroup)).2
  have hD : IsClosedConvexNonempty D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [isometrySmulClosureEq h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [projIdentity_5 (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (projMembership hF u) h hH]
  rw [← pEqProj hF hfix
    (by simpa [projEqX hD hu] using (lipschitzWithProj hD).dist_le_mul u (proj F u))]
  simpa using projMembership hD (proj F u) 1 H.one_mem

theorem aMembership_9 {I I₀ : Finset MixedAlphabetIndex} (hd : Disjoint I I₀) {Z : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) {y : X} (hy : RenamingDisjointCondition I y) {A : Set X} (hA : IsClosedConvexNonempty A)
    (h : ∀ (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex), moveVar g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    projFixedByStabilizer Z y ∈ A := by
  rw [← projLoc hd hZImpl hy]
  convert projMemC (subgroupInProof_79 Z I₀) hA fun g ⟨J, hValueEqZero_21, hgJ, hgd⟩ => h g J hValueEqZero_21 hgJ hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, hValueEqZero_21, hgJ, hgd⟩ => hz g J hValueEqZero_21 hgJ hgd,
    fun hz g J hValueEqZero_21 hgJ hgd => hz g ⟨J, hValueEqZero_21, hgJ, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {I I' : Finset MixedAlphabetIndex}

theorem distIdentity_112 {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y)
    (hy' : StepIntegrableCondition W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (distIdentity_21 (B := ⟨1, I⟩) hN (by simpa [FamElimInrDepNilData.subringInProof_3] using hx) (by simpa [FamElimInrDepNilData.subalgebraMvPolynomial] using hy)
    (by simpa [FamElimInrDepNilData.subalgebraMvPolynomial] using hy')).1

theorem matrixBound_166 {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y)
    (u : W.M.F) : IsClosedConvexNonempty {w | StepIntegrableCondition W I w ∧ conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ w) u} := by
  have hK := (isClosedInProof_5 (W := W) I).1.projIdentitySmul (isClosedInProof_5 I).2
  refine ⟨(isClosedInProof_5 I).2.inter (isClosed_le continuous_const (continuousGtMatrix.comp
    ((continuousGt.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ geodesicPoint w w' t = geodesicPoint (x ⊞₂ w) (x ⊞₂ w') t := pIdentity ht
    (by rw [distIdentity_112 hN hx hw.1 hg, distIdentity_112 hN hx hw.1 hw'.1, distIdentity_13 w w' ht])
    (by rw [distIdentity_112 hN hx hg hw'.1, distIdentity_112 hN hx hw.1 hw'.1, distIdentity_16 w w' ht])
  have := matrixInProof_147 u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [matrixIdentity u (x ⊞₂ w), matrixIdentity u (x ⊞₂ w'), matrixIdentity u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem matrixBound_100 (hd : Disjoint I I') {Z' : MixedSampleSpace → Δ} (hZ' : DependsOn Z' (I' : Set MixedAlphabetIndex))
    {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y)
    (hu : ∀ (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex), moveVar g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ projFixedByStabilizer Z' y) u := by
  have hy' : StepIntegrableCondition W I y := hy.existsMvPolynomialAeval hd
  refine (aMembership_9 hd.symm hZ' hy (matrixBound_166 hN hx hy' u) fun g J hg hJImpl hJI =>
    ⟨hy'.g hJImpl hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J hJImpl hJI.symm, ← hu g J hg hJImpl hJI, ← isometrySmulLipschitzWithEq, matrixIdentity_11]

theorem projMatrixEqPolynomialIff_2 (hd : Disjoint I I') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (hy : RenamingDisjointCondition I' y) : projMatrix I (x ⊞₂ y) = x ⊞₂ polynomialIff y := by
  obtain ⟨hp, hyp, -⟩ := projIdentity (isClosedInProof_2 (X := W.M.F)).1 isClosedInProof_2.2 y
  have hp' : RenamingDisjointCondition ∅ (polynomialIff y) := fun g _ _ _ => hp g
  have h0 := matrixEqZero_6 (Finset.disjoint_empty_right I) hN hx hp'
  refine projEqU (isClosedInProof I).1 (isClosedInProof I).2
    ((isClosedInProof I).1.box _ hx _ fun g J hJImpl _ => hp g) (fun v hvImpl => ?_) ?_
  · simpa [polynomialIffIdentity_2] using matrixBound_100 (Z' := fun _ : MixedSampleSpace => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ hJImpl hJI => hvImpl g J hJImpl hJI.symm
  · have := matrixBound (x ⊞₂ polynomialIff y) x y; have := matrixBound x x (polynomialIff y); have := matrixBound y x (polynomialIff y)
    rw [powEqMatrix, h0, matrixIdentity (x ⊞₂ polynomialIff y) x, matrixIdentity (x ⊞₂ polynomialIff y) y,
      matrixIdentity (x ⊞₂ y)] at *
    rw [matrixEqPow, h0] at *
    linarith [matrixEqZero_6 hd hN hx hy, matrixIdentity y x, show conePairing y (polynomialIff y) = radius (polynomialIff y) ^ 2 from hyp]

end ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory
