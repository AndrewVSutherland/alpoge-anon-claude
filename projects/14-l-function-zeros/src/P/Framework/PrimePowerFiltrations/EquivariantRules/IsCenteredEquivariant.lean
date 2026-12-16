module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 DependsOnIndATheory

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ Γ' Δ' : Type}

def IndepDistCondition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (MixedSampleSpace → Γ) → W.M.F) (Z : MixedSampleSpace → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, IsUniformLocal E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

def DistSubmoduleCondition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (MixedSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (MixedSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

structure IsCenteredEquivariant [Fintype Γ] (x : (MixedSampleSpace → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  isCentered : ∀ E, IsUniformLocal E → IsPolarToInvariants (x E)

private theorem matrixBound_271 (x y x' y' : W.M.F) :
    conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := matrixBound (x ⊞₂ y) x' y'
  have h2 := matrixBound x' x y
  have h3 := matrixBound y' x y
  rw [matrixIdentity (x ⊞₂ y) x', matrixIdentity (x ⊞₂ y) y'] at h1
  linarith [matrixIdentity x' x, matrixIdentity x' y, matrixIdentity y' x, matrixIdentity y' y]

private theorem matrixCondition_80 : IsPolarToInvariants (0 : W.M.F) := fun p _ => by simp [conePairing, radius, dist_comm]

private theorem locEqZ_4 {Γ : Type} {Z : MixedSampleSpace → Γ} {I I' : Finset MixedAlphabetIndex} {g : mixedRenamingGroup}
    (hZImpl : DependsOn Z ↑I) (hg : Renaming (↑g) I') (disjointInProof_23 : Disjoint I I') : moveVar g Z = Z := by
  funext ω
  refine hZImpl fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm MixedSampleSpace).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp disjointInProof_23 hi⟩).symm

private theorem submoduleMatrixEqDist {Γ : Type} (Z : MixedSampleSpace → Γ) (y : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z y) ∧ conePairing y
    (projFixedByStabilizer Z y) = radius (projFixedByStabilizer Z y) ^ 2 ∧ radius y ^ 2 = radius (projFixedByStabilizer Z y) ^ 2 + dist y (projFixedByStabilizer Z y) ^ 2 :=
  have h := projIdentity (submoduleMatrixIsClosed (X := W.M.F) Z).1 (submoduleMatrixIsClosed Z).2 y
  ⟨h.1, h.2.1, DependsOnIndATheory.powEqProj (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 y⟩

private theorem mulActionFixedPoints_2 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsCompleteCAT0.IsClosedConvexNonempty {p : W.M.F | IsFixedByStabilizer Z p} :=
  SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2

private theorem decInProof {α β : Type} {X : MixedSampleSpace → α} {Y : MixedSampleSpace → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : IsDeterminedBy X Y := fun ω ω' e => by rw [h, h, e]

private theorem distDistNonnegEq [W.IsDense] [Fintype Γ] {x y : (MixedSampleSpace → Γ) → W.M.F}
    (hx : Eqv x) (hy : IsCenteredEquivariant y)
    {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : DependsOnIndATheory.LeadInlCarrier A D Z) {z : W.M.F} (hz : IsFixedByStabilizer Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.elimInProof h.indA h.valueEqZero_69).2
  have hxA := IsFixedByStabilizer.mono (Eqv.aevalEqU hx h.indAInProof) (DependsOnIndATheory.submoduleInjective A Z)
  have hzAImpl := IsFixedByStabilizer.mono hz (DependsOnIndATheory.submoduleInjective_2 A Z)
  have c := fun {u v : W.M.F} (hu : IsFixedByStabilizer (pairVariables A Z) u) (hvImpl : IsFixedByStabilizer (pairVariables A Z) v) =>
    (distIdentity_3 hind (hy.isCentered D h.indAInProof_2) (Eqv.aevalEqU hy.eqv h.indAInProof_2) hu hvImpl).2
  exact ⟨by rw [c hxA hzAImpl, boxMidIdentityEq (y D)], by rw [boxMidIdentityEq (x A) z, c hzAImpl hxA, boxMidIdentityEq _ (x A)]⟩

private theorem dsimpHm [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) (hxy : DistSubmoduleCondition a x y) {Z : MixedSampleSpace → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : IsFixedByStabilizer Z z) (hyz : IndepDistCondition b y Z f z) : IndepDistCondition (2 * a + 2 * b) x Z f z := by
  intro E hE hEZ
  obtain ⟨D, hD⟩ := DependsOnIndATheory.qEqZero hE hEZ
  have hyDImpl := hyz D hD.indAInProof_2 hD.valueEqZero_69
  have hm := DependsOnIndATheory.LeadInlCarrier.left hD fun p => -p.1
  have hp := DependsOnIndATheory.LeadInlCarrier.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := DependsOnIndATheory.LeadInlCarrier.right hm f
  have hp' := DependsOnIndATheory.LeadInlCarrier.right hp f
  have s1 := hxy _ D (DependsOnIndATheory.LeadInlCarrier.valuationIdentity_2 hm)
  have s3Impl := hxy _ _ (DependsOnIndATheory.LeadInlCarrier.valuationIdentity_2 hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 s3Impl
  set matrixInProof_97 : MixedSampleSpace → Γ := fun ω => E ω + -D ω
  set CoeffSupportCondition : MixedSampleSpace → Γ := fun ω => E ω + f (Z ω)
  set D' : MixedSampleSpace → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : DependsOnIndATheory.LeadInlCarrier A D'' Z) => distDistNonnegEq hx hy h hz
  have d1 := distBound (x CoeffSupportCondition) (y D ⊞₂ z) (x CoeffSupportCondition) (y D' ⊞₂ z)
  have d2 := distBound (x CoeffSupportCondition ⊞₂ y D') z (x matrixInProof_97 ⊞₂ y D') z
  have d3 := distBound (x matrixInProof_97) (y D' ⊞₂ z) (x matrixInProof_97) (y D ⊞₂ z)
  have mulLePow := distBound (x matrixInProof_97 ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at mulLePow
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 mulLePow
  have hEIdentity_2 := IsFixedByStabilizer.mono hz (DependsOnIndATheory.submoduleInjective_2 E Z)
  have hxE := IsFixedByStabilizer.mono (Eqv.aevalEqU hx hE) (DependsOnIndATheory.submoduleInjective E Z)
  have hxF := IsFixedByStabilizer.mono (Eqv.aevalEqU hx hp.indAInProof)
    (DependsOnIndATheory.dependsOnGt (fun p : Γ × Δ => p.1 + f p.2) (pairVariables E Z))
  rw [← (distIdentity_3 (Indep.elimInProof hD.indA hD.valueEqZero_69).2 (hy.isCentered D hD.indAInProof_2)
    (Eqv.aevalEqU hy.eqv hD.indAInProof_2) (fun g hg => by rw [isometrySmulLipschitzWithEq, hxF g hg, hEIdentity_2 g hg])
    (fun g hg => by rw [isometrySmulLipschitzWithEq, hxE g hg, hEIdentity_2 g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x CoeffSupportCondition ⊞₂ z)) (y D' ⊞₂ (x matrixInProof_97 ⊞₂ z)) (y D ⊞₂ (x matrixInProof_97 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x CoeffSupportCondition ⊞₂ z)) (y D' ⊞₂ (x CoeffSupportCondition ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x matrixInProof_97 ⊞₂ y D) (x E ⊞₂ y D)]

private theorem zModGt_29 [Fintype Γ] (ϱ : NNReal) : IsCenteredEquivariant fun E : MixedSampleSpace → Γ => ϱ • entropyFiltration W E :=
  ⟨fun g E hE => by rw [smul_comm, eqvSubmodule g E hE], fun E hE p hp => by
    rw [matrixIdentity_4]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (matrixCondition hE.1 p hp)⟩

private theorem submoduleInProof_632 [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : MixedSampleSpace → Δ} (κ : Δ → Γ) :
    IndepDistCondition 0 (fun E : MixedSampleSpace → Γ => ϱ • entropyFiltration W E) Z κ (ϱ • entropyFiltration W Z) := by
  intro D hD extInProof_22
  have hfunImpl := DependsOnIndATheory.dependsOnGt (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pairVariables D Z)
  have hElimIdentity_6 := DependsOnIndATheory.dependsOnGt (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (pairVariables (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at hfunImpl hElimIdentity_6
  rw [← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (DependsOnIndATheory.shift hD extInProof_22 κ).2).1,
    ← (entropyFiltration_pair_and_orthogonal_of_indep extInProof_22).1, leAntisymmSetoidBoundEq (W := W) hfunImpl hElimIdentity_6, dist_self]

variable [W.IsDense]

theorem distBound_140 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (hZ' : DependsOn Z' (I' : Set MixedAlphabetIndex)) {x y : W.M.F}
    (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y) (hN : IsPolarToInvariants x) (hN₀ : IsPolarToInvariants (projFixedByStabilizer Z x)) :
    dist (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) (projFixedByStabilizer Z x ⊞₂ projFixedByStabilizer Z' y) ^ 2 ≤
      2 * dist x (projFixedByStabilizer Z x) * radius (polynomialIff (projFixedByStabilizer Z' y)) := by
  obtain ⟨hxF, hEqv_9, hxn⟩ := submoduleMatrixEqDist Z x
  obtain ⟨nonnegativeGt, hNonnegativeGt, -⟩ := submoduleMatrixEqDist Z' y
  set x₀ := projFixedByStabilizer Z x
  set y₀ := projFixedByStabilizer Z' y
  set p := projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y₀)
  have hEqv : RenamingDisjointCondition I x₀ := projIdentityRenamingZIdentity hZImpl x
  have hHZIdentity_2 : RenamingDisjointCondition I' y₀ := projIdentityRenamingZIdentity hZ' y
  have e1 : conePairing x y₀ = 0 := matrixEqZero_6 hd hN hx hHZIdentity_2
  have e2 : conePairing x₀ y₀ = 0 := matrixEqZero_6 hd hN₀ hEqv hHZIdentity_2
  have e3Impl : conePairing y x₀ = 0 := by rw [matrixIdentity]; exact matrixEqZero_6 hd hN₀ hEqv hy
  obtain ⟨hc, hclImpl⟩ := submoduleMatrixIsClosed (X := W.M.F) (pairVariables Z Z')
  have hu : IsFixedByStabilizer (pairVariables Z Z') (x₀ ⊞₂ y₀) := hc.box _ (IsFixedByStabilizer.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (IsFixedByStabilizer.mono nonnegativeGt fun _ _ h => congrArg Prod.snd h)
  have hA : radius (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) ≤ radius p :=
    DependsOnIndATheory.projBound hc hclImpl fun v hvImpl => DependsOnIndATheory.matrixBound_100 hd hZ' hN hx hy
      fun g J hg' hg hJImpl => hvImpl g (by
        show (fun ω => (moveVar g Z ω, moveVar g Z' ω)) = pairVariables Z Z'
        rw [locEqZ_4 hZImpl hg hJImpl.symm, hg'])
  have hC : dist x x₀ - radius (polynomialIff y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨hCIdentity_3, hIsClosed⟩ := isClosedInProof (X := W.M.F) I
    have h1 : dist (projMatrix I (x ⊞₂ y₀)) (projMatrix I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [projMatrix] using (IsCompleteCAT0.lipschitzWithProj (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hCIdentity_3 hIsClosed)).dist_le_mul _ p
    have hpF : IsFixedByStabilizer (pairVariables Z Z') p := (projIdentity hc hclImpl _).1
    rw [DependsOnIndATheory.projMatrixEqPolynomialIff_2 hd hN hx hHZIdentity_2, projMatrixIdentity hd hZImpl hZ' hpF] at h1
    obtain ⟨submoduleMatrix_215, hEqv_10⟩ := submoduleMatrixIsClosed (X := W.M.F) Z
    have hminImpl : dist x x₀ ^ 2 + dist x₀ (projFixedByStabilizer Z p) ^ 2 ≤ dist x (projFixedByStabilizer Z p) ^ 2 :=
      (IsCompleteCAT0.projLeDist (SmulBoxSpanDisjointUnionRightData.projIdentitySmul submoduleMatrix_215 hEqv_10) x).2 _ (submoduleMatrixEqDist Z p).1
    have htriImpl := dist_triangle x (x ⊞₂ polynomialIff y₀) (projFixedByStabilizer Z p)
    rw [RadialMetricAction.distIdentity_4] at htriImpl
    nlinarith [sq_nonneg (dist x₀ (projFixedByStabilizer Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := projFixedByStabilizer Z p)]
  have hB : radius p ^ 2 ≤ radius x₀ ^ 2 + radius y₀ ^ 2 + 2 * dist x x₀ * radius (polynomialIff y₀) := by
    have hw : radius (x ⊞₂ y₀) ^ 2 = radius p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      DependsOnIndATheory.powEqProj hc hclImpl _
    rw [powEqMatrix, e1, hxn] at hw
    rcases le_total (dist x x₀) (radius (polynomialIff y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), valueNonneg (polynomialIff y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) ^ 2 ≤ radius (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * conePairing (x ⊞₂ y) (x₀ ⊞₂ y₀) - radius (x₀ ⊞₂ y₀) ^ 2) :=
    (projIdentity hc hclImpl (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := matrixBound_271 x y x₀ y₀
  rw [hEqv_9, e1, e3Impl, hNonnegativeGt] at hip
  have hunImpl : radius (x₀ ⊞₂ y₀) ^ 2 = radius x₀ ^ 2 + radius y₀ ^ 2 := by rw [powEqMatrix, e2]; ring
  have hA2 := pow_le_pow_left₀ (valueNonneg _) hA 2
  rw [dist_comm]
  nlinarith

theorem distBound_55 {Z₁ : MixedSampleSpace → Γ'} {Z₂ : MixedSampleSpace → Δ'} (h : Indep Z₁ Z₂) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : IsDeterminedBy Z Z₁) (hZ' : IsDeterminedBy Z' Z₂) {x y : W.M.F} (hx : IsFixedByStabilizer Z₁ x) (hy : IsFixedByStabilizer Z₂ y) (hN : IsPolarToInvariants x)
    (hN₀ : IsPolarToInvariants (projFixedByStabilizer Z x)) : dist (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) (projFixedByStabilizer Z x ⊞₂ projFixedByStabilizer Z' y) ^ 2 ≤ 2 * dist x
    (projFixedByStabilizer Z x) * radius (polynomialIff (projFixedByStabilizer Z' y)) := by
  obtain ⟨g, I, I', disjointInProof_23, hI, hI'⟩ := DependsOnIndATheory.pairwiseGtDisjoint h
  have e : ∀ {Γ : Type} (Z : MixedSampleSpace → Γ) (u : W.M.F), projFixedByStabilizer (moveVar g Z) (g • u) = g • projFixedByStabilizer Z u :=
    fun Z u => (locIdentity_3 g Z u).symm
  have h := distBound_140 (Z := moveVar g Z) (Z' := moveVar g Z') disjointInProof_23
    (DependsOnIndATheory.dependsOnInProof_6 hI fun _ _ h => hZImpl _ _ h)
    (DependsOnIndATheory.dependsOnInProof_6 hI' fun _ _ h => hZ' _ _ h)
    ((IsFixedByStabilizer.smul hx g).renamingZIdentity hI) ((IsFixedByStabilizer.smul hy g).renamingZIdentity hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← isometrySmulLipschitzWithEq, show pairVariables (moveVar g Z) (moveVar g Z') = moveVar g (pairVariables Z Z') from rfl, e, e, e, ← isometrySmulLipschitzWithEq,
    (polynomialIffIdentity _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem distBoundUIdentityEq {Z₁ : MixedSampleSpace → Γ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'} (h : Indep Z₁ Z₃)
    (hZImpl : IsDeterminedBy Z Z₃) {x₁ u : W.M.F}
    (n₁ : IsPolarToInvariants x₁) (f₁ : IsFixedByStabilizer Z₁ x₁) (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer (pairVariables Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ projFixedByStabilizer Z u := by
  have hself : projFixedByStabilizer Z₁ x₁ = x₁ := IsCompleteCAT0.projEqX
      (SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed Z₁).1 (submoduleMatrixIsClosed Z₁).2) f₁
  have h := distBound_55 h (fun _ _ h => h) hZImpl f₁ hu n₁ (by rw [hself]; exact n₁)
  rw [hself, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem projectionToBaseCongrMatrixEq {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'} (h : Indep Z₂ Z₃) (hZImpl : IsDeterminedBy Z Z₃)
    {x₂ u : W.M.F} (n₂ : IsPolarToInvariants x₂) (f₂ : IsFixedByStabilizer Z₂ x₂) (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer Z (x₂ ⊞₂ u) = projFixedByStabilizer Z u := by
  refine projectionToBase_congr (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 fun v hvImpl => ?_
  have h' := (distIdentity_2 h n₂ matrixCondition_80 (by rw [boxEqTop]; exact n₂) f₂ (fun g _ => valueEqZero_4 g) hu
    (IsFixedByStabilizer.mono hvImpl hZImpl)).2.1
  rwa [xIdentity, show conePairing x₂ (0 : W.M.F) = 0 by simp [conePairing, radius], zero_add] at h'

theorem boxMonoEq {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'}
    (h₁ : Indep Z₁ (pairVariables Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (hZImpl : IsDeterminedBy Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : IsPolarToInvariants x₁) (f₁ : IsFixedByStabilizer Z₁ x₁) (n₂ : IsPolarToInvariants x₂) (f₂ : IsFixedByStabilizer Z₂ x₂) (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer (pairVariables Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ projFixedByStabilizer Z u := by
  have hfix : IsFixedByStabilizer (pairVariables Z₂ Z₃) (x₂ ⊞₂ u) :=
    (submoduleMatrixIsClosed (pairVariables Z₂ Z₃)).1.box _ (IsFixedByStabilizer.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (IsFixedByStabilizer.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [distBoundUIdentityEq h₁ (fun _ _ h => hZImpl _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    projectionToBaseCongrMatrixEq h₂ hZImpl n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem valuationIffComap {x y : (MixedSampleSpace → Γ) → W.M.F} : Le x y ↔ DistSubmoduleCondition 0 x y := by
  unfold Le DistSubmoduleCondition; simp only [dist_le_zero]

omit [W.IsDense] in
theorem iffHEIndepIff {δ : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} : DistSubmoduleCondition δ x y ↔ ∀ E', IsUniformLocal E' → IndepDistCondition δ x E'
    id (y E') := by
  exact ⟨fun h E' hEImpl E hE hind => h E E' (indepIff.2 ⟨hE, hEImpl, hind⟩), fun h E E' hEE =>
    have ⟨hE, hEImpl, hind⟩ := indepIff.1 hEE
    h E' hEImpl E hE hind⟩

omit [W.IsDense] in
theorem hEHi {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : IsFixedByStabilizer Z y) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : IndepDistCondition δ x Z f y := by
  intro E' hEImpl hHEZMod
  obtain ⟨g, rfl, hValueEqZero_21⟩ := DependsOnIndATheory.algebraicNumbersEqConj hE hEImpl hi hHEZMod
  have hvImpl : moveVar g (fun ω => E ω + f (Z ω)) = fun ω => moveVar g E ω + f (Z ω) := by
    conv_rhs => rw [← hValueEqZero_21]
    rfl
  rwa [← hvImpl, ← hx g _ (DependsOnIndATheory.shift hE hi f).1, ← hx g E hE, ← hy g hValueEqZero_21,
    ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (MixedSampleSpace → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity, h E E' hu]

omit [W.IsDense] in
theorem submoduleInProof_68 : Le (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) (entropyFiltration W) := by
  intro E E' hu
  obtain ⟨hE, -, hIndepIdentity_2⟩ := indepIff.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (DependsOnIndATheory.shift hE hIndepIdentity_2 id).2
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep hs).1, ← (entropyFiltration_pair_and_orthogonal_of_indep hIndepIdentity_2).1]
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [pairVariables, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem submoduleInProof_64 : IsCenteredEquivariant (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) := by
  exact ⟨eqvSubmodule, fun _ hE => matrixCondition hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.valuationLeSize {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal (pairVariables E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, hEImpl, hIndepIdentity_2⟩ := indepIff.1 hE
    have hs := DependsOnIndATheory.shift hE hIndepIdentity_2 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (indepIff.2 ⟨hs.1, hEImpl, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem IndepDistCondition.box {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') (h : IndepDistCondition δ x Z f y) : IndepDistCondition δ x Z f (y ⊞₂ y') := by
  intro E hE hEZ
  have hs := DependsOnIndATheory.shift hE hEZ f
  rw [(distIdentity_3 hs.2 (hx.isCentered _ hs.1) (Eqv.aevalEqU hx.eqv hs.1) hy hy').2,
    (distIdentity_3 hEZ (hx.isCentered E hE) (Eqv.aevalEqU hx.eqv hE) hy hy').2]
  exact (RadialMetricAction.distBound _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hEZ)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.existsAddOfLeAddIdentityGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ realInProof_38 : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E)
    (hLamBound_3 : ϱ ≤ realInProof_38) : Le x fun E => realInProof_38 • entropyFiltration W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, realInProof_38 = ϱ + t := ⟨realInProof_38 - ϱ, (add_tsub_cancel_of_le hLamBound_3).symm⟩
  rw [← addIdentity_28, ← addIdentity_28]
  exact congrArg (· ⊞₂ (t • entropyFiltration W E')) (h E E' hu)

theorem matrixNonneg {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (hf : Le x x) {E : MixedSampleSpace → Γ}
    (hE : IsUniformLocal E) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, hDi⟩ := isRatLeSqrt Γ (Loc.evalEqZero hE.1 (ExportDependsOnTheory.locSubmoduleSize I))
  have hs := DependsOnIndATheory.shift hD hDi fun p => p.1
  have hle := hf E D (indepIff.2 ⟨hE, hD, Indep.symm (DependsOnIndATheory.indepInProof_14 hDi)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have hlowImpl := RadialMetricAction.matrixBound u (x fun ω => D ω + E ω) (x D)
  rw [RadialMetricAction.matrixIdentity u, RadialMetricAction.matrixIdentity u, matrixEqZero_3 (DependsOnIndATheory.indepInProof_13 hs.2)
      (hx.isCentered _ hs.1) (Eqv.aevalEqU hx.eqv hs.1) hI, matrixEqZero_3
      (DependsOnIndATheory.indepInProof_13 hDi) (hx.isCentered D hD) (Eqv.aevalEqU hx.eqv hD) hI, hle,
    RadialMetricAction.boxMidIdentityEq] at hlowImpl
  have hprodImpl := (distIdentity_2 hDi (hx.isCentered D hD) matrixCondition_80
    (by rw [RadialMetricAction.boxEqTop]; exact hx.isCentered D hD) (Eqv.aevalEqU hx.eqv hD)
    (fun g _ => valueEqZero_4 g)
    (IsFixedByStabilizer.mono (Eqv.aevalEqU hx.eqv hE) (DependsOnIndATheory.submoduleInjective E (submoduleSize I)))
    (IsFixedByStabilizer.mono hI (DependsOnIndATheory.submoduleInjective_2 E (submoduleSize I)))).2.1
  rw [RadialMetricAction.xIdentity, RadialMetricAction.matrixEqZero, zero_add, RadialMetricAction.matrixIdentity] at hprodImpl
  linarith [RadialMetricAction.matrixIdentity ((x D) ⊞₂ (x E)) u]

theorem distBoundMove {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
    {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (κ : Δ → Γ) : IndepDistCondition (2 * δ) x Z κ (ϱ • entropyFiltration W Z) := by
  simpa using dsimpHm hx (zModGt_29 ϱ) h
    (fun g hg => by rw [smul_comm, submoduleMatrix_3 hZImpl g hg]) (submoduleInProof_632 ϱ κ)

theorem addIdentity_10 {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E)
    {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • entropyFiltration W Z = x E ⊞₂ ϱ • entropyFiltration W Z := by
  simpa using distBoundMove hx (valuationIffComap.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem subringInProof_7 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) (h : Le x y) {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : IsFixedByStabilizer Z z) (h' : IndepDistCondition 0 y Z f z) : IndepDistCondition 0 x Z f z := by
  simpa using dsimpHm hx hy (valuationIffComap.1 h) hz h'

theorem Le.trans {x y z : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine valuationIffComap.2 (iffHEIndepIff.2 fun E hE => ?_)
  simpa using dsimpHm hx hy (valuationIffComap.1 h) (Eqv.aevalEqU hz hE) (iffHEIndepIff.1 (valuationIffComap.1 h') E hE)

theorem distLeAdd {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
    {E₁ E₂ : MixedSampleSpace → Γ} (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (pairVariables E₁ E₂) := Loc.evalEqZero h₁.1 h₂.1
  obtain ⟨A, hA, setInProof_2⟩ := isRatLeSqrt Γ hPl
  have hIndepIdentity_12 := Indep.mvPolynomialDvdAeval hA setInProof_2 fun p => Equiv.subLeft p.1
  have hPowBound_73 : IsUniformLocal fun ω => E₁ ω - A ω := hIndepIdentity_12.1
  have hPowBound_75 : IsUniformLocal fun ω => E₂ ω - A ω := (Indep.mvPolynomialDvdAeval hA setInProof_2 fun p => Equiv.subLeft p.2).1
  have hstepImpl : ∀ {E : MixedSampleSpace → Γ}, IsUniformLocal E → Indep A E →
      dist (x E ⊞₂ ϱ • entropyFiltration W fun ω => E ω - A ω) (x A ⊞₂ ϱ • entropyFiltration W fun ω => E ω - A ω) ≤ δ := by
    intro E hE hMulLeExp_5
    have h := h A (fun ω => E ω - A ω) <| IsUniformLocal.comp (indepIff.2
      ⟨hA, hE, hMulLeExp_5⟩) (uniqueApplySymmApply ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • entropyFiltration W fun ω => E₁ ω - A ω
  set c₂ := ϱ • entropyFiltration W fun ω => E₂ ω - A ω
  have hcancelImpl : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [boxMidIdentityEq (x E₁), boxMidIdentityEq (x E₂)]
    exact (distIdentity_3 hIndepIdentity_12.2 ((zModGt_29 ϱ).isCentered _ hPowBound_73)
      (fun g hg => by rw [smul_comm, submoduleMatrix_3 hPowBound_73.1 g hg]) (IsFixedByStabilizer.mono (Eqv.aevalEqU hx h₁)
      (DependsOnIndATheory.submoduleInjective E₁ E₂)) (IsFixedByStabilizer.mono (Eqv.aevalEqU hx h₂) (DependsOnIndATheory.submoduleInjective_2 E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : MixedSampleSpace → Γ}, Loc Y →
      IsDeterminedBy (pairVariables (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (pairVariables Y fun ω => E₁ ω - E₂ ω) →
      H (pairVariables (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (logIdentityCardBoundLe (Loc.evalEqZero hY hVl) hf).trans (addBound_24 hY hVl)
  have hb₁ := hbound hPowBound_75.1 <| decInProof (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound hPowBound_73.1 <| decInProof (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [dist_smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) hPowBound_73.1 hPowBound_75.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, distBound (x A) c₁ (x A) c₂, distBound (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), hstepImpl h₁ (DependsOnIndATheory.indepInProof_14 setInProof_2),
    hstepImpl h₂ (DependsOnIndATheory.indepInProof_13 setInProof_2)]

theorem powLeMatrix {δ : ℝ} {q : (MixedSampleSpace → Γ) → W.M.F} (hq : IsCenteredEquivariant q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • entropyFiltration W E) {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {f : Δ → Γ} (hf : IsUniformLocal (f ∘ Z))
    {y : W.M.F} (hy : IsFixedByStabilizer Z y) (h' : IndepDistCondition δ q Z f y) : radius (q (f ∘ Z)) ^ 2 - δ * radius
    (q (f ∘ Z)) ≤ conePairing (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := hZImpl
  obtain ⟨E, J, hIJ, hE, hB⟩ := finsuppIdentity Γ I
  have hELeJ := ExportDependsOnTheory.dependsOnInProof_2 hB
  have hEZ : Indep E Z := indepInProof hELeJ hI hIJ.symm
  have hS := DependsOnIndATheory.shift hE hEZ f
  have hqV := IsFixedByStabilizer.mono (Eqv.aevalEqU hq.eqv hf) (DependsOnIndATheory.dependsOnGt f Z)
  have h₁ := (matrixLeDist (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE hEZ) (valueNonneg _))
  have h₂ := matrixBound (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [matrixEqPow, matrixEqZero_3 hS.2 (hq.isCentered _ hS.1) (Eqv.aevalEqU hq.eqv hS.1) hy, add_zero] at h₂
  have hzInProof : Indep (f ∘ Z) E := Indep.symm (Indep.mono hEZ
    (DependsOnIndATheory.submoduleInjectiveSubmodule E) (DependsOnIndATheory.dependsOnGt f Z))
  have hshift := h (f ∘ Z) E (indepIff.2 ⟨hf, hE, hzInProof⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := FamElimInrDepNilData.topInProof (W := W) (FamElimInrDepNilData.cardLeMul J)
  have hTopIdentity_44 := FamElimInrDepNilData.topInProof_3 (W := W) (B := FamElimInrDepNilData.cardLeMul J) (show RenamingDisjointCondition J ((1 : mixedRenamingGroup)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.aevalEqU hq.eqv hE).renamingZIdentity hELeJ)
  have hSubmoduleMatrixTop : ∀ {w : W.M.F}, IsFixedByStabilizer Z w → (FamElimInrDepNilData.top W (FamElimInrDepNilData.cardLeMul J)).PairingsCancelOnSteps
      (FamElimInrDepNilData.existsCharZeroIsAlgClosed W (FamElimInrDepNilData.cardLeMul J)) w :=
    fun hw => FamElimInrDepNilData.lamInProof_4 (show StepIntegrableCondition W J ((1 : mixedRenamingGroup)⁻¹ • _) by
      rw [inv_one, one_smul]; exact RenamingDisjointCondition.existsMvPolynomialAeval (hw.renamingZIdentity hI) hIJ.symm)
  have haddImpl := (hO.smul ϱ).matrixBound
    ((hO.smul ϱ).iffStepAddComm.2 ((hO.iffStepAddComm.1 (hSubmoduleMatrixTop hqV)).stepCondition ϱ))
    ((hO.smul ϱ).iffStepAddComm.2 ((hO.iffStepAddComm.1
        (hO.stepInProof hTopIdentity_44 (hSubmoduleMatrixTop hy))).stepCondition ϱ))
  rw [FamElimInrDepNilData.Is.top hB] at haddImpl
  have h₃ := matrixBound (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • entropyFiltration W E)
  rw [hshift, haddImpl] at h₃
  have hprodImpl := (distIdentity_2 hEZ (hq.isCentered E hE) (fun p _ => by simp [conePairing, radius, dist_comm])
    (by rw [boxEqTop]; exact hq.isCentered E hE) (Eqv.aevalEqU hq.eqv hE)
    (isClosedIdentity_2 (X := W.M.F) {g | moveVar g E = E}).1.zero hy hqV).2.1
  rw [xIdentity, show conePairing (q E) (0 : W.M.F) = 0 by simp [conePairing, radius]] at hprodImpl
  rw [DependsOnIndATheory.conjHEEq hq.eqv hS.1 hf, matrixIdentity _ (q E ⊞₂ y)] at *
  rw [matrixIdentity (q (f ∘ Z))]
  linarith

theorem polynomialIffBound {δ : ℝ} {y q : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (hq : IsCenteredEquivariant q) (h : DistSubmoduleCondition δ y q)
    {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) : radius (y E) ≤ radius (q E) + radius (polynomialIff (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', hEImpl, hHEHi⟩ := isRatLeSqrt Γ hE.1
  have hIndepIdentity_2 := Indep.symm hHEHi
  have hS := DependsOnIndATheory.shift hE hIndepIdentity_2 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (DependsOnIndATheory.shift hEImpl hHEHi fun c => c).2
  have hd := h E E' (indepIff.2 ⟨hE, hEImpl, hIndepIdentity_2⟩)
  set F : MixedSampleSpace → Γ := fun ω => E ω + E' ω
  have hNatDegreeBound := hq.isCentered E' hEImpl
  have hCardIdentity_5 := Eqv.aevalEqU hq.eqv hEImpl
  have hdrop : ∀ {G : MixedSampleSpace → Γ}, Indep E' G → IsFixedByStabilizer G (y G) → projFixedByStabilizer G (y G ⊞₂ q E') = y G :=
    fun hG hPowEqAeval => by
      rw [boxMidIdentityEq, projectionToBaseCongrMatrixEq hG (DependsOnIndATheory.submoduleInjectiveSubmodule _) hNatDegreeBound hCardIdentity_5 hPowEqAeval]
      exact IsCompleteCAT0.projEqX (mulActionFixedPoints_2 _) hPowEqAeval
  have hK₀ : SmulBoxSpanDisjointUnionRightData {p : W.M.F | IsRenamingInvariant p} ∧ IsClosed {p : W.M.F | IsRenamingInvariant p} := by
    simpa [IsRenamingInvariant] using isClosedIdentity_2 (X := W.M.F) Set.univ
  have hK₁ := isClosedIdentity_2 (X := W.M.F) {g | moveVar g E = E}
  have hK₂ := isClosedIdentity_2 (X := W.M.F) {g | moveVar g F = F}
  have hNeInProof_9 := starIdentity hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v hvImpl => by
      change projFixedByStabilizer E v ∈ {p : W.M.F | IsRenamingInvariant p}
      rw [polynomialIffIdentity_4 (Z' := F) (Indep.symm hS') hvImpl]
      exact IsCompleteCAT0.projMembership (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change radius (projFixedByStabilizer E (y E ⊞₂ q E')) ^ 2 + radius (projFixedByStabilizer F (y E ⊞₂ q E')) ^ 2 ≤
    radius (y E ⊞₂ q E') ^ 2 + radius (polynomialIff (y E ⊞₂ q E')) ^ 2 at hNeInProof_9
  have hp₀ : polynomialIff (y E ⊞₂ q E') = polynomialIff (y E) := by
    rw [boxMidIdentityEq]; exact (polynomialIffMatrixCondition hHEHi hNatDegreeBound hCardIdentity_5 (Eqv.aevalEqU hy hE)).1
  have hn : radius (y E ⊞₂ q E') ^ 2 = radius (y E) ^ 2 + radius (q E') ^ 2 := by
    rw [powEqMatrix, matrixIdentity, matrixEqZero_3 hHEHi hNatDegreeBound hCardIdentity_5 (Eqv.aevalEqU hy hE)]; ring
  rw [hdrop hHEHi (Eqv.aevalEqU hy hE), hp₀, hn, DependsOnIndATheory.conjHEEq hq.eqv hEImpl hE] at hNeInProof_9
  have hlip := (IsCompleteCAT0.lipschitzWithProj (mulActionFixedPoints_2 (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (projFixedByStabilizer F (y F ⊞₂ q E')) (projFixedByStabilizer F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, hdrop (Indep.symm hS.2) (Eqv.aevalEqU hy hS.1)] at hlip
  have htriImpl : radius (y F) ≤ radius (projFixedByStabilizer F (y E ⊞₂ q E')) + δ := by
    unfold radius; linarith [dist_triangle (y F) (projFixedByStabilizer F (y E ⊞₂ q E')) 0]
  rw [DependsOnIndATheory.conjHEEq hy hS.1 hE] at htriImpl
  nlinarith [valueNonneg (projFixedByStabilizer F (y E ⊞₂ q E')), valueNonneg (q E), valueNonneg (polynomialIff (y E)),
    mul_nonneg (valueNonneg (q E)) (valueNonneg (polynomialIff (y E)))]

end ArithmeticProofFramework.ResidueGeometry
