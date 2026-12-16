module

public import P.ResidueGeometry.SplittingSteps.LowOrbitRangeActionData2

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
export _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData (locIdentity_18 distBound_70 submoduleMatrix_11 submoduleMatrix_7 sumInProof_3 locEqZ)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (stepCondition_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

theorem indepGt_7 (hX : IsUniformLocal X) (hi : Indep X Z) (f : Θ → ℤ) :
    IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ∧ Indep (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) Z :=
  hi.mvPolynomialDvdAeval hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem injGt (f : Θ → ℤ) : IsDeterminedBy (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) (pairVariables X Z) := fun ω ω' e => by
  simp only [mvPolynomialPolynomial_2, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem submoduleInjective {A : MixedSampleSpace → Γ} : IsDeterminedBy A (pairVariables A Z) := fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 {A : MixedSampleSpace → Γ} : IsDeterminedBy Z (pairVariables A Z) := fun _ _ e => congrArg Prod.snd e
theorem submoduleInjectiveSubmodule : IsDeterminedBy Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstantsImpl W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} {Θ : Type}
  {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

theorem distBound_176 (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {X' : MixedSampleSpace → ZMod q}
    (hX' : IsUniformLocal X') (hi' : Indep X' (pairVariables X Z)) {g : mixedRenamingGroup} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω)
    (hLocIdentity_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : IsFixedByStabilizer Z y) :
    dist (g • (hiN η lam • entropyFiltration W X' ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ y)))
      (hiN η lam • entropyFiltration W X' ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have subInProof_14 := (indepGt_7 hX hi f).1
  have submoduleZMod := injGt (X := X) (Z := Z) f
  have inlInProof_2 : moveVar g (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) = fun ω => mvPolynomialPolynomial_2 X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [moveVar, Function.comp_apply, mvPolynomialPolynomial_2, show X (g.1.symm ω) = _ from
      congrFun mvPolynomialInl ω, show Z (g.1.symm ω) = _ from congrFun dualNumberModel_2 ω, add_right_comm]
  have fb : IsFixedByStabilizer (pairVariables X Z) (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ subInProof_14, locEqZ submoduleZMod hg]
  have xEqZero : IsFixedByStabilizer (pairVariables X Z) y := fun g' hg => hy g' (locEqZ submoduleInjective_2 hg)
  rw [(distIdentity_3 hi' ((matrixCondition hX'.1).smul _) (submoduleMatrix_7 (submoduleMatrix_3 hX'.1) _) fb xEqZero).2, isometrySmulLipschitzWithEq,
    isometrySmulLipschitzWithEq, smul_comm, locIdentity g hX'.1, hLocIdentity_13, h.eqv g _ subInProof_14, inlInProof_2, hy g dualNumberModel_2]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidIdentityEq (hiN η lam • entropyFiltration W X'), boxMidIdentityEq (hiN η lam • entropyFiltration W X')]
  exact h.up _ _ (indepIff.2 ⟨subInProof_14, hX', (hi'.mono submoduleInjectiveSubmodule submoduleZMod).symm⟩)

theorem locGtLam (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : IsFixedByStabilizer Z y) {L : SubBoundedLatticeHomData W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables X Z) u)
    (hs : LowOrbitRangeActionData L ν ϑ R τ D (pairVariables X Z) (fun i => yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MixedSampleSpace → ZMod q, IsUniformLocal X' → hiN η lam * dist (entropyFiltration W X') ((entropyFiltration W X').truncate a) ≤ τ) :
    DistSubmoduleCondition (δ + 2 * τ + D) (locInProof_3 X (projFixedByStabilizer X u)) fun X => hiN η lam • entropyFiltration W X := by
  obtain ⟨X', hIndep_11, hIndepEqElim⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  have i₂ : Indep X (pairVariables X' Z) := (hIndepEqElim.elimInProof hi).2
  obtain ⟨uS, algebraMapIdeal⟩ := i₂.mvPolynomialDvdAeval hX fun w => Equiv.addRight w.1
  obtain ⟨g, mvPolynomialInl, constInProof_2⟩ := locIdentity_18 hX uS i₂ algebraMapIdeal
  have mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω := mvPolynomialInl
  have hLocIdentity_13 : moveVar g X' = X' := funext fun ω => congrArg Prod.fst (congrFun constInProof_2 ω)
  have dualNumberModel_2 : moveVar g Z = Z := funext fun ω => congrArg Prod.snd (congrFun constInProof_2 ω)
  have sumLeMul : IsPolarToInvariants (hiN η lam • entropyFiltration W X') := (matrixCondition hIndep_11.1).smul _
  have fa : IsFixedByStabilizer X' (hiN η lam • entropyFiltration W X') := submoduleMatrix_7 (submoduleMatrix_3 hIndep_11.1) _
  have isOpenMemTarget : dist (hiN η lam • (entropyFiltration W X').truncate a) (hiN η lam • entropyFiltration W X') ≤ τ := by
    rw [RadialMetricAction.distIdentity, dist_comm]; exact clip X' hIndep_11
  have rc : StepCondition (hiN η lam • (entropyFiltration W X').truncate a) R := ((stepCondition_2 a _).smul _).mono ha
  generalize hiN η lam • (entropyFiltration W X').truncate a = c at isOpenMemTarget rc
  have mv : ∀ z, dist (g • (hiN η lam • entropyFiltration W X' ⊞₂ z)) (hiN η lam • entropyFiltration W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [distBound_51 g (c ⊞₂ z) (hiN η lam • entropyFiltration W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using distBound c z (hiN η lam • entropyFiltration W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.constantCoeffIdentity_2 c) g
    (δ + 2 * τ) hIndep_11 hIndepEqElim (fun _ => ⟨sumLeMul, fa, rc, isOpenMemTarget⟩) sumLeMul fa
    ((L.stepConditionIff 0).1 (by rwa [L.evalIdentityEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalIdentityEqX]; linarith) (by rw [L.evalIdentityEqX]; linarith)
    fun i => mv _ (distBound_176 h hX hi hIndep_11 hIndepEqElim mvPolynomialInl hLocIdentity_13 dualNumberModel_2 (f i) hy)
  have hLocEqAdd_3 : moveVar g (pairVariables X' X) = pairVariables X' fun ω => X ω + X' ω := by
    show pairVariables (moveVar g X') (moveVar g X) = _; rw [hLocIdentity_13, mvPolynomialInl]
  have f₁ : IsDeterminedBy (pairVariables X' X) (pairVariables X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := distBound_70 (g := g) (Z := pairVariables X' X) (by rw [hLocEqAdd_3]; exact f₁)
    (by rw [hLocEqAdd_3]; exact fun _ _ e => by simp_all) (hiN η lam • entropyFiltration W X' ⊞₂ u)
  rw [distBoundUIdentityEq hIndepEqElim submoduleInjective sumLeMul fa hu, isometrySmulLipschitzWithEq, smul_comm, locIdentity g hIndep_11.1, hLocIdentity_13] at pm
  obtain ⟨eq, quotientCarrier⟩ := eqvEqY hX (submoduleMatrix_11 X u)
  refine sumInProof_3 eq (fun g' E hE => by rw [smul_comm, locIdentity g' hE.1])
    (indepIff.2 ⟨hX, hIndep_11, i₂.mono submoduleInjectiveSubmodule submoduleInjective⟩) ?_
  rw [← mvPolynomialInl, locIdentity_6 (submoduleMatrix_11 X u), quotientCarrier, boxMidIdentityEq _ (hiN η lam • entropyFiltration W X'), boxMidIdentityEq (projFixedByStabilizer X u)]
  exact pm.trans move

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
