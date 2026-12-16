module

public import P.PrimeDigitModels.StableGLModPrimePower.MaxLtIffExport
public import P.PrimeDigitModels.GoodRuleTowers.PrimeIcoLinearIndependentIndicator
public import P.PrimeDigitModels.StableGLModPrimePower.LabDist

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (spanIdentity_14 leAntisymmTransEq_3 valuationStrictBound_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (ArithmeticCondition_19 valueEqZero_45 addIdentity_10)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem zModEqC (c : ZMod p) : digitAt p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [digitAt, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem zModEqOne_2 : digitAt p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, zModEqC]
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := by
  exact Finsupp.ext fun l => zModIdentity_5 (a l) (b l)
theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) : reduceModP (c • a) = digitAt p 0 c • reduceModP a := by
  exact Finsupp.ext fun l => zModIdentity_6 c (a l)
theorem linearIndependentZMod (g : stableGLModPow p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduceModP (column g a), reduceModP (column g b)] := by
  obtain ⟨factorialBoundIdentity, -, hb, -⟩ := subgroupIdentity (p := p) (n := j)
  have := (linearIndependentZMod_2 (p := p) h).map' (factorialBoundIdentity g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, zModEqFinsupp]
theorem zModNeZero (g : stableGLModPow p j) (a : ℕ) : reduceModP (column g a) ≠ 0 := by
  simpa using (linearIndependentZMod g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem submoduleZModFinrankIdentity_9 {g : stableGLModPow p j} {a b : ℕ} {x : VectorModPow p j} (h : x ∈ submoduleAddSubmonoid g {a, b}) :
    IsDeterminedBy (evenForm x) (pairVariables (evenForm (column g a)) (evenForm (column g b))) := by
  simp only [submoduleAddSubmonoid, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : evenForm (column g a) ω = evenForm (column g a) ω' := congrArg Prod.fst e
  have e₂ : evenForm (column g b) ω = evenForm (column g b) ω' := congrArg Prod.snd e
  simp only [evenForm, formEqSym, mulEqMvPolynomial] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev comapIffValuation (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZMod_13 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, comapIffValuation j (6 : ZMod p); 1, comapIffValuation j (2 : ZMod p)]
theorem isUnitZMod_5 (h : IsAdmissibleWindow p η l) : IsUnit (comapIffValuation j (6 : ZMod p) - comapIffValuation j (2 : ZMod p)) := by
  rw [isUnitIffZMod]
  intro z
  have e := zModIdentity_5 (p := p) (comapIffValuation j (6 : ZMod p) - comapIffValuation j (2 : ZMod p)) (comapIffValuation j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, zModEqC, zModEqC] at e
  exact zModNeZero_6 h (by linear_combination e)
theorem isUnitMatrixZMod (h : IsAdmissibleWindow p η l) : IsUnit (matrixZMod_13 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZMod_13, Matrix.det_fin_two_of]
  convert (isUnitZMod_5 (j := j) h).neg using 1
  ring
structure Base (g : stableGLModPow p j) : Prop where
  powEqDet : column g 0 + comapIffValuation j (6 : ZMod p) • column g 1 = basisVec 0
  two : column g 0 + comapIffValuation j (2 : ZMod p) • column g 1 = basisVec 1
  sp : submoduleAddSubmonoid g {0, 1} = submoduleAddSubmonoid 1 {0, 1}

theorem existsRangeAlgebraicIndependent (h : IsAdmissibleWindow p η l) : ∃ g : stableGLModPow p j, Base g := by
  obtain ⟨u, hu⟩ := isUnitZMod_5 (j := j) h
  set dvdRflAlg := comapIffValuation j (6 : ZMod p)
  set c2 := comapIffValuation j (2 : ZMod p)
  obtain ⟨Y, differentiableOnBall_3⟩ : ∃ Y : VectorModPow p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (basisVec 0 - basisVec 1) := ⟨_, rfl⟩
  have hY : (dvdRflAlg - c2) • Y = basisVec 0 - basisVec 1 := by rw [differentiableOnBall_3, smul_smul, ← hu, Units.mul_inv, one_smul]
  have e6 := sub_add_cancel (basisVec 0 : VectorModPow p j) (dvdRflAlg • Y)
  have e2 : basisVec 0 - dvdRflAlg • Y + c2 • Y = basisVec 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![reduceModP (basisVec 0 - dvdRflAlg • Y + dvdRflAlg • Y), reduceModP (basisVec 0 - dvdRflAlg • Y + c2 • Y)] := by
    rw [e6, e2, zModEqFinsupp, zModEqFinsupp]; exact linearIndependentZMod_2 zero_ne_one
  rw [zModIdentity_4, zModIdentity_4, zModIdentity_11, zModIdentity_11, zModEqC, zModEqC] at w
  obtain ⟨g, g0Impl, g1⟩ := ConjMetricSpaceTheory.finrankIdentityIdentity_5 (a := basisVec 0 - dvdRflAlg • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : basisVec 0 ∈ submoduleAddSubmonoid (1 : stableGLModPow p j) {0, 1} := aevalIdentityIffValuationBound 1 (by simp)
  have e1 : basisVec 1 ∈ submoduleAddSubmonoid (1 : stableGLModPow p j) {0, 1} := aevalIdentityIffValuationBound 1 (by simp)
  have hSubgroupZModEqSubmodule : Y ∈ submoduleAddSubmonoid (1 : stableGLModPow p j) {0, 1} := differentiableOnBall_3 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have synthInstanceCheckSynthOrder : column g 0 + dvdRflAlg • column g 1 = basisVec 0 := by rw [g0Impl, g1]; exact e6
  have s2 : column g 0 + c2 • column g 1 = basisVec 1 := by rw [g0Impl, g1]; exact e2
  have m : ∀ c, column g 0 + c • column g 1 ∈ submoduleAddSubmonoid g {0, 1} := fun c =>
    add_mem (aevalIdentityIffValuationBound g (by simp)) (Submodule.smul_mem _ c (aevalIdentityIffValuationBound g (by simp)))
  refine ⟨g, synthInstanceCheckSynthOrder, s2, rangeEqAeval ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨g0Impl ▸ sub_mem e0 (Submodule.smul_mem _ _ hSubgroupZModEqSubmodule), g1 ▸ hSubgroupZModEqSubmodule⟩
  · exact ⟨by show basisVec 0 ∈ submoduleAddSubmonoid g {0, 1}; rw [← synthInstanceCheckSynthOrder]; exact m _,
      by show basisVec 1 ∈ submoduleAddSubmonoid g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : stableGLModPow p j} (hg : Base g)
include hg
theorem submoduleZModIdentity_4 : submoduleZMod_6 p j 0 = fun ω => evenForm (column g 0) ω + comapIffValuation j (6 : ZMod p) * evenForm (column g 1) ω := by
  funext ω
  show evenForm (basisVec 0) ω = _
  rw [← hg.powEqDet]
  simp only [evenForm, formEqSym, mulEqMvPolynomial]
theorem submoduleZModIdentity_5 : submoduleZMod_6 p j 1 = fun ω => evenForm (column g 0) ω + comapIffValuation j (2 : ZMod p) * evenForm (column g 1) ω := by
  funext ω
  show evenForm (basisVec 1) ω = _
  rw [← hg.two]
  simp only [evenForm, formEqSym, mulEqMvPolynomial]
theorem lEqZero : natDegreeNeEval (matrixZMod_13 p j 0) ![evenForm (column g 0), evenForm (column g 1)] = submoduleZMod_6 p j 0 := by
  rw [hg.submoduleZModIdentity_4]
  funext ω
  simp [natDegreeNeEval, matrixZMod_13, Fin.sum_univ_two]
theorem singleIdentity_11 : natDegreeNeEval (matrixZMod_13 p j 1) ![evenForm (column g 0), evenForm (column g 1)] = submoduleZMod_6 p j 1 := by
  rw [hg.submoduleZModIdentity_5]
  funext ω
  simp [natDegreeNeEval, matrixZMod_13, Fin.sum_univ_two]
theorem rootSharpMordellConjecture : IsDeterminedBy (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) (submoduleZMod_9 p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), column g l ∈ submoduleAddSubmonoid (1 : stableGLModPow p j) {0, 1} := fun l hl =>
    hg.sp ▸ aevalIdentityIffValuationBound g hl
  intro ω ω' e
  exact Prod.ext (submoduleZModFinrankIdentity_9 (m 0 (by simp)) ω ω' e) (submoduleZModFinrankIdentity_9 (m 1 (by simp)) ω ω' e)
theorem zModEqFinsupp_4 : onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg reduceModP hg.powEqDet
  have d : digitAt p 0 (comapIffValuation j (6 : ZMod p)) = 6 := zModEqC _
  rw [zModIdentity_4, zModIdentity_11, d, zModEqFinsupp] at e
  exact e
theorem zModEqFinsupp_2 : onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg reduceModP hg.two
  have d : digitAt p 0 (comapIffValuation j (2 : ZMod p)) = 2 := zModEqC _
  rw [zModIdentity_4, zModIdentity_11, d, zModEqFinsupp] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem bijectiveIffHasInverse {a : MixedSampleSpace → Γ} {b : MixedSampleSpace → Δ} {c : MixedSampleSpace → Θ} (h : IsUniformLocal (pairVariables (pairVariables a b) c)) :
    IsUniformLocal (pairVariables b (pairVariables a c)) := by
  exact equivOfBijective h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem addIdentity_36 [W.IsDense] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • entropyFiltration W E) {L A : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables (pairVariables L Y) A))
    {y : W.M.F}
    (hN : IsPolarToInvariants y) (hy : IsFixedByStabilizer Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • entropyFiltration W A = (y ⊞₂ x L) ⊞₂ ϱ • entropyFiltration W A := by
  obtain ⟨hIndepIff_38, powMemMem, i⟩ := indepIff.1 h
  have hL := (indepIff.1 hIndepIff_38).1
  have hIndepEqMono_4 : Indep L A := i.mono (submoduleInjective L Y) fun _ _ e => e
  have iY := (indepIff.1 (bijectiveIffHasInverse h)).2.2
  have specInProof : IsFixedByStabilizer (pairVariables L A) (ϱ • entropyFiltration W A) :=
    ((submoduleMatrixIsClosed A).1.smul ϱ _ (submoduleMatrix_3 powMemMem.1)).mono (submoduleInjective_2 L A)
  rw [← (distIdentity_3 iY hN hy ((hx.aevalEqU (indepIff.1 (addGt_2 (indepIff.2
      ⟨hL, powMemMem, hIndepEqMono_4⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) specInProof).2,
    ← (distIdentity_3 iY hN hy ((hx.aevalEqU hL).mono (submoduleInjective L A)) specInProof).2,
    (addIdentity_10 hx hle hL hIndepEqMono_4 fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem labIdentity_24 [W.IsDense] {x y : (MixedSampleSpace → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (lx : Le x fun E => ϱ • entropyFiltration W E) (ly : Le y fun E => ϱ • entropyFiltration W E)
    {E₁ E₂ A : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables (pairVariables E₁ E₂) A)) {τ : mixedRenamingGroup}
    (t₁ : moveVar τ E₁ = fun ω => E₁ ω + A ω) (t₂ : moveVar τ E₂ = E₂) (tA : moveVar τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (lab x y E₁ E₂ v ⊞₂ ϱ • entropyFiltration W A) = lab x y E₁ E₂ v ⊞₂ ϱ • entropyFiltration W A := by
  obtain ⟨u, powMemMem, i⟩ := indepIff.1 hE
  obtain ⟨l, c, -⟩ := zModInfty (p := p) u v
  obtain ⟨affineInProof, submoduleInProof_74, -⟩ := indepIff.1 l
  rw [isometrySmulLipschitzWithEq, smul_comm τ ϱ, locIdentity τ powMemMem.1, tA, lab, isometrySmulLipschitzWithEq, hx.eqv τ _ affineInProof, hy.eqv τ _ submoduleInProof_74]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact addIdentity_36 hy.eqv ly hE (hx.isCentered _ affineInProof) (hx.eqv.aevalEqU affineInProof)
  | coe s =>
    have t : moveVar τ (onePointZMod (p := p) E₁ E₂ s) = fun ω => onePointZMod (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show moveVar τ (onePointZMod_2 (p := p) E₁ E₂ s) = _ from t₂, boxMidIdentityEq (x _), boxMidIdentityEq (x _)]
    exact addIdentity_36 hx.eqv lx (indepIff.2 ⟨l, powMemMem, i.mono c fun _ _ e => e⟩)
      (hy.isCentered _ submoduleInProof_74) (hy.eqv.aevalEqU submoduleInProof_74)
end Shift

variable {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}
structure MvPolynomialPolynomialConstBallData (O : LiftingModel D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u
  finsuppSingle_2 : AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} c) u
  grImpl : O.embed u = c • (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u (liftDigitFiltration D η l j c a (submoduleZMod_6 p j 0) ⊞₂ liftDigitFiltration D η l j c a' (submoduleZMod_6 p j 1))
  shift : ∃ τ : mixedRenamingGroup, moveVar τ (submoduleZMod_6 p j 0) = (fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) ∧
    moveVar τ (submoduleZMod_6 p j 1) = (fun ω => submoduleZMod_6 p j 1 ω + submoduleZMod_6 p j 2 ω) ∧ moveVar τ (submoduleZMod_6 p j 2) = submoduleZMod_6 p j 2 ∧
    τ • (c • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u) = c • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u

theorem submoduleZMod_19 : IsUniformLocal (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_6 p j 2)) := by
  exact ((generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).evalEqZero (generalPositionSubmoduleZMod_2 2)
    (by simp [flatInProof, iffInjectivePrime])).valuationIdentity_2
variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem finrankIdentityIdentity_2 (g : stableGLModPow p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (column g a) ⊞₂ O.G' (column g b) = O.embed (columnBoxSum G g {a, b}) := by
  rw [columnBoxSum, spanIdentity_14 hab,
    O.huMatrixEq_2 h hG (LiftingModel.finsuppGeSubmoduleZMod h hG g a).zModIff (LiftingModel.finsuppGeSubmoduleZMod h hG g b).zModIff]
variable {O}
theorem aevalEqAlgebraMap {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) {S : Set ℝ} (hS : MeasurableSet S)
    {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : stableGLModPow p j} (hg : Base g) :
    MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) (fibZMod p (onePointZMod_5 p)
      (lab x (fun E => l.toNNReal • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1))) (6 : ZMod p)) := by
  have hE := submoduleZModFinrankIdentity g zero_ne_one
  have hy := O.liftGtAdd h hG l.toNNReal
  obtain ⟨hUNotMemP, inlInr_6, hInlInrIndepIff⟩ := indepIff.1 (submoduleZMod_19 (p := p) (j := j))
  have ind := hInlInrIndepIff.mono hg.rootSharpMordellConjecture fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine IsFixedByStabilizer.mono (fun σ hσ => ?_) hg.rootSharpMordellConjecture
    rw [actSubmoduleGt]
    exact congrArg (fibZMod p (onePointZMod_5 p) · _) (funext fun v =>
      (submoduleMatrix_18 hx.isCenteredEquivariant.eqv hy.isCenteredEquivariant.eqv (zModInfty hE v).1).mono (zModInfty hE v).2.1 σ hσ)
  ·
    have fib := AtTopMatrixCondition.ringHomBound h hG (g := g) (onePointZMod_5 p)
      (fun v _ => (hx.finsuppEqZMod h hG g v).1) (6 : ZMod p)
    refine finsuppSingle_5 h hG hg.sp ?_
    convert fib using 1
    rw [finsuppSingleEqFinsupp zero_ne_one, Finset.sum_const, aevalIdentity_8, cardIdentity_4 h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.labEqCard h hG g (onePointZMod_5 p) (6 : ZMod p),
      hb.aevalEqAlgebraMap _ O.Z _ _ (linearIndependentZMod g zero_ne_one) S hS, hg.zModEqFinsupp_4, hg.zModEqFinsupp_2,
      finrankIdentityIdentity_2 O h hG g zero_ne_one, leSuccSubgroupZModEq h hG g 1 {0, 1} {0, 1} hg.sp,
      ← finrankIdentityIdentity_2 O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.spanUnivGeMatrixCondition h hG hE (onePointZMod_5 p) (cardIdentity_4 h).ge (zModNotMem h)).1
    rw [hb.indicatorIdentity_2 D h hS _ hE, spanUniv_4, spanIdentity_6] at n₁
    have n₂ := isUnitEqDomain D (le_trans (by norm_num) h.seven_le) hE (isUnitMatrixZMod (j := j) h)
      (γ := liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_36))
      (γ' := liftDigitWeight η l j (aevalIdentity_8 p l) (S.indicator primeInProof_37))
      (fun i => exactsConst (hb.hp.indicatorInProof hS) i)
      (fun i => exactsConst (hb.hm.indicatorInProof hS) i)
    rw [hg.lEqZero, hg.singleIdentity_11] at n₂
    simp only [matrixZMod_13, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      zModEqOne_2, zModEqC] at n₂
    have singleInProof_50 : matrixSubmoduleZMod_2 W j = truncEntropySum W (j + 1) (evenForm (column g 0)) ⊞₂ truncEntropySum W (j + 1) (evenForm (column g 1)) := by
      have e := (spanUnivIdentity (W := W) (finTwoArrowEquivFinCasesGt_2 hE) (matrixZMod_13 p j) (isUnitMatrixZMod (j := j) h)).1
      have row : (fun α => natDegreeNeEval (matrixZMod_13 p j α) ![evenForm (column g 0), evenForm (column g 1)]) =
          ![submoduleZMod_6 p j 0, submoduleZMod_6 p j 1] := by
        funext α
        fin_cases α
        exacts [hg.lEqZero, hg.singleIdentity_11]
      rw [row, spanUniv_4, spanUniv_4, spanIdentity_6, spanIdentity_6] at e
      exact e
    rw [singleInProof_50]
    exact valuationStrictBound_3 n₁ (leAntisymmTransEq_3 n₂)
  ·
    let τ : mixedRenamingGroup := stableGLToRenaming _ evenEmbedding (mvPolynomialDvdAeval p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : VectorModPow p j, moveVar τ (evenForm a) = fun ω => evenForm a ω + (a 0 + a 1) * submoduleZMod_6 p j 2 ω :=
      fun a => by
        rw [locEqSubmoduleZMod, submoduleSubfieldIdentity]
        funext ω
        simp only [submoduleZMod_6, evenForm, formEqSym, mulEqMvPolynomial]
        ring
    have hBaseInProof := isUnitZMod_5 (j := j) h
    have hJumpEqJumpLift := congrArg (fun v : VectorModPow p j => v 0 + v 1) hg.powEqDet
    have k₂ := congrArg (fun v : VectorModPow p j => v 0 + v 1) hg.two
    generalize comapIffValuation j (6 : ZMod p) = dvdRflAlg at hJumpEqJumpLift hBaseInProof
    generalize comapIffValuation j (2 : ZMod p) = c2 at k₂ hBaseInProof
    simp at hJumpEqJumpLift k₂
    have S1 : column g 1 0 + column g 1 1 = 0 := hBaseInProof.mul_right_eq_zero.1 (by linear_combination hJumpEqJumpLift - k₂)
    have S0 : column g 0 0 + column g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : moveVar τ (submoduleZMod_6 p j 2) = submoduleZMod_6 p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : fibZMod p (onePointZMod_5 p) (fun _ => l.toNNReal • entropyFiltration W (submoduleZMod_6 p j 2)) (6 : ZMod p) =
        aevalIdentity_8 p l • entropyFiltration W (submoduleZMod_6 p j 2) := by
      let B := matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) 2
      have top : B.top W = entropyFiltration W (submoduleZMod_6 p j 2) := (submoduleZModFinrankIdentity_2 1 2).top
      have := sumIdentity_6 p ((onePointZMod_5 p).map (onePointEmbedding p)) (fun _ => (0 : W.M.F))
        (onePointEmbedding p ((6 : ZMod p) : OnePoint (ZMod p))) B.topInProof (fun _ _ => (evalIffSmul B.topInProof).zero)
        (fun _ => l.toNNReal)
      rw [valueEqZero_45, xIdentity, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [xIdentity] at this
      exact this
    have box := hx.labIdentity h hG hE (onePointZMod_5 p) ind (fun _ => l.toNNReal • entropyFiltration W (submoduleZMod_6 p j 2))
      (fun _ _ => (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 inlInr_6.1)) (6 : ZMod p)
    rw [K] at box
    rw [boxMidIdentityEq (aevalIdentity_8 p l • _), ← box, actSubmoduleGt]
    exact congrArg (fibZMod p (onePointZMod_5 p) · _) (funext (labIdentity_24 hx.isCenteredEquivariant hy.isCenteredEquivariant hx.le hy.le
      (indepIff.2 ⟨hE, inlInr_6, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
