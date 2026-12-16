module
public import P.Framework.SubmoduleSystems.L2Filtrations.OnePointDrop
import P.Framework.SubmoduleSystems.L2Filtrations.ResidualByPow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd_2
set_option linter.unusedSectionVars false
private theorem addIdentity_1146 {L : Type*} [Lattice L] [RealValuedLattice L] (a b : L) :
    RealValuedLattice.rankDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [RealValuedLattice.val_sup_add_val_inf a b]
private theorem tendstoGtStep_2 (x y : submonoidEnd_2 Λ M) :
    Tendsto (fun s => RealValuedLattice.rankDistance (x.1 s) (y.1 s)) cofinite (𝓝 (RealValuedLattice.rankDistance x y)) := by
  simp only [addIdentity_1146, aevalEqEval_2]
  exact ((tendstoGt_2 x y).const_mul 2).const_sub _
section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
include hφ in
theorem appSubmonoidEnd_2 (x : submonoidEnd_2 Λ M) : SubmonoidEndOnePointCondition Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, MulIInfOfNeTendstoCofiniteTheory.appAppIdentity φ hφ h⟩
def hom : submonoidEnd_2 Λ M →o submonoidEnd_2 Λ N := ⟨fun x => ⟨_, appSubmonoidEnd_2 φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem submonoidEndAppEq (x : submonoidEnd_2 Λ M) : val (hom φ hφ x) = val x :=
  (aevalEqEval_2 OnePoint.infty _).symm.trans <| (hφ _).trans (aevalEqEval_2 _ x)
theorem submonoidEndEqTop_2 : hom φ hφ (⊤ : submonoidEnd_2 Λ M) = ⊤ :=
  submonoidEnd_2.ext fun s => ((congrArg (φ.app Unit) (submonoidEndEqTop s)).trans φ.appEqTop).trans (submonoidEndEqTop s).symm
theorem monotoneMapInfLeEq (x y : submonoidEnd_2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RealValuedLattice.aEqB_3 ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (tendstoGt_2 _ _) ?_))
  rw [submonoidEndAppEq]
  refine (tendstoGt_2 x y).congr fun s => ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.appIdentity]; exact (hφ _).symm
theorem monotoneLeMapSupEq (x y : submonoidEnd_2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RealValuedLattice.aEqB_3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have h₁ := RealValuedLattice.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  have h₂ := RealValuedLattice.val_sup_add_val_inf x y
  rw [← monotoneMapInfLeEq, submonoidEndAppEq, submonoidEndAppEq, submonoidEndAppEq] at h₁
  linarith [submonoidEndAppEq φ hφ (x ⊔ y)]
theorem genSubmonoidEndLe (x : submonoidEnd_2 Λ M) : ringHomEqSupport (hom φ hφ x) ≤ ringHomEqSupport x :=
  MulIInfOfNeTendstoCofiniteTheory.curBound fun _ _ 𝔟 h => ⟨𝔟.hom φ, MulIInfOfNeTendstoCofiniteTheory.appAppIdentity φ hφ h, (𝔟.iffAlgebraMapISupCongr φ hφ).2.2.le⟩
private theorem genIdentity_14 (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.iffAlgebraMapISupCongr φ hφ).2.1.2 h) :=
  submonoidEnd_2.ext fun s => (MulIInfOfNeTendstoCofiniteTheory.appIdentity_18 φ hφ 𝔟 f s).symm
theorem monotoneZeroLeOneEq (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : isIntegralToSubring s (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) (hom φ hφ x) = isIntegralToSubring s z x := by
  rw [← one_mul (isIntegralToSubring s z x)]
  exact MulIInfOfNeTendstoCofiniteTheory.submonoidEndIdentity_4 (hom φ hφ).mono (submonoidEndAppEq φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [genIdentity_14, genIdentity_4, MulIInfOfNeTendstoCofiniteTheory.coneIdentity_19, one_mul]) x
end Hom
section monotoneInProof_97
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem submonoidEndAlgebraMapGt (x : submonoidEnd_2 Λ M) : SubmonoidEndOnePointCondition Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MulIInfOfNeTendstoCofiniteTheory.algebraMapGt_4 γ h⟩
def submonoidEnd_13 (x : submonoidEnd_2 Λ M) : submonoidEnd_2 Λ M := ⟨fun s => x.1 (γ • s), submonoidEndAlgebraMapGt γ x⟩
def algebraMapInProof_7 : submonoidEnd_2 Λ M ≃o submonoidEnd_2 Λ M where
  toFun := submonoidEnd_13 γ
  invFun := submonoidEnd_13 γ⁻¹
  left_inv x := submonoidEnd_2.ext fun s => by simp [submonoidEnd_13]
  right_inv x := submonoidEnd_2.ext fun s => by simp [submonoidEnd_13]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [submonoidEnd_13] using h (γ⁻¹ • s), fun h s => h _⟩
theorem algebraMapIdentity_53 (x : submonoidEnd_2 Λ M) : val (algebraMapInProof_7 γ x) = val x :=
  (aevalEqEval_2 OnePoint.infty _).symm.trans (aevalEqEval_2 _ x)
private theorem submonoidEndBound_23 (x : submonoidEnd_2 Λ M) : ringHomEqSupport (submonoidEnd_13 γ x) ≤ ringHomEqSupport x :=
  MulIInfOfNeTendstoCofiniteTheory.curBound fun _ _ 𝔟 h => ⟨_, MulIInfOfNeTendstoCofiniteTheory.algebraMapGt_4 γ h, (𝔟.algebraMapIdentity_32 _).2.2.le⟩
theorem algebraMapIdentity_103 (x : submonoidEnd_2 Λ M) : ringHomEqSupport (algebraMapInProof_7 γ x) = ringHomEqSupport x :=
  (submonoidEndBound_23 γ x).antisymm <| (congrArg ringHomEqSupport ((algebraMapInProof_7 γ).symm_apply_apply x)).symm.trans_le (submonoidEndBound_23 γ⁻¹ _)
private theorem submonoidEndIdentity_10 (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    algebraMapInProof_7 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.algebraMapInProof_7 (MulIInfOfNeTendstoCofiniteTheory.residualByPow Λ f γ)) ((𝔟.algebraMapIdentity_32 _).2.1.2 h) :=
  submonoidEnd_2.ext fun s => (MulIInfOfNeTendstoCofiniteTheory.algebraMapIdentity_88 γ 𝔟 f s).symm
theorem algebraMapIdentity_34 (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) : isIntegralToSubring s z (algebraMapInProof_7 γ x) = isIntegralToSubring (γ • s) z x := by
  rw [← one_mul (isIntegralToSubring (γ • s) z x)]
  exact MulIInfOfNeTendstoCofiniteTheory.submonoidEndIdentity_4 (algebraMapInProof_7 γ).monotone (algebraMapIdentity_53 γ) zero_le_one
    (fun f 𝔟 h => by rw [submonoidEndIdentity_10, genIdentity_4, MulIInfOfNeTendstoCofiniteTheory.algebraMapIdentity_91, one_mul]) x
end monotoneInProof_97
theorem submonoidEndGt_2 (x : submonoidEnd_2 Λ M) : SubmonoidEndOnePointCondition Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, MulIInfOfNeTendstoCofiniteTheory.matrixLow h⟩
theorem submonoidEndToFunGt (x : submonoidEnd_2 Λ M) : SubmonoidEndOnePointCondition Λ fun s => x.1 (Λ.down 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, MulIInfOfNeTendstoCofiniteTheory.unfoldInl_2 h⟩
def submonoidEnd_15 (x : submonoidEnd_2 Λ M) : submonoidEnd_2 Λ M := ⟨fun s => x.1 (Λ.up 1 s), submonoidEndGt_2 x⟩
def submonoidEnd_11 (x : submonoidEnd_2 Λ M) : submonoidEnd_2 Λ M := ⟨fun s => x.1 (Λ.down 1 s), submonoidEndToFunGt x⟩
def valuationBound_3 : submonoidEnd_2 Λ M ≃o submonoidEnd_2 Λ M where
  toFun := submonoidEnd_15
  invFun := submonoidEnd_11
  left_inv x := submonoidEnd_2.ext fun s => by simp [submonoidEnd_15, submonoidEnd_11, Frobenius.sIdentity_5]
  right_inv x := submonoidEnd_2.ext fun s => by simp [submonoidEnd_15, submonoidEnd_11, Frobenius.sIdentity_7]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [submonoidEnd_15, Frobenius.sIdentity_5] using h (Λ.down 1 s), fun h s => h _⟩
theorem valuationBoundIdentity_33 (x : submonoidEnd_2 Λ M) (s : OnePoint K) : (valuationBound_3 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem valuationBoundIdentity_19 (x : submonoidEnd_2 Λ M) : val (valuationBound_3 x) = val x :=
  (aevalEqEval_2 OnePoint.infty _).symm.trans (aevalEqEval_2 _ x)
theorem valuationBoundEqMul_2 (x : submonoidEnd_2 Λ M) : ringHomEqSupport (valuationBound_3 x) = Λ.q * ringHomEqSupport x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using MulIInfOfNeTendstoCofiniteTheory.mulBoundInProof_72 (y := valuationBound_3 x) one_ne_zero hq fun _ f 𝔟 h =>
      ⟨f, 𝔟.pull Λ, MulIInfOfNeTendstoCofiniteTheory.matrixLow h, le_of_eq (by rw [(𝔟.pullIdentity_2 Λ).2.2]; push_cast; ring)⟩
  · simpa using MulIInfOfNeTendstoCofiniteTheory.mulBoundInProof_72 (x := valuationBound_3 x) hq one_ne_zero fun _ f 𝔟 h =>
      ⟨f + 1, 𝔟, by simpa [valuationBoundIdentity_33, Frobenius.sIdentity_5] using MulIInfOfNeTendstoCofiniteTheory.unfoldInl_2 h,
        by rw [MulIInfOfNeTendstoCofiniteTheory.addIdentity_221]; simp⟩
private theorem valuationBoundEqGen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    valuationBound_3 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pullIdentity_2 Λ).2.1.2 h) :=
  submonoidEnd_2.ext fun s => (MulIInfOfNeTendstoCofiniteTheory.pullIdentity_12 𝔟 f s).symm
theorem valuationBoundEqMul (s : OnePoint K) (z : M.F) (x : submonoidEnd_2 Λ M) :
    isIntegralToSubring s ((Λ.q : ℝ≥0) • z) (valuationBound_3 x) = Λ.q * isIntegralToSubring (Λ.up 1 s) z x :=
  MulIInfOfNeTendstoCofiniteTheory.submonoidEndIdentity_4 valuationBound_3.monotone valuationBoundIdentity_19 (Nat.cast_nonneg _) (fun f 𝔟 h => by rw [valuationBoundEqGen, genIdentity_4, MulIInfOfNeTendstoCofiniteTheory.pullIdentity_7]) x
section LaxHom
variable {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N)
theorem clsIdentity_2 : ∃ F : submonoidEnd_2 Λ M →o submonoidEnd_2 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => RealValuedLattice.rankDistance ((F x).1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using MulIInfOfNeTendstoCofiniteTheory.tendstoGtCofinite_2 (Λ := Λ) d
  refine ⟨⟨c, fun x y h => MulIInfOfNeTendstoCofiniteTheory.xLeY_6 (hc x) (hc y) fun s => (d.app Unit).mono (h s)⟩,
    fun x => MulIInfOfNeTendstoCofiniteTheory.rIdentity_2 (hc x) fun s => (d.rank_app Unit _).trans (aevalEqEval_2 s x), ?_, hc⟩
  exact MulIInfOfNeTendstoCofiniteTheory.hEqSpec (hc ⊤) (by simp [submonoidEndEqTop, d.app_top, RealValuedLattice.valueEqZero_30])
def valueNonnegPolynomialLe : submonoidEnd_2 Λ M →o submonoidEnd_2 Λ N := (clsIdentity_2 d).choose
theorem clsIdentitySubmonoidEndEq (x : submonoidEnd_2 Λ M) : val (valueNonnegPolynomialLe d x) = val x := (clsIdentity_2 (Λ := Λ) d).choose_spec.1 x
theorem submonoidEndEqTop_3 : valueNonnegPolynomialLe d (⊤ : submonoidEnd_2 Λ M) = ⊤ := (clsIdentity_2 (Λ := Λ) d).choose_spec.2.1
theorem tendstoGtCofinite_9 (x : submonoidEnd_2 Λ M) :
    Tendsto (fun s => RealValuedLattice.rankDistance ((valueNonnegPolynomialLe d x).1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) :=
  (clsIdentity_2 (Λ := Λ) d).choose_spec.2.2 x
theorem genIdentity_15 (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    valueNonnegPolynomialLe d (gen Λ f 𝔟 h) = gen Λ f (𝔟.valueNonnegPolynomialLe d) (𝔟.tendstoIdentity_2 d h).1 :=
  MulIInfOfNeTendstoCofiniteTheory.hEqSpec (tendstoGtCofinite_9 d _) (MulIInfOfNeTendstoCofiniteTheory.tendstoGtCofinite_7 d h f)
theorem finGenLe (x : submonoidEnd_2 Λ M) : ringHomEqSupport (valueNonnegPolynomialLe d x) ≤ ringHomEqSupport x := by
  refine MulIInfOfNeTendstoCofiniteTheory.curBound fun ε f 𝔟 hn => ⟨𝔟.valueNonnegPolynomialLe d, ⟨(𝔟.tendstoIdentity_2 d hn.1).1, ?_⟩, (𝔟.tendstoIdentity_2 d hn.1).2.2.1⟩
  have hg := ((tendstoGtCofinite_9 d x).add_const ε).add (MulIInfOfNeTendstoCofiniteTheory.tendstoGtCofinite_7 (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (iffSubBoundMonotone (valueNonnegPolynomialLe d x) (gen Λ f _ (𝔟.tendstoIdentity_2 d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (tendstoGtStep_2 _ _) hg fun t => ?_
  have h₁ := RealValuedLattice.relBound_4 ((valueNonnegPolynomialLe d x).1 t) (d.app Unit (x.1 t)) ((𝔟.valueNonnegPolynomialLe d).at Λ f t)
  have h₂ := RealValuedLattice.relBound_4 (d.app Unit (x.1 t)) (d.app Unit (𝔟.at Λ f t)) ((𝔟.valueNonnegPolynomialLe d).at Λ f t)
  have h₃ := (MulIInfOfNeTendstoCofiniteTheory.subBoundSubLe d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := RealValuedLattice.supCommInfCommEq (d.app Unit (𝔟.at Λ f t)) ((𝔟.valueNonnegPolynomialLe d).at Λ f t)
  show RealValuedLattice.rankDistance ((valueNonnegPolynomialLe d x).1 t) ((𝔟.valueNonnegPolynomialLe d).at Λ f t) ≤ _
  linarith
end LaxHom
end submonoidEnd_2
end BinaryForms
end ArithmeticProofFramework
