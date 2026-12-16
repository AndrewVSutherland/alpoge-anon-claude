module

public import P.RationalPointApproximation.FamilyResidueBounds.TriEqPow
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
export _root_.ArithmeticProofFramework.Ultralimits (triBound)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] (W : GaussianGeometry K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem onePointInfty_4 {Γ : Type} (Z : MixedSampleSpace → Γ) : lab W l Z = l • entropyFiltration W Z := rfl
omit [Field K] in
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (gEqInl : Function.Surjective f) : IsUniformLocal fun ω => f (E ω) :=
  h.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.mk' f add) gEqInl)
section IsCMCondition
variable {U V : MixedSampleSpace → ZMod q}

theorem labEqLog (h : IsUniformLocal U) : RadialMetricAction.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem addGt_2 (h : IsUniformLocal (pairVariables U V)) : IsUniformLocal (U + V) :=
  addMonoidHomMkGt h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem labIdentity_10 (h : IsUniformLocal (pairVariables U V)) : lab W l U ⊞₂ lab W l V = lab W l (pairVariables U V) := by
  rw [onePointInfty_4, onePointInfty_4, onePointInfty_4, (entropyFiltration_pair_and_orthogonal_of_indep (indepIff.1 h).2.2).1, boxIdentity]
theorem labIdentity_12 (ho : Odd q) (h : IsUniformLocal (pairVariables U V)) :
    lab W l (U - V) ⊞₂ lab W l (U + V) = lab W l U ⊞₂ lab W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : IsUniformLocal (pairVariables (U - V) (U + V)) := addMonoidHomMkGt h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [labIdentity_10 W l h, labIdentity_10 W l h', lab, lab]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := pairVariables U V x) (b := pairVariables U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triIdentity_7 {U' V' : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables U V)) (h' : IsUniformLocal (pairVariables U' V')) :
    RadialMetricAction.radius (triImpl p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      RadialMetricAction.radius (triImpl p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    ExportDependsOnTheory.residualByPowEqDecayLog h.1 h'.1 (ExportDependsOnTheory.bothInProof h h')
  rw [show moveVar g U + moveVar g V = moveVar g (U + V) from rfl, ← labEqZIdentity W g l (addGt_2 h).1,
    ← labEqZIdentity W g l (ExportDependsOnTheory.submoduleSubmoduleHA h).1,
    ← labEqZIdentity W g l (ExportDependsOnTheory.submoduleHASubmodule h).1, ← triIdentity_2, RadialMetricAction.radius, RadialMetricAction.radius]
  exact (congrArg (dist _) (valueEqZero_4 g).symm).trans (dist_smul g _ 0)
end IsCMCondition

section NameSpanChartKindData
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem coordEqValuationBound (a : ℕ) : entropyFiltration W (coordVar q a) = W.F (PartitionPath.F (coordinatePartition {coordIndex q a})) := by
  rw [entropyFiltration, ExportDependsOnTheory.setoidIff.1 (coordInProof hq a)]
theorem labCoord (a : ℕ) : L2Filtration.IsOpposite (lab W l (coordVar q a)) (l • negCoordinateFiltration W {coordIndex q a}) := by
  rw [onePointInfty_4, coordEqValuationBound hq]
  exact (W.valuationBound_30 _).smul l
private theorem matrixEqZero_124 {a b : ℕ} (h : a ≠ b) :
    RadialMetricAction.conePairing (lab W l (coordVar q a)) (lab W l (coordVar q b)) = 0 := by
  rw [onePointInfty_4, onePointInfty_4, coordEqValuationBound hq, coordEqValuationBound hq, matrixIdentity_9, W.matrixEqZero_14 (PartitionPath.zeroLeOneMove le_rfl)
    (PartitionPath.zeroLeOneMove le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2Filtration.PairingsCancelOnSteps (lab W l (coordVar q a)) (l • negCoordinateFiltration W {coordIndex q a}) (lab W l (coordVar q b)) := by
  rw [(labCoord l hq a).sEqStep, matrixEqZero_124 l hq h.symm, onePointInfty_4, coordEqValuationBound hq, matrixIdentity_9, negCoordinateFiltration,
    W.matrixEqZero_14 (PartitionPath.zeroLeOneMove le_rfl) (PartitionPath.submoduleCondition_2 le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end NameSpanChartKindData

def natDegreeIdentity (X Y Z : MixedSampleSpace → ZMod q) : Fin 4 → Fin 4 → MixedSampleSpace → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem finCasesEq_7 (X Y Z : MixedSampleSpace → ZMod q) (i j : Fin 4) : natDegreeIdentity X Y Z i j = natDegreeIdentity X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MixedSampleSpace → ZMod q} (h : IsUniformLocal (pairVariables U V)) :
    RadialMetricAction.radius (triImpl 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : IsUniformLocal fun ω (α : Fin 3) => ![coordVar q 0, coordVar q 1, coordVar q 2] α ω := by
    convert coordGt hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide : 1 ≠ 0)) (labCoord_2 l hq (by decide : 2 ≠ 0))
    (labCoord_2 l hq (by decide : 2 ≠ 1)) (matrixEqZero_124 l hq (by decide : 0 ≠ 1))
    (matrixEqZero_124 l hq (by decide : 2 ≠ 0)) (matrixEqZero_124 l hq (by decide : 2 ≠ 1))
  have hAbel := matrixEqZero_124 (W := W) l hq (by decide : 0 ≠ 1)
  have hAbel_2 := matrixEqZero_124 (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := matrixEqZero_124 (W := W) l hq (by decide : 1 ≠ 2)
  generalize coordVar q 0 = X at *
  generalize coordVar q 1 = Y at *
  generalize coordVar q 2 = Z at *
  have P₀ : IsUniformLocal (pairVariables (X - Z) (Y - X)) := addMonoidHomMkGt hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : IsUniformLocal (pairVariables (X - Z) (Y + Z)) := addMonoidHomMkGt hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : IsUniformLocal (pairVariables (Y - Z) (X + Z)) := addMonoidHomMkGt hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : IsUniformLocal (pairVariables (Y - X) (X + Z)) := addMonoidHomMkGt hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : IsUniformLocal (pairVariables X Z) := addMonoidHomMkGt hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : IsUniformLocal (pairVariables Y Z) := addMonoidHomMkGt hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : IsUniformLocal (pairVariables Y X) := addMonoidHomMkGt hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := triIdentity_7 W l 2 h P₀
  have e₁ := triIdentity_7 W l 2 h P₁
  have e₂ := triIdentity_7 W l 2 h P₂
  have e₃ := triIdentity_7 W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := triBound W.mass (fun i j => lab W l (natDegreeIdentity X Y Z i j))
    fun i j => congrArg (lab W l) (finCasesEq_7 X Y Z i j)
  simp only [natDegreeIdentity, Matrix.cons_val] at c
  rw [labIdentity_12 W l ho A, labIdentity_12 W l ho B, labIdentity_12 W l ho C,
    boxMidIdentityEq (lab W l Y) (lab W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : MixedSampleSpace → ZMod q} (hE : IsUniformLocal E) => labEqLog W l hE
  linarith [powEqMatrix (lab W l X) (lab W l Z), powEqMatrix (lab W l Y) (lab W l Z),
    powEqMatrix (lab W l X) (lab W l Y), n (ExportDependsOnTheory.submoduleSubmoduleHA A),
    n (ExportDependsOnTheory.submoduleHASubmodule A), n (ExportDependsOnTheory.submoduleSubmoduleHA B),
    n (ExportDependsOnTheory.submoduleSubmoduleHA P₀), n (ExportDependsOnTheory.submoduleHASubmodule P₀),
    n (ExportDependsOnTheory.submoduleHASubmodule P₁), n (ExportDependsOnTheory.submoduleSubmoduleHA P₂),
    n (ExportDependsOnTheory.submoduleHASubmodule P₂), n (addGt_2 C)]
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory
