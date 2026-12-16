module

public import P.PrimeDigitModels.StableGLModPrimePower.Subfield2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvConeTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry ResidueGeometry.LevelLift
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l η' l' : ℝ} {D : PrimeDigitModel W}
  {G : PrimePowerFiltrationRule W j}

variable [W.IsDense] {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem subfieldInProof_3.topInProof_2 (hΦ : subfieldInProof_3 O η' l' u Φ) : IsPolarToInvariants Φ := by
  obtain ⟨Ξ, hyInProof_2, R⟩ := existsSubmoduleZModSubgroupZMod W j 2
  have a := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η' l') (unfoldFunProp (p := p) η' l')
  have b := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η' l') (IsBoundedWeight.const (p := p) 0)
  have two := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  have isOpenMemTarget : IsAsymptotic Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.renamingZIdentity (submoduleMatrix_18 (spanRange_5 a).eqv (spanRange_5 b).eqv two.valuationIdentity_2))).trans hΦ.isOpenMemTarget
  simpa using isOpenMemTarget.topInProof_2 R.topInProof ((evalIffSmul R.topInProof).box _ (R.submoduleZMod_35 D a two_pos) _
    (R.submoduleZMod_35 D b one_lt_two)) (matrixCondition_12 (spanRange_5 a) (spanRange_5 b) two.valuationIdentity_2) R.inv 0
private theorem finrankIdentityEqSubmoduleSubfield_4 (i : ℕ) : column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 0 = basisVec 0 + basisVec (2 * i + 2) ∧
    column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 1 = basisVec 1 + basisVec (2 * i + 3) := by
  rw [finrankIdentityIdentity, finrankIdentityIdentity, (finrankIdentityEqSubmoduleSubfield_2 i).1, (finrankIdentityEqSubmoduleSubfield_2 i).2.1]
  exact ⟨(finrankIdentityEqSubmoduleSubfield i).1, (finrankIdentityEqSubmoduleSubfield i).2.1⟩
include h hG
theorem subfieldInProof_3.move (hΦ : subfieldInProof_3 O η' l' u Φ) (g : stableGLModPow p j) :
    stableGLToRenaming _ evenEmbedding g • Φ ∈ prodMapInProof G g {0, 1} (hiEndNNReal η' l') ∧
    O.embed (stableGLToRenaming _ evenEmbedding g • Φ) = zModSubmoduleZMod O η' l' (column g 0) (column g 1) ∧
      (matrixZModSubgroupZMod_2 g 0 1).subringInProof_3 (stableGLToRenaming _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using prodMapInProof.move h hG hΦ.isUnitComap g, ?_, by simpa [FamElimInrDepNilData.subringInProof_3, matrixZModSubgroupZMod_2] using hΦ.on⟩
  rw [LiftingModel.embed, ← subgroupZModEqMatrixZMod, ← O.T.stepEq, ← LiftingModel.embed, hΦ.grImpl, zModSubmoduleZMod, zModSubmoduleZMod,
    ← eqvSubfieldEq h hG g (zModNeZero_2 0), ← eqvSubfieldEq h hG g (zModNeZero_2 1),
    ← O.actEqMove h hG (unfoldFunProp η' l') g (zModNeZero_2 0)]
  simp only [Action.smul, FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity_2]
theorem addIdentity_83 (i : ℕ) :
    zModSubmoduleZMod O η' l' (basisVec 0 + basisVec (2 * i + 2)) (basisVec 1 + basisVec (2 * i + 3)) ⊞₂
            zModSubmoduleZMod O η' l' (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) =
      zModSubmoduleZMod O η' l' (basisVec 0) (basisVec 1) ⊞₂ zModSubmoduleZMod O η' l' (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) := by
  have hψ := unfoldFunProp (p := p) η' l'
  have comapBoundZeroLeOneLe : ∀ {a b : VectorModPow p j}, reduceModP a ≠ 0 → reduceModP b ≠ 0 →
      O.Z.SuccCondition (hiEndNNReal η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.succCondition.cone.smul _ _ (succCondition_3 O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := finrankIdentityEqSubmoduleSubfield_3 (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![reduceModP (basisVec 0 : VectorModPow p j), reduceModP (basisVec (2 * i + 2) : VectorModPow p j)] := linearIndependentZMod 1 (by omega)
  have mvPolynomialDvdAeval := linearIndependentZMod (subgroupZMod_12 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := finrankIdentityEqSubmoduleZMod (O := O) h hG (subgroupZMod_12 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at mvPolynomialDvdAeval
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), evenForm, evenForm, formEqSym,
    formEqSym] at sh
  rw [zModSubmoduleZMod, zModSubmoduleZMod, zModSubmoduleZMod, indNeZeroEq hψ (comapBoundZeroLeOneLe (b₀ ▸ zModNeZero _ 0) (b₁ ▸ zModNeZero _ 1))
      (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _)) mvPolynomialDvdAeval (i := 0) (by simp [zModIdentity_4, zModEqFinsupp])
      (by simp [zModEqFinsupp]),
    indNeZeroEq hψ (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _)) (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _))
      base (i := 0) (by simp [zModEqFinsupp]) (by simp [zModEqFinsupp]), zModIdentity_4, O.Z.addIdentity_9 hψ base,
    ← boxIdentity, ← boxIdentity, sh]
  have up := (hG.matrixGtIndicatorBase h j.le_succ).2.1
  have e := singleIdentity_21 (leSuccSubmoduleZMod h hG) (leSuccSubmoduleZMod h hG) (leSuccSubmoduleZMod h hG).eqv (leSuccSubmoduleZMod h hG).eqv up up _ _
    ((generalPositionSubmoduleZMod zero_ne_one).evalEqZero (generalPositionSubmoduleZMod (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (disjointInProof_3 (by omega))).valuationIdentity_2
  congr 2
  exact (congrArg O.embed e).trans (finrankIdentityEqSubmoduleZMod h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem subfieldInProof_3.flat (hΦ : subfieldInProof_3 O η' l' u Φ) (i : ℕ) :
    stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i * subgroupZMod_13 p j i) • Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ =
      Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := finrankIdentityEqSubmoduleSubfield_3 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := finrankIdentityEqSubmoduleSubfield_2 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := finrankIdentityEqSubmoduleSubfield_4 (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (subgroupZMod_7 p j i * subgroupZMod_13 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (subgroupZMod_13 p j i)
  have pB := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have powBoundInProof_14 := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : submoduleAddSubmonoid (subgroupZMod_12 p j i) s = submoduleAddSubmonoid 1 s := by
    refine rangeEqAeval (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (aevalIdentityIffValuationBound 1 z₀) (aevalIdentityIffValuationBound 1 w₀)
    · rw [b₁]; exact add_mem (aevalIdentityIffValuationBound 1 z₁) (aevalIdentityIffValuationBound 1 w₁)
    · rw [B₂]; exact aevalIdentityIffValuationBound 1 w₀
    · rw [B₃]; exact aevalIdentityIffValuationBound 1 w₁
    · have m := sub_mem (aevalIdentityIffValuationBound (subgroupZMod_12 p j i) z₀) (aevalIdentityIffValuationBound _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (aevalIdentityIffValuationBound (subgroupZMod_12 p j i) z₁) (aevalIdentityIffValuationBound _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ aevalIdentityIffValuationBound (subgroupZMod_12 p j i) w₀ :)
    · exact (B₃ ▸ aevalIdentityIffValuationBound (subgroupZMod_12 p j i) w₁ :)
  have L := prodMapInProof.uMembership (prodMapInProof.aevalIdentity_2 h hG sp (prodMapInProof.box h hG (by simp) pB powBoundInProof_14))
  rw [← dist_eq_zero, ← (distIdentity_9 h hG O.T L (prodMapInProof.uMembership (prodMapInProof.box h hG (by simp) hΦ.isUnitComap n₁))).1,
    (distIdentity_9 h hG O.T (prodMapInProof.uMembership pB) (prodMapInProof.uMembership powBoundInProof_14)).2.1,
    (distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (prodMapInProof.uMembership n₁)).2.1, dist_eq_zero]
  change O.embed _ ⊞₂ O.embed _ = O.embed _ ⊞₂ O.embed _
  rw [g₁, g₂, hΦ.grImpl, f₀, f₁, c₀, c₁, addIdentity_83 h hG]
theorem subfieldInProof_3.aevalEqU (hΦ : subfieldInProof_3 O η' l' u Φ) : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hfarImpl⟩ := atTopIdentity (p := p) (j := j) I
  have signIdentity := hfarImpl i le_rfl
  obtain ⟨-, -, a₂⟩ := finrankIdentityEqSubmoduleSubfield (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := finrankIdentityEqSubmoduleSubfield_2 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := finrankIdentityEqSubmoduleSubfield_4 (p := p) (j := j) i
  have subalgebraEqTop := generalPositionSubmoduleZMod (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, moveVar γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have realInProof_67 := keep hγ
  have valueEqZero_52 := keep (Renaming.zIdentity_2 hI signIdentity.symm subalgebraEqTop.mvPolynomialEqZero)
  have hSubgroupZModIdentity_4 := submoduleZModFinrankIdentity_5 (subgroupZMod_13 p j i) zero_ne_one
  rw [c₀, c₁] at hSubgroupZModIdentity_4
  have hLtSuccSelfIdentity : RenamingDisjointCondition (flatInProof p j (2 * i + 2) (2 * i + 3)) (stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ) :=
    subringIff.1 ((FamElimInrDepNilData.subringIff_2 (hSubgroupZModIdentity_4.symm.trans subalgebraEqTop.is) (subgroupPowBoundEq (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have hSubgroupZModIdentity_2 := submoduleZModFinrankIdentity_5 (subgroupZMod_7 p j i * subgroupZMod_13 p j i) zero_ne_one
  rw [f₀, f₁, evenForm, evenForm, formEqSym, formEqSym] at hSubgroupZModIdentity_2
  have hSubgroupZModIdentity := subgroupPowBoundEq (g := subgroupZMod_7 p j i * subgroupZMod_13 p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [finrankIdentityIdentity, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [finrankIdentityIdentity, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [finrankIdentityIdentity, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have zIdentity_18 := yIdentity_8 (hΦ.move h hG _).2.2 (fun ω => hSubgroupZModIdentity_2 ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (realInProof_67 ω)) (congrArg Prod.fst (valueEqZero_52 ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (realInProof_67 ω)) (congrArg Prod.snd (valueEqZero_52 ω))))
    fun a b e => hSubgroupZModIdentity ▸ disjointRight hI signIdentity (hSubgroupZModIdentity ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [isometrySmulLipschitzWithEq] at e
  rw [zIdentity_18, hLtSuccSelfIdentity γ I hI signIdentity, hΦ.flat h hG i] at e
  have off := hΦ.on.existsMvPolynomialAeval (W := W) (disjointInProof_3 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (distIdentity_21 (hΦ.topInProof_2.g _) (subringIff.2 hLtSuccSelfIdentity) (iffInvOneOneSmul.2 (off.g hI signIdentity))
    (iffInvOneOneSmul.2 off)).1
  rw [boxMidIdentityEq _ (γ • Φ), boxMidIdentityEq _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvConeTheory
