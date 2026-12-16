import P.GaussianGeometryMethod.LiftsAndGenerators.SubgroupEquivArithmetic
import P.GaussianGeometryMethod.LiftsAndGenerators.MemInterDependsOn

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction RenamingInvSmulEqIffTheory
open ArithmeticProofFramework.ResidueGeometry (pairVariables submoduleSize)

theorem submoduleSizeMono : HeightTransferCondition_55 := by
  classical
  intro hM hT hX numInProof_5 A n S I₀ I y δ e m hI finrankLog_3 withTopInProof_4
  have sub : ResidueGeometry.IsDeterminedBy (submoduleSize I₀) (submoduleSize I) :=
    submoduleSize_2 ((ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have algebraMapInProof_147 : ∀ (P : A.PrImpl) (k : subgroupEquiv), A.resInProof P (k • y) = k • A.resInProof P y := fun P k => A.resIdentity_5 P k y
  refine ⟨?_, fun hAddLeFoldl h hMap => ?_⟩
  · obtain ⟨B1Impl, hB1, h1⟩ := withTopInProof_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.valuationIdentity_6 S.W (fun P J => P ∉ B1Impl →
        ∃ (Γ : Type) (V : MixedSampleSpace → Γ) (w : (A.finrankBound P).M.F), DependsOn V (J : Set MixedAlphabetIndex) ∧
        Indep V (ResidueGeometry.submoduleSize I) ∧
        (∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → moveVar h V = V → h • w = w) ∧
        (∀ g : subgroupEquiv, DifferentiableOnIccCondition I₀ g → Indep (moveVar g V) (pairVariables V (submoduleSize I₀)) → dist w (g • w) ≤ δ) ∧
        dist (A.resInProof P y) w ≤ e)
      (fun P J J' hJImpl hq hP => by
        obtain ⟨Γ, V, w, hE, hrestImpl⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.dependsOnInProof_10 hE hJImpl, hrestImpl⟩)
      (fun P hP => by
        by_cases logHeightInProof_8 : P ∈ B1Impl
        · exact ⟨∅, fun h => absurd logHeightInProof_8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestImpl⟩ := h1 P hP logHeightInProof_8
          obtain ⟨J, hJImpl⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJImpl, overIndep_2, hrestImpl⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResidueGeometry.existsDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Impl : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have onePointInfty_2 : Arithmetic.E.UnivFilterCondition.DisjointRenamingCondition I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Impl, (ResidueGeometry.EquivPermCondition.renaming hEx).1⟩
    refine ⟨g, onePointInfty_2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmoduleFinrankBound : S.EvalGtNcardCondition m fun P => ∃ (Γ : Type) (V : MixedSampleSpace → Γ) (w : (A.finrankBound P).M.F),
        DependsOn V (N₀ : Set MixedAlphabetIndex) ∧ Indep V (ResidueGeometry.submoduleSize I) ∧
        (∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → moveVar h V = V → h • w = w) ∧
        (∀ g : subgroupEquiv, DifferentiableOnIccCondition I₀ g → Indep (moveVar g V) (pairVariables V (submoduleSize I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.resInProof P y) w ≤ e :=
      ⟨B1Impl, hB1, fun P hP logHeightInProof_8 => hN₀ P hP logHeightInProof_8⟩
    refine hK.mono (hK.and hSubmoduleFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesInProof_23, overIndep_2, hfix, homogeneousComponentMemMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algebraMapInProof_147 Q g] at h2b
    have hDependsOnIdentity_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
      Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.dependsOnInProof_10 primesInProof_23 (Finset.subset_union_right.trans hsub)
    obtain ⟨matrixInProof_172, free⟩ := hX V I ((I ∪ N₀) \ I) K' g hd1Impl hd2Impl hDependsOnIdentity_6 hEx overIndep_2
    have neBotIffMemIff := matrixInProof_172.mono hI
    have copy : Indep (moveVar g V) (pairVariables V (submoduleSize I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (submoduleSize_2 hDependsOnIdentity_6 _ _ e)
      (submoduleSize_2 ((ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, pairVariables (moveVar g V) V, w ⊞₂ g • w, (copy.elimInProof overIndep_2).1, fun h hMap hh => ?_, fun g' copyInProof =>
      (numInProof_5 (A.finrankBound Q) V I₀ w δ (overIndep_2.mono (fun _ _ e => e) sub) hfix homogeneousComponentMemMove).2 g g' neBotIffMemIff copyInProof (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hMap hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((neBotIffMemIff.fderivIdentity.mul hMap).mul neBotIffMemIff) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := GaussianGeometry.subgroupEquivNatAbsEq_2 (A.finrankBound Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RadialMetricAction.distBound (A.resInProof Q y) (g • A.resInProof Q y) w (g • w)
      have b1Impl := _root_.dist_smul g (A.resInProof Q y) w
      have triImpl := dist_triangle (A.resInProof Q (y ⊞₂ g • y)) (A.resInProof Q y ⊞₂ g • A.resInProof Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homogeneousComponentMemMove, hdist⟩, -, -, distInProof_13, -⟩ :=
      hK.cardInProof_4 (hK.and withTopInProof_4 hTr) hAddLeFoldl
    rw [algebraMapInProof_147 P h] at distInProof_13
    have hx := (numInProof_5 (A.finrankBound P) V I₀ x δ (overIndep_2.mono (fun _ _ e => e) sub) hfix homogeneousComponentMemMove).1 h hMap
    have a1 := dist_triangle4 (A.resInProof P y) x (h • x) (h • A.resInProof P y)
    have b1Impl := _root_.dist_smul h x (A.resInProof P y)
    have b2Impl := dist_comm x (A.resInProof P y)
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
