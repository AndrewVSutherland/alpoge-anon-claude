module
public import P.SmallPlaneModels.ChartEquations.ValueDvdDerivative
public import P.SmallPlaneModels.ChartEquations.AlgebraMapGt
public import P.SmallPlaneModels.ChartEquations.DependsOnMeasureCondition

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace SizeLeSizeAdmissibleAdmissibleData

variable {s : BasisBranchData} {d : ℕ} {Ω : Type} (V : SizeLeSizeAdmissibleAdmissibleData s d Ω)

abbrev algebraMapValue_2 (o : Ω) : V.SubringCarrier →+* (V.X o).existsCharZeroIsAlgClosed_2 :=
  (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2).comp (V.valueImpl o)

theorem mapRingHomIdentity_47 (o : Ω) (p : V.SubringCarrier[X][Y]) :
    p.map (mapRingHom (V.algebraMapValue_2 o)) =
      (p.map (mapRingHom (V.valueImpl o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end SizeLeSizeAdmissibleAdmissibleData

namespace LamLogCardBoundAdmissibleData

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem coreEqValue (hs : s.LinearIndependentCondition) (V : LamLogCardBoundAdmissibleData hT s d Ω) :
    ∃ (x : s.σ.EqnNumUnitIrredCases → V.SubringCarrier) (y : s.β.CoeffValueInverseIrredCases → V.SubringCarrier)
      (KInProof : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, Fin (branchInProof s.σ.g k.1) → ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2) → V.SubringCarrier)
      (t : ∀ o, (V.X o).F) (W : s.σ.mvPowerSeries_2 → ∀ o, (V.X o).K),
      DepTauCardDepData.Core x ∧ DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition y x ∧ (∀ k, DepTauCardDepData.LinearIndependentAdjoinCondition x (fun a => s.basis ⟨k, a⟩) (KInProof k)) ∧
      (∀ c o, (DepTauCardDepData.kerEqIdeal x c).map (mapRingHom (V.valueImpl o)) = (V.C o).G c) ∧
      (∀ o, (DPosEtaTopIrredData.monomialCoeff y).map (V.valueImpl o) = (V.C o).π) ∧
      (∀ o i, V.valueImpl o (DPosEtaTopIrredData.valueInProof y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • arithmeticInProof_11 (V.e o) (V.normLePow c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.inlInf →
        aevalAeval ((V.C o).toAffinePoint_4 c) ((V.C o).toAffinePoint_5 c) ((DepTauCardDepData.polynomialMvPolynomial_4 x c u).map (mapRingHom (V.valueImpl o))) *
          derivationRatFunc (V.X o).F (V.X o).x ((V.C o).toAffinePoint_4 c) ^ s.σ.wt u =
        W u o * (V.C o).existsIsRelPrimePderiv c ^ (s.σ.wt u * s.σ.irredInProof) := by
  classical
  obtain ⟨G, -, hMapRingHomIdentity⟩ := V.specIffMvPolynomial
  obtain ⟨t, ht0Impl, htbImpl⟩ := V.genEqAlgebraMap
  choose SubfieldExplicitInequalities hNBound_5 using fun cjImpl : s.σ.Γ × Fin 3 => V.existsCoeffConditionMapRingHom hMapRingHomIdentity (by norm_num : 0 < 4) (htbImpl cjImpl.1 cjImpl.2)
  choose mulIdentity hMulIdentityEqSqrt using fun i : BranchCarrier s.σ.g =>
    V.existsCoeffConditionMapRingHom hMapRingHomIdentity (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun cjImpl : s.σ.Γ × Fin 3 => s.σ.s cjImpl.1 cjImpl.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.mvPowerSeries_2 → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun cjImpl : s.σ.Γ × Fin 3 => s.σ.s cjImpl.1 cjImpl.2) s.basis)
      (Sum.elim (fun cjImpl o => t o • arithmeticInProof_11 (V.e o) (V.normLePow cjImpl.1) cjImpl.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.mvPowerSeries_2 → V.SubringCarrier[X][Y], N = Function.extend
      (Sum.elim (fun cjImpl : s.σ.Γ × Fin 3 => s.σ.s cjImpl.1 cjImpl.2) s.basis) (Sum.elim SubfieldExplicitInequalities mulIdentity) 0 := ⟨_, rfl⟩
  have hsizeInProof_2 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have hWcImpl : ∀ o c j, W (s.σ.s c j) o = t o • arithmeticInProof_11 (V.e o) (V.normLePow c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have hWDvdN : ∀ u, CoeffCondition_5 (s.σ.wt u * s.σ.irredInProof ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).bijectiveKer (s.σ.wt u) ∧
      (V.X o).DegreeLtDegreeCoeffConditionLaData ((V.C o).toAffinePoint_4 s.σ.chartSize) ((V.C o).toAffinePoint_5 s.σ.chartSize)
        ((V.C o).G s.σ.chartSize) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.valueImpl o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun cjImpl : s.σ.Γ × Fin 3 => s.σ.s cjImpl.1 cjImpl.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.hEqInProof_3]
        exact ⟨(hNBound_5 (c, j)).1, fun o => ⟨(htbImpl c j).mem o, (hNBound_5 (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.hBasisIdentity]
        exact ⟨(hMulIdentityEqSqrt i).1, fun o => ⟨(V.bounded i).mem o, (hMulIdentityEqSqrt i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).insertLeSpan (ht0Impl o) (fun u => ((hWDvdN u).2 o).1) (fun u => ((hWDvdN u).2 o).2)
    (fun c j => hWcImpl o c j)
  have analyticAtInProof_74 : s.σ.MapRingHomCondition V.algebraMapValue_2 (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_5 s.σ.chartSize)) G N := by
    intro o
    simp only [V.mapRingHomIdentity_47, hMapRingHomIdentity]
    exact (hat o).1
  have hB : EqZeroSolveMatrixMapRingHomData V.algebraMapValue_2 := algebraMapGt_19 (fun o => (V.X o).F) V.J (fun o => (V.X o).existsCharZeroIsAlgClosed_2)
  obtain ⟨π, -, hπ⟩ := subringInProof_31.aevalEqPolynomial_3 (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.aevalMemValuationSubring
  have hSubringIdentity_42 : CoeffNatDegreeCondition s.β.d π := subringInProof_31.valueGt.transitionMapMinpolyBound fun o => by
    rw [hπ o]; exact (V.C o).monic
  have distCone := V.algebraMapGt_25 hπ (a := fun i => ⟨fun o => (V.C o).a i, V.isRightMembership i⟩) fun o i => rfl
  obtain ⟨x, y, polynomialPadicAlgCl_2, redInProof_16, hConeMemRange, hnum, aevalEqEvalEval, hvalImpl, hSubalgebraEqBy_12⟩ :=
    DPosEtaTopIrredData.flatLeCard s.β hs.largeImpl hs.indepFunGt analyticAtInProof_74 hB (fun u => (hWDvdN u).1) hSubringIdentity_42.1 hSubringIdentity_42.2 distCone
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.inlInf := fun i ⟨l, hl⟩ => hs.ne l i hl
  have hsecImpl : ∀ c j, s.σ.s c j ∉ Set.range s.β.inlInf := fun c j ⟨l, hl⟩ => hs.indepFunGt.ne c j l hl
  have hind : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, ∃ L : Fin (branchInProof s.σ.g k.1) → ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2) → V.SubringCarrier,
      DepTauCardDepData.LinearIndependentAdjoinCondition x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine hSubalgebraEqBy_12.existsCharZeroIsAlgClosed_6 hB (fun a => s.hBasisIdentity ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).algebraMapEqOne_7 s.σ.chartSize)
    have hli := linearIndependentGtAlgebraMap (V.X o).existsCharZeroIsAlgClosed_2 (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.chartSizeMapRingHom V.algebraMapValue_2
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_5 s.σ.chartSize)) (DepTauCardDepData.kerEqIdeal x) o k.1
        (DepTauCardDepData.chartSize_2 x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          derivationRatFunc (V.X o).existsCharZeroIsAlgClosed_2 (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((hWDvdN (s.basis ⟨k, a⟩)).2 o).2
      rw [s.hBasisIdentity, hsizeInProof_2] at hN'
      simp only [DepTauCardDepData.chartSizeMapRingHom, DepTauCardDepData.chartSize_4]
      rw [hnum _ (hbasis _), hConeMemRange, V.mapRingHomIdentity_47, V.mapRingHomIdentity_47, hMapRingHomIdentity]
      exact (V.C o).algebraMapIdentity_265 _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).existsCharZeroIsAlgClosed_2 _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose KInProof frInProof_2 using hind
  have hUNotMemRange : ∀ o c u, u ∉ Set.range s.β.inlInf →
      aevalAeval ((V.C o).toAffinePoint_4 c) ((V.C o).toAffinePoint_5 c) ((DepTauCardDepData.polynomialMvPolynomial_4 x c u).map (mapRingHom (V.valueImpl o))) *
        derivationRatFunc (V.X o).F (V.X o).x ((V.C o).toAffinePoint_4 c) ^ s.σ.wt u =
      W u o * (V.C o).existsIsRelPrimePderiv c ^ (s.σ.wt u * s.σ.irredInProof) := by
    intro o c u hu
    have e1 : ∀ c, DepTauCardDepData.kerEqIdeal (fun l => V.algebraMapValue_2 o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2)) := fun c => by
      rw [DepTauCardDepData.mapRingHomIdentity_4, hConeMemRange, V.mapRingHomIdentity_47, hMapRingHomIdentity]
    have e2 : ∀ u, u ∉ Set.range s.β.inlInf → DepTauCardDepData.chartSize_2 (fun l => V.algebraMapValue_2 o (x l)) u =
        ((N u).map (mapRingHom (V.valueImpl o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2)) :=
      fun u hu => by rw [DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_6, ← DepTauCardDepData.chartSize_2, hnum u hu, V.mapRingHomIdentity_47]
    have e1' : DepTauCardDepData.kerEqIdeal (fun l => V.algebraMapValue_2 o (x l)) =
        fun c => (DepTauCardDepData.kerEqIdeal x c).map (mapRingHom (V.algebraMapValue_2 o)) :=
      funext fun c => DepTauCardDepData.mapRingHomIdentity_4 _ _ _
    have e2' : DepTauCardDepData.chartSize_2 (fun l => V.algebraMapValue_2 o (x l)) =
        fun u => (DepTauCardDepData.chartSize_2 x u).map (mapRingHom (V.algebraMapValue_2 o)) :=
      funext fun u => DepTauCardDepData.mapRingHomIdentity_6 _ _ _ _
    have hA := hSubalgebraEqBy_12 o
    rw [← e1', ← e2'] at hA
    have hMapRingHom_5 := (polynomialPadicAlgCl_2.map (V.algebraMapValue_2 o)).valueChartMonic hA
    have hcs : ∀ c, s.σ.chartSize_3 (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_5 s.σ.chartSize))
        (DepTauCardDepData.kerEqIdeal (fun l => V.algebraMapValue_2 o (x l))) (DepTauCardDepData.chartSize_2 (fun l => V.algebraMapValue_2 o (x l))) c =
        s.σ.chartSize_3 (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_4 s.σ.chartSize))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).toAffinePoint_5 s.σ.chartSize))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2)))
        (fun u => ((N u).map (mapRingHom (V.valueImpl o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2))) c :=
      fun c => funext fun j => by
        simp only [DepTauCardDepData.chartSize_3, DepTauCardDepData.chartSize_4]
        rw [e1, e2 _ (hsecImpl c j)]
    refine (V.C o).aevalAevalEqPow_2 hMapRingHom_5 e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((hWDvdN u).2 o).2 c
      (by rw [DepTauCardDepData.mapRingHomIdentity_6, V.mapRingHomIdentity_47])
    · simp only [DepTauCardDepData.toAffinePoint_4]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [DepTauCardDepData.toAffinePoint_5]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, KInProof, t, W, polynomialPadicAlgCl_2, redInProof_16, frInProof_2, fun c o => by rw [hConeMemRange, hMapRingHomIdentity], fun o => by rw [aevalEqEvalEval, hπ],
    fun o i => by rw [hvalImpl]; rfl, ht0Impl, hsizeInProof_2, hWcImpl, hUNotMemRange⟩

end LamLogCardBoundAdmissibleData

end Arithmetic.CurveReduction
