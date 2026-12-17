import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem lamAddBound : IsCMConditionSchemeSettingCondition := by
  intro hS hE hX hB hPa hC hL hK hR hEvalGt L _ S G e ζ lam D
  obtain ⟨hd, -, -, hfarImpl, hPar_8, -, -⟩ := hS L S
  obtain ⟨hKeyIdentity_3, hLam_46, -, k2Impl, k3, k4, k5, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, addBound, zMod_4, hboundaryEq⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, f3Impl, f4⟩ := hEvalGt L S D.primInProof
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ rangeFinInf e ζ T W :=
    fun T W => by unfold rangeFinInf; positivity
  obtain ⟨x1, -, powBoundInProof_2⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.topIdentity
    · rw [if_pos h, if_pos ((k2Impl β).2.2 h), hboundaryEq q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((k2Impl β).2.1 h')]
  rw [f2] at x1
  rw [f2, f3Impl] at powBoundInProof_2
  have hA : G.A e ζ =
      rangeFinInf e ζ G.T (⨆ i, zMemRange S i) + rangeFinInf e ζ (LinearMap.funLeft L L G.π.symm) (mvPolynomialLeCard L S.topIdentity S.signIdentity) := by
    simp only [IsUnitCondition.A, rangeFinInf, powBoundInProof_2, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : matrixEqExp e ζ G.T (S.mvPowerSeries_2 2 0) =
      matrixEqExp e ζ G.T (⨆ i, zMemRange S i) + matrixEqExp e ζ (LinearMap.funLeft L L G.π.symm) (mvPolynomialLeCard L S.topIdentity S.signIdentity) := by
    simp only [matrixEqExp, powBoundInProof_2, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.topIdentity S.signIdentity G.π D.pos D.prim hLam_46 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (hPar_8 D.primInProof β hn).2 hβ
    ⟨(k2Impl β).2.2 hβ, h.2, (hfarImpl β hn h.1).2.1, (hfarImpl β hn h.1).2.2.1, k3 β hβ⟩
  have ind : iSupIndep (zMemRange S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), zMemRange S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, b1Impl, b2Impl, b3Impl⟩ := hB L _ _ e ζ G.T (zMemRange S) G.σ x1 hKeyIdentity_3 ind addBound
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) b3Impl
  have tr : ∀ i φ, G.PowFixesComponentVia 1 i φ → 0 < S.d i →
      rangeFinInf e ζ G.T (zMemRange S i) = rangeFinInf e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.wittVectorRangeBound i)) ∧
      matrixEqExp e ζ G.T (zMemRange S i) = matrixEqExp e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.wittVectorRangeBound i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((k5 1 i φ h).2.2 hi)).1
      fun v _ => (zMod_4 i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, finInf ζ (pull (S.X i) φ) ⊥ j = 0 by simp [finInf],
      zero_add] at this
    simp only [rangeFinInf, matrixEqExp, this, zMemRange, and_self]
  have le1Impl : ∀ i, G.σ i = i → rangeFinInf e ζ G.T (zMemRange S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (zMemRange S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (mvPolynomialLeCard L S.topIdentity S.signIdentity)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, rangeFinInf e ζ G.T (zMemRange S i) := sum_nonneg fun i _ => nn _ _
  have n2Impl := nn (LinearMap.funLeft L L G.π.symm) (mvPolynomialLeCard L S.topIdentity S.signIdentity)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ le1Impl i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, matrixEqExp e ζ G.T (zMemRange S i) ≤ 2000 * ∑ i with G.σ i = i, rangeFinInf e ζ G.T (zMemRange S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.primInProof.1 i).1.eq_or_lt with h | h
      · rw [f4 i h.symm]
        simp [matrixEqExp, rangeFinInf, show ∀ j, finInf ζ G.T ⊥ j = 0 by simp [finInf]]
      · obtain ⟨φ, hφ⟩ := k4 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((k5 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := k4 1 i hσ
      refine le_trans ?_ (le1Impl i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((k5 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := k4 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((k5 0 i φ hφ).2.2 h0)).2.1
      have c3Impl : finrank L (zMemRange S i) = finrank L ((S.X i).R 2 (S.wittVectorRangeBound i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have ofNatCond : (8 : ℝ) ≤ finrank L (zMemRange S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (zMemRange S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (zMemRange S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.existsMatrixFull.card : ℝ) ≤ 8 * rangeFinInf e ζ (LinearMap.funLeft L L G.π.symm) (mvPolynomialLeCard L S.topIdentity S.signIdentity) := by
      unfold IsUnitCondition.existsMatrixFull
      convert p2
    linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
