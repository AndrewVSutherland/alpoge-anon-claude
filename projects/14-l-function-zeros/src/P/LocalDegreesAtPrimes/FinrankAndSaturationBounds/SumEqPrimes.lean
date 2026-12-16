module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ENNRealLeRel

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

theorem sumEqPrimes {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.subalgebraMvPolynomial (atTopElim p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.sumR) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = FiniteMassSubmoduleSystem.rank (E.saturatedHullFamily e e) - FiniteMassSubmoduleSystem.rank (E.sections e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.localImageDefectENNReal ℓ (monomialRow p e) (E.sections e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = FiniteMassSubmoduleSystem.rank (subInProof_77 E.toData (d + 1) m (d + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (d + 1)) ∧
      E.sections (d + 1) ≤ subInProof_77 E.toData (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.realize ℓ (subInProof_77 E.toData (d + 1) m (d + 1))).map (monomialRow p (d + 1)))
          ((A.realize ℓ (E.sections (d + 1))).map (monomialRow p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [multisetMapZeroEq]
      · rw [multisetMapZeroEq]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have h01Impl : subInProof_77 E.toData (d + 1) m (d + 1) ≤ subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1) :=
        submoduleSystemSubLe_2 E.toData (by omega) v
      have hlg := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h01Impl
      set Δ : ℝ := FiniteMassSubmoduleSystem.rank (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) -
        FiniteMassSubmoduleSystem.rank (subInProof_77 E.toData (d + 1) m (d + 1)) with hΔ
      have hValueNonneg_26 : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans h01Impl, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have hstepImpl := eNNRealLeRel_2 E hp hoff ℓ d v m
        have hb01 := ((A.realize ℓ).monotone h01Impl)
        have hGrpOverIdentity_10 := ((A.realize ℓ).monotone hle)
        have hsplit := MeasuredSubmoduleSystem.relIdentity_29 (A.pl ℓ).T.toMeasuredSubmoduleSystem
          (SubmoduleSystem.Sub.monoIdentity (monomialRow p (d + 1)) (hGrpOverIdentity_10.trans hb01))
          ((A.realize ℓ (subInProof_77 E.toData (d + 1) m (d + 1))).map (monomialRow p (d + 1)))
        rw [sup_eq_left.2 (SubmoduleSystem.Sub.monoIdentity _ hb01), sup_eq_right.2 (SubmoduleSystem.Sub.monoIdentity _ hGrpOverIdentity_10),
          inf_eq_right.2 (SubmoduleSystem.Sub.monoIdentity _ hb01), inf_eq_left.2 (SubmoduleSystem.Sub.monoIdentity _ hGrpOverIdentity_10)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add hstepImpl (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (multisetInProof E.toData)
  rw [multisetIdentity E.toData (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold ArithmeticGaussianGeometry.localImageDefectENNReal
  apply MeasuredSubmoduleSystem.relBound_3 (A.pl ℓ).T.toMeasuredSubmoduleSystem
  calc (A.realize ℓ (E.saturatedHullFamily (d + 1) (d + 1))).map (monomialRow p (d + 1))
      ≤ A.realize ℓ ((E.saturatedHullFamily (d + 1) (d + 1)).map (intMatrixCast ℚ (monomialRow p (d + 1)))) := A.map_realize_le ℓ _ _
    _ = A.realize ℓ ((E.sections (d + 1)).map (intMatrixCast ℚ (monomialRow p (d + 1)))) := by
      rw [IsCoprimePadicValIntTheory.castRingHomEq, ← E.isSaturatedIdentity (d + 1) hoff.1, E.isSaturatedIdentity_2 (d + 1) hoff]

end ZeroFreeHalfPlane
