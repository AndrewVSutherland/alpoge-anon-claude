module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.SumEqPrimes

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace ArtinLSeries.NodeInterpolation.AddConsReplicateTheory

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

theorem relIdentity_10 {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (algebraMapInProof_154 : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.realize ℓ Z).map t) ((A.realize ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.realize ℓ Z).map t) ((A.realize ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.realize ℓ Y).map t) ((A.realize ℓ X).map t) := by
  have hb01 := (A.realize ℓ).monotone algebraMapInProof_154
  have hGrpOverIdentity_10 := (A.realize ℓ).monotone hXY
  have hsplit := MeasuredSubmoduleSystem.relIdentity_29 (A.pl ℓ).T.toMeasuredSubmoduleSystem
    (SubmoduleSystem.Sub.monoIdentity t (hGrpOverIdentity_10.trans hb01)) ((A.realize ℓ Y).map t)
  rw [sup_eq_left.2 (SubmoduleSystem.Sub.monoIdentity _ hb01), sup_eq_right.2 (SubmoduleSystem.Sub.monoIdentity _ hGrpOverIdentity_10),
    inf_eq_right.2 (SubmoduleSystem.Sub.monoIdentity _ hb01), inf_eq_left.2 (SubmoduleSystem.Sub.monoIdentity _ hGrpOverIdentity_10)] at hsplit
  exact hsplit

theorem addLeMultiset {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.subalgebraMvPolynomial (atTopElim p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) m (d + 1) ≤
        ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.realize ℓ (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (monomialRow p (d + 1)))
          ((A.realize ℓ (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) m (d + 1))).map (monomialRow p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have h01Impl : ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      ZeroFreeHalfPlane.submoduleSystemSubLe_2 E.toData (by omega) v
    refine ⟨hle.trans h01Impl, ?_⟩
    have hstepImpl := ZeroFreeHalfPlane.eNNRealLeRel_2 E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [relIdentity_10 ℓ (monomialRow p (d + 1)) hle h01Impl]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add hstepImpl hrel)

end ArtinLSeries.NodeInterpolation.AddConsReplicateTheory
