module
public import P.SmallPlaneModels.DifferentialsAndResidues.Shift
public import P.SmallPlaneModels.DifferentialsAndResidues.DepEqPow

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.RedCoordAlgebraMapRedData
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] (M : RedCoordAlgebraMapRedData p k K A) (d : Derivation k K K)

theorem redGt_2 (φ : M.Lift) :
    RedMapAddMapMulRedData p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.logHeightLeFinrank_3 u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdpImpl : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hpowImpl : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.addEqDep, map_add, depEqPow_6]
    ring
  · rw [φ.mulEqRed, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      hdpImpl, hdpImpl, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← hpowImpl (M.red u), ← hpowImpl (M.red v)]
    ring
  · rw [φ.algebraMapIdentity_135, M.polynomialIdentityEqAlgebraMap_2, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem redIdentity_5 (hd : d M.algebraMapIdentity = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.logHeightLeFinrank_3 u) =
      d (M.red u) ^ p * (M.algebraMapIdentity ^ (p - 1) + d (φ.logHeightLeFinrank_3 M.coord)) := by
  have h := M.redIdentity_14 hd (M.redGt_2 d φ) u
  simp only [RedCoordAlgebraMapRedData.algebraMapIdentity] at hd ⊢
  rw [h, hd, mul_one]

end Arithmetic.CurveReduction.RedCoordAlgebraMapRedData
