import P.GaloisGaussianGeometry.BaseGeometryExistence.ResRed
import P.Framework.SubmoduleSystems.FiniteMassSystems.BaseChange
import P.Framework.SubmoduleSystems.FiniteMassSystems.Length

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

theorem leftMulMatrixIdentity_3 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeHomImpl {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem relIdentity_63 {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, ← InfHomClass.map_inf, B.hSubGt]

variable [Algebra.IsAlgebraic K K']

theorem valuationIdentity_51 (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N (baseChangeHomImpl B Unit) b where
  logLeNatAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem appCard [Fintype K] {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisTensorProductTheory.algebraMapEqZero_2 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisTensorProductTheory.cardPos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrixIdentity_3]

theorem existsMatrixSub_2 [Fintype K] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : ClosedSubPurePureData A.M T} (r : NumberFieldFinrankCondition A b K) :
    ∃ r' : NumberFieldFinrankCondition A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.existsBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (valuationIdentity_51 r.res B fun g => ha g Unit).cardIdentity
            red := (baseChangeHomImpl B _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            polynomialIdentityIdentity_3 := fun S S' => (congrArg (B.app _) (r.polynomialIdentityIdentity_3 S S')).trans (B.appIdentity_9 _ _)
            polynomialIdentityBound := fun t S => ?_ }, fun t S => appCard B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polynomialIdentityBound t S
  have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast K t) (r.red S)
  rw [algebraMapIdentity_161] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relIdentity_63 B _ _).trans_le rel)⟩

end Arithmetic.AllDegreesForm
