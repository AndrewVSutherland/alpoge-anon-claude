import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

private def matrixInProof_255 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem algebraMapEqMatrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    funcGtCardIdentity b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  BasisTensorProductTheory.matrixIdentity_234 b t

private theorem submoduleSystemIdentity_50 {M : FiniteMassSubmoduleSystem.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleSystem.Sub.pi fun _ : J => B).comap (Matrix.blockDiagonal fun _ : J => t) = SubmoduleSystem.Sub.pi fun _ : J => B.comap t :=
  SubmoduleSystem.Sub.ext fun x => by simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIff, BasisTensorProductTheory.arithmeticActionIdentity_46]

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω)

private theorem cardPos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FiniteMassSubmoduleSystem.rank (S ⊓ T) = FiniteMassSubmoduleSystem.rank S := by
    have h3 := congrArg FiniteMassSubmoduleSystem.rank h1
    rw [E.st.logLeNatAbs, E.st.logLeNatAbs] at h3
    exact mul_left_cancel₀ cardPos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FiniteMassSubmoduleSystem.strictMono_rank hlt).ne h2)

private theorem injectiveInProof_7 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.iffOrderHomClassMono.1 h.le) (E.iffOrderHomClassMono.1 h.ge)

private theorem botIdentity_17 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.injectiveInProof_7 (by rw [map_bot (E.st.e ι), E.zEqW]; exact SubmoduleSystem.Sub.subEqBot_10)

private theorem algebraMapIdentity_42 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.injectiveInProof_7 (by rw [map_inf (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SubmoduleSystem.Sub.subIdentity_8 (fun _ => U) fun _ => V)

private theorem injectiveMapSupEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.injectiveInProof_7 (by rw [map_sup (E.st.e ι), E.zEqW, E.zEqW, E.zEqW]; exact SubmoduleSystem.Sub.subIdentity_10 (fun _ => U) fun _ => V)

private theorem evalIdentityIdentity_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveInProof_7 (by rw [E.st.map, E.zEqW, E.zEqW, algebraMapEqMatrix, BasisTensorProductTheory.subIdentity_30])

private theorem comapSubmoduleIdentity_51 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap t) = (E.ext κ U).comap (t.map (algebraMap ℚ 𝔽)) :=
  E.injectiveInProof_7 (by rw [E.st.comap, E.zEqW, E.zEqW, algebraMapEqMatrix, submoduleSystemIdentity_50])

private theorem keySumConstEq {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (E.ext ι U) = FiniteMassSubmoduleSystem.rank U := by
  have h := E.st.logLeNatAbs (E.ext ι U)
  rw [E.zEqW, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ cardPos.ne' h).symm

private theorem reprEq {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : RealValuedLattice.rankDistance (E.ext ι U) (E.ext ι V) = RealValuedLattice.rankDistance U V := by
  rw [RealValuedLattice.rankDistance, RealValuedLattice.rankDistance, ← E.injectiveMapSupEq, ← E.algebraMapIdentity_42, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq,
    FiniteMassSubmoduleSystem.subCardEq, E.keySumConstEq, E.keySumConstEq]

private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity, arithmeticActionEqEval]
  exact S.1.smul_mem c hx

private theorem reprIdentity_26 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem matrixEqS_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (matrixInProof_255 E.b ι) = S := by
  refine E.injectiveInProof_7 ?_
  rw [E.st.map, E.zEqW]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hvImpl, rfl⟩
    have key : ArithmeticProofFramework.arithmeticAction A.M.W (funcGtCardIdentity E.b (matrixInProof_255 E.b ι)) v =
        ∑ m, ArithmeticProofFramework.arithmeticAction A.M.W (funcGtCardIdentity E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arithmeticActionEqSum, Finset.sum_apply, funcGtCardIdentity, matrixInProof_255, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (funcGtCardIdentity E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrixLeS_2 _ S)
    exact hle ⟨_, SubmoduleSystem.Sub.submoduleSystemIff.1 hvImpl m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SubmoduleSystem.Sub.submoduleSystemIff.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arithmeticActionEqSum, funcGtCardIdentity, matrixInProof_255, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), reprIdentity_26, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem submoduleSystemFinrank {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι S) :
    SubmoduleSystem.GeneratedBy A.stepSubspaces (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.zEqW]
    exact SubmoduleSystem.GeneratedBy.productSubmodules fun _ => SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem submoduleSystem_3 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SubmoduleSystem.GeneratedBy A.stepSubspaces ι U) :
    SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.botIdentity_17]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ a b => rw [E.algebraMapIdentity_42]; exact a.inf b
  | sup _ _ a b => rw [E.injectiveMapSupEq]; exact a.sup b
  | map t _ a => rw [E.evalIdentityIdentity_2]; exact a.map _
  | comap t _ a => rw [E.comapSubmoduleIdentity_51]; exact a.comap _

private theorem submoduleSystemStrictBound {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SubmoduleSystem.GeneratedBy E.B.stepSubspaces ι S' ∧ RealValuedLattice.rankDistance S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (matrixInProof_255 E.b ι), (E.submoduleSystem_3 hY).map _, ?_⟩
  calc RealValuedLattice.rankDistance S ((E.ext _ Y).map (matrixInProof_255 E.b ι))
      = RealValuedLattice.rankDistance ((E.ext _ (E.st.e ι S)).map (matrixInProof_255 E.b ι)) ((E.ext _ Y).map (matrixInProof_255 E.b ι)) := by
        rw [E.matrixEqS_3]
    _ ≤ RealValuedLattice.rankDistance (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FiniteMassSubmoduleSystem.subBound_7 _ _ _
    _ = RealValuedLattice.rankDistance (E.st.e ι S) Y := E.reprEq _ _
    _ < ε := hd

end NumberFieldBasisFinrankActData

theorem submoduleSystem_10 : SubConditionCondition := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.submoduleSystemFinrank h, fun _ _ _ h => E.submoduleSystem_3 h, fun _ _ S ε hε => E.submoduleSystemStrictBound S ε hε⟩

end Arithmetic.AllDegreesForm
