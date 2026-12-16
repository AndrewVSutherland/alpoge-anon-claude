module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

section CharZeroValuationSubringCondition_5
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem algebraMapIdentity_216 (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    idealMemAdjoin b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [idealMemAdjoin, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem arithmeticActionIdentity_117 [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    arithmeticAction W (idealMemAdjoin b (t.map (algebraMap ℚ L))) y (k, d) = arithmeticAction W t (fun i => y (i, d)) k := by
  rw [arithmeticActionEqSum, arithmeticActionEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [algebraMapIdentity_216, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end CharZeroValuationSubringCondition_5

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : SubmoduleSystem.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submoduleSystemIdentity_28 (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (SubmoduleSystem.Sub.pi fun _ : D => U).map (idealMemAdjoin b (t.map (algebraMap ℚ L))) = SubmoduleSystem.Sub.pi fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (SubmoduleSystem.Sub.pi fun _ : D => U).1.map (arithmeticAction M.W _) ↔ x ∈ (SubmoduleSystem.Sub.pi fun _ : D => U.map t).1
  rw [Submodule.mem_map, SubmoduleSystem.Sub.submoduleSystemIff]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [SubmoduleSystem.Sub.submoduleSystemIff] at hy
    have h : (fun k => arithmeticAction M.W (idealMemAdjoin b (t.map (algebraMap ℚ L))) y (k, d)) = arithmeticAction M.W t (fun i => y (i, d)) :=
      funext fun k => arithmeticActionIdentity_117 b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, SubmoduleSystem.Sub.submoduleSystemIff.2 fun d => hz d, ?_⟩
    funext p
    rw [arithmeticActionIdentity_117]
    exact congrFun (hzx p.2) p.1

theorem submoduleSystemIdentity_31 (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleSystem.Sub.pi fun _ : D => B).comap (idealMemAdjoin b (t.map (algebraMap ℚ L))) = SubmoduleSystem.Sub.pi fun _ : D => B.comap t := by
  apply Subtype.ext
  ext x
  change arithmeticAction M.W _ x ∈ (SubmoduleSystem.Sub.pi fun _ : D => B).1 ↔ x ∈ (SubmoduleSystem.Sub.pi fun _ : D => B.comap t).1
  rw [SubmoduleSystem.Sub.submoduleSystemIff, SubmoduleSystem.Sub.submoduleSystemIff]
  refine forall_congr' fun d => ?_
  have h : (fun k => arithmeticAction M.W (idealMemAdjoin b (t.map (algebraMap ℚ L))) x (k, d)) = arithmeticAction M.W t (fun i => x (i, d)) :=
    funext fun k => arithmeticActionIdentity_117 b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem arithmeticActionIdentity_103 {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    arithmeticAction W (idealMemAdjoin b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, arithmeticAction W (idealMemAdjoin b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, arithmeticActionEqSum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [arithmeticActionEqSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [idealMemAdjoin, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem botIdentity_17 : evalIdentity_4.ext κ ⊥ = ⊥ := by
  apply evalIdentity_4.e_inj κ
  rw [evalIdentity_4.zEqW, SubmoduleSystem.Sub.subEqBot_10, map_bot]

theorem algebraMapIdentity_42 (U V : A.M.Sub κ) : evalIdentity_4.ext κ (U ⊓ V) = evalIdentity_4.ext κ U ⊓ evalIdentity_4.ext κ V := by
  apply evalIdentity_4.e_inj κ
  rw [evalIdentity_4.zEqW, map_inf, evalIdentity_4.zEqW, evalIdentity_4.zEqW]
  exact SubmoduleSystem.Sub.subIdentity_8 (fun _ => U) (fun _ => V)

theorem injectiveMapSupEq (U V : A.M.Sub κ) : evalIdentity_4.ext κ (U ⊔ V) = evalIdentity_4.ext κ U ⊔ evalIdentity_4.ext κ V := by
  apply evalIdentity_4.e_inj κ
  rw [evalIdentity_4.zEqW, map_sup, evalIdentity_4.zEqW, evalIdentity_4.zEqW]
  exact SubmoduleSystem.Sub.subIdentity_10 (fun _ => U) (fun _ => V)

theorem evalIdentityIdentity_32 (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    evalIdentity_4.ext κ' (U.map t) = (evalIdentity_4.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply evalIdentity_4.e_inj κ'
  rw [evalIdentity_4.zEqW, evalIdentity_4.e_map, evalIdentity_4.zEqW, submoduleSystemIdentity_28]

theorem evalIdentityIdentity_35 (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    evalIdentity_4.ext κ (B.comap t) = (evalIdentity_4.ext κ' B).comap (t.map (algebraMap ℚ L)) := by
  apply evalIdentity_4.e_inj κ
  rw [evalIdentity_4.zEqW, evalIdentity_4.matrixSub, evalIdentity_4.zEqW, submoduleSystemIdentity_31]

theorem keySumConstEq (U : A.M.Sub κ) : FiniteMassSubmoduleSystem.rank (evalIdentity_4.ext κ U) = FiniteMassSubmoduleSystem.rank U := by
  have h := evalIdentity_4.hCardIdentity (evalIdentity_4.ext κ U)
  rw [evalIdentity_4.zEqW, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem reprEq (U V : A.M.Sub κ) : RealValuedLattice.rankDistance (evalIdentity_4.ext κ U) (evalIdentity_4.ext κ V) = RealValuedLattice.rankDistance U V := by
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq, ← evalIdentity_4.injectiveMapSupEq, ← evalIdentity_4.algebraMapIdentity_42, evalIdentity_4.keySumConstEq]

theorem submoduleSystemFinrank (S : evalIdentity_4.W.M.Sub κ) (hS : evalIdentity_4.W.IsStepGenerated S) : A.IsStepGenerated (evalIdentity_4.e κ S) := by
  unfold GaussianGeometry.IsStepGenerated at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [evalIdentity_4.hStepIdentity x a hx, evalIdentity_4.zEqW]
    refine SubmoduleSystem.GeneratedBy.productSubmodules fun _ => SubmoduleSystem.GeneratedBy.gen ?_
    simp only [GaussianGeometry.stepSubspaces, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ hIhy ihBImpl => rw [map_inf]; exact SubmoduleSystem.GeneratedBy.inf hIhy ihBImpl
  | sup _ _ hIhy ihBImpl => rw [map_sup]; exact SubmoduleSystem.GeneratedBy.sup hIhy ihBImpl
  | map t _ ih => rw [evalIdentity_4.e_map]; exact SubmoduleSystem.GeneratedBy.map _ ih
  | comap t _ ih => rw [evalIdentity_4.matrixSub]; exact SubmoduleSystem.GeneratedBy.comap _ ih

theorem submoduleSystem_3 (U : A.M.Sub κ) (hU : A.IsStepGenerated U) : evalIdentity_4.W.IsStepGenerated (evalIdentity_4.ext κ U) := by
  unfold GaussianGeometry.IsStepGenerated at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← evalIdentity_4.hStepIdentity x a hx]
    refine SubmoduleSystem.GeneratedBy.gen ?_
    simp only [GaussianGeometry.stepSubspaces, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [evalIdentity_4.botIdentity_17]; exact SubmoduleSystem.GeneratedBy.bot _
  | inf _ _ hIhy ihBImpl => rw [evalIdentity_4.algebraMapIdentity_42]; exact SubmoduleSystem.GeneratedBy.inf hIhy ihBImpl
  | sup _ _ hIhy ihBImpl => rw [evalIdentity_4.injectiveMapSupEq]; exact SubmoduleSystem.GeneratedBy.sup hIhy ihBImpl
  | map t _ ih => rw [evalIdentity_4.evalIdentityIdentity_32]; exact SubmoduleSystem.GeneratedBy.map _ ih
  | comap t _ ih => rw [evalIdentity_4.evalIdentityIdentity_35]; exact SubmoduleSystem.GeneratedBy.comap _ ih

theorem evalIdentityIdentity_2 (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    evalIdentity_4.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (evalIdentity_4.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [evalIdentity_4.evalIdentityIdentity_32, h]

theorem sEqEvalIdentity [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ) :
    S = (evalIdentity_4.ext (κ × D) (evalIdentity_4.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply evalIdentity_4.e_inj κ
  rw [evalIdentity_4.e_map, evalIdentity_4.zEqW]
  have hX := evalIdentity_4.matrixBound_17 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := arithmeticAction A.M.W (idealMemAdjoin b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [SubmoduleSystem.Sub.submoduleSystemIff]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [arithmeticActionIdentity_103, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show arithmeticAction A.M.W (idealMemAdjoin b (b c₀ • (1 : Matrix κ κ L)))
          (arithmeticAction A.M.W (idealMemAdjoin b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← arithmeticActionIdentity, ← polynomialIdentity_5, h1, matrixEqOne_12, arithmeticActionEqEval]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [SubmoduleSystem.Sub.submoduleSystemIff] at hy
    rw [arithmeticActionIdentity_103]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem aevalIdentity_16 (S : evalIdentity_4.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', evalIdentity_4.W.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (evalIdentity_4.e κ S) ε hε
  refine ⟨(evalIdentity_4.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    SubmoduleSystem.GeneratedBy.map _ (evalIdentity_4.submoduleSystem_3 X hX), ?_⟩
  calc RealValuedLattice.rankDistance S _
      = RealValuedLattice.rankDistance ((evalIdentity_4.ext (κ × D) (evalIdentity_4.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((evalIdentity_4.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← evalIdentity_4.sEqEvalIdentity S]
    _ ≤ RealValuedLattice.rankDistance (evalIdentity_4.ext (κ × D) (evalIdentity_4.e κ S)) (evalIdentity_4.ext (κ × D) X) := FiniteMassSubmoduleSystem.subBound_7 _ _ _
    _ = RealValuedLattice.rankDistance (evalIdentity_4.e κ S) X := evalIdentity_4.reprEq _ _
    _ < ε := hd

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
