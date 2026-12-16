import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisCondition

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

theorem primesMatrix (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.relBound_5 (funcGtCardIdentity ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem primesMatrix_2 (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSubmoduleSystem.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.scale s X) = (B.pl ℓ).T.scale s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.finrankEqSubmodule, P.finrankEqSubmodule, h.e_op, ← EvalIdentityCastNeZeroCondition.mapMatrixEqUnits (t := funcGtCardIdentity ω t) (hX := (P.mem X).1 hX)]

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace NumberFieldPrimesPlaceDegData

private theorem opSupSupEqRightLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSubmoduleSystem.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem matrixEqBot_4 (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixInProof_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SubmoduleSystem.Sub.matrixEqBot] at h
  simpa [intMatrixCast] using h

private theorem sumLeSup (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSubmoduleSystem.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = intMatrixCast (𝓞 F) (matrixInProof_76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * intMatrixCast (𝓞 F) (matrixInProof_76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, matrixInProof_76, intMatrixCast, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem matrixMatrixEqSumSingleLe (B : NumberFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.MatrixCondition_4 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixInProof_101, B.matrixInProof_101]
  have mulLeAdd : (n.pt.1.pow ι).map (matrixInProof_76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SubmoduleSystem.Sub.nIdentity] using SubmoduleSystem.Sub.arithmeticActionSumMemLe (matrixInProof_76 ℤ fun _ : Unit => i) n.pt.1
  have hscImpl := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SubmoduleSystem.Sub.monoIdentity _ hscImpl).trans ?_
  simpa [SubmoduleSystem.Sub.nIdentity] using SubmoduleSystem.Sub.arithmeticActionSumMemLe (matrixInProof_76 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end NumberFieldPrimesPlaceDegData

end Arithmetic.AllDegreesForm

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F}
namespace BasisFinrankSubMixedEmbeddingData

theorem primesMatrixCondition (h : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.RangeStepCondition y) :
    B.MatrixCondition_4 ℓ ((B.pl ℓ).isUnitIffEval y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hRangeStepIdentity := v.isLUB_realizeFiltration y.shiftByNegFirstMoment (L2Filtration.rangeNatAbs hy.1 _)
  change B.op ℓ t (v.realizeFiltration y.shiftByNegFirstMoment).pt.1 ≤ (v.realizeFiltration y.shiftByNegFirstMoment).pt.1
  set N := (v.realizeFiltration y.shiftByNegFirstMoment).pt.1
  have hS : ∀ S, B.op ℓ t (v.realize S) ≤ v.realize S := fun S => by
    rw [← B.hGrpOverIdentity_2 ℓ S]
    refine (B.matrixSub_2 ℓ t S).trans (B.grpOver ℓ |>.monotone ?_)
    have ht : mvPolynomialFractionRing t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, mvPolynomialFractionRing]
    rw [ht]
    exact (SubmoduleSystem.Sub.matrixLeS _ _ S).trans_eq (SubmoduleSystem.Sub.matrixEqS S)
  have hC : ∀ S, B.op ℓ t (v.realize S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem_C _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale (-β) (v.realize (y.shiftByNegFirstMoment.step β))) ≤ N := fun β => by
    rw [h.primesMatrix_2 ℓ t (-β) (v.pure _).1]
    exact ((v.T.monotoneInProof (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hRangeStepIdentity.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hRangeStepIdentity
  have h2 := (SubmoduleSystem.Sub.galoisConnectionSub_2 (funcGtCardIdentity ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end BasisFinrankSubMixedEmbeddingData

end Arithmetic.AllDegreesForm

end

end
