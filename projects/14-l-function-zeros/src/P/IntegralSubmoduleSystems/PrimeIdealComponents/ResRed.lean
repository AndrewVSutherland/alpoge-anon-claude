module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem matrixIdentity_406 (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    intMatrixCast R (Matrix.fromCols a b) = Matrix.fromCols (intMatrixCast R a) (intMatrixCast R b) := by
  ext i j
  cases j <;> rfl

theorem matrixInl_2 (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : projLeftMatrix ι κ = matrixInProof_76 ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [projLeftMatrix, matrixInProof_76]

theorem matrixIdentity_379 (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    intMatrixCast R (projLeftMatrix ι κ) = matrixInProof_76 R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [intMatrixCast, projLeftMatrix, matrixInProof_76]

theorem matrixIdentity_1083 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.scale 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (ClosedSubmoduleSystem.cardIdentity_5 (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.map_smul_eq_scale_padicValInt P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem relNeTop_4 (T : ClosedSubmoduleSystem) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.scale 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (ClosedSubmoduleSystem.cardIdentity_5 (T := T) (ι := ι)).1.relEqENNReal (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.relBound_3 hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem grpOverBound_19 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.localRank ((A.realize P S).map t) ≤ FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map (intMatrixCast _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.directSum ⊤ with hS₂
  have realInProof_31 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (ClosedSubmoduleSystem.cardIdentity_5 (T := T) (ι := κ)).1.1
  have himgImpl : S₂.map (intMatrixCast ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro z _
    rw [SubmoduleSystem.Sub.specIffTop]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [matrixIdentity_406, arithmeticActionIdentity_6]
      funext k
      simp only [Pi.add_apply, arithmeticActionEqSum, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ realInProof_31, _root_.one_smul]
      · intro b _ hb
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have hMatrixIdentity_56 : intMatrixCast (AlgebraicClosureZMod P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have hZImpl : (A.red P S₂).map (intMatrixCast (AlgebraicClosureZMod P) u) = (A.red P S).map (intMatrixCast (AlgebraicClosureZMod P) t) := by
    rw [hS₂, A.red_directSum, ArithmeticGaussianGeometry.redEqTop, hu, matrixIdentity_406, hMatrixIdentity_56, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
      SubmoduleSystem.Sub.matrixEqBot, sup_bot_eq]
  have hGrpOverIdentity_14 : (A.realize P S₂).map u = (A.realize P S).map t ⊔ T.scale 1 (T.o.pow κ) := by
    rw [hS₂, A.realize_directSum, ArithmeticGaussianGeometry.subIdentity_2, hu, SubmoduleSystem.Sub.directSumSubmodulesIdentity, matrixIdentity_1083]
  have key := (A.map_red_le_and_rel_le P u S₂).2
  rw [himgImpl, ArithmeticGaussianGeometry.redEqTop, ArithmeticGaussianGeometry.subIdentity_2, hZImpl, hGrpOverIdentity_14] at key
  set Y := (A.realize P S).map t with hAlgebraMapEqAeval
  set Z := (A.red P S).map (intMatrixCast (AlgebraicClosureZMod P) t) with spaceInProof_38
  set hMulIdentity_63 := T.scale 1 (T.o.pow κ) with mvPolynomialSubalgebraOpens
  have hY : Y ≤ T.o.pow κ := SubalgebraIsFractionRingCondition.monoIdentityLe t (A.isPure_and_localRank_eq_rank P S).1.2.1
  have hπ : hMulIdentity_63 ≤ T.o.pow κ := T.scale_le 1 zero_le_one _ hmem
  have coefficientNormInProof : T.rel (T.o.pow κ) hMulIdentity_63 = T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) + T.rel Y hMulIdentity_63 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.relIdentity]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) hMulIdentity_63 ≠ ⊤ := relNeTop_4 T (le_refl (T.o.pow κ))
  have coeffInProof_52 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) hMulIdentity_63 := by
    have e1 : FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.localRank (T.o.pow κ) := by
      rw [← ArithmeticGaussianGeometry.redEqTop P (A := A) (ι := κ), A.rank_red, ← (A.isPure_and_localRank_eq_rank P ⊤).2, ArithmeticGaussianGeometry.subIdentity_2]
    have f1 := FiniteMassSubmoduleSystem.relDistinct (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) ≠ ⊤ := ne_top_of_le_ne_top f2 (coefficientNormInProof ▸ le_self_add)
  have hle : T.rel Y hMulIdentity_63 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) + T.rel Y hMulIdentity_63 ≤ T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) + T.rel Y hMulIdentity_63 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← coefficientNormInProof, ← coeffInProof_52, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ hMulIdentity_63) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) hle

theorem comapSubmoduleBound_11 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.scale 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.scale 1 ((A.pl P).T.o.pow κ)).comap t := by
  rw [matrixIdentity_1083, matrixIdentity_1083, ← SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.hIdentity]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (SubalgebraIsFractionRingCondition.monoIdentityLe t le_rfl)

theorem comapSubmoduleIdentity_95 {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.IsPure X)
    (t : Matrix κ ι ℤ) (hπ : T.scale 1 (T.o.pow ι) ≤ (T.scale 1 (T.o.pow κ)).comap t) :
    T.localRank X = T.localRank (X.map t) + T.localRank (X ⊓ (T.scale 1 (T.o.pow κ)).comap t) := by
  set resInProof_36 := T.scale 1 (T.o.pow ι) with hValueEqZero_34
  set resInProof_35 := T.scale 1 (T.o.pow κ) with hMulEqMulPos_10
  set W := X ⊓ resInProof_35.comap t with hW
  have h1 : X ⊓ resInProof_36 ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X resInProof_36 = T.rel (X.map t) resInProof_35 + T.rel W resInProof_36 := by
    rw [← T.rel_inf X resInProof_36, T.rel_add h1 h2, T.rel_inf X, T.relIdentity_6]
    congr 1
    apply T.relIdentity_3
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X resInProof_36 ≠ ⊤ := relNeTop_4 T hX.2.1
  have ha : T.rel (X.map t) resInProof_35 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W resInProof_36 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X resInProof_36).toReal = (T.rel (X.map t) resInProof_35).toReal + (T.rel W resInProof_36).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem grpOverBound_21 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.localRank (A.realize P S ⊓ ((A.pl P).T.scale 1 ((A.pl P).T.o.pow κ)).comap t) ≤
      FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (A.red P S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast (AlgebraicClosureZMod P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.directSum ⊤ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ u') ⊥ with hK
  have hA := grpOverBound_19 P (projLeftMatrix ι κ) K
  have hGrpOverIdentity_16 : A.realize P K = (A.realize P S).directSum (T.o.pow κ) ⊓ SubmoduleSystem.Sub.comap u' ⊥ := by
    rw [hK, show S.directSum ⊤ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ u') ⊥ = ArithmeticGaussianGeometry.restrictedKernel u' (S.directSum ⊤) from rfl,
      ArithmeticGaussianGeometry.submoduleSystemIdentity_4 P u' _, A.realize_directSum, ArithmeticGaussianGeometry.subIdentity_2]
  have h1 : A.realize P S ⊓ (T.scale 1 (T.o.pow κ)).comap t ≤ (A.realize P K).map (projLeftMatrix ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [hGrpOverIdentity_16, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    have hAddLeX : x ∈ (A.realize P S).1 := SubmoduleSystem.Sub.iffIffConst.1 inf_le_left hx
    have hxt : x ∈ ((T.scale 1 (T.o.pow κ)).comap t).1 := SubmoduleSystem.Sub.iffIffConst.1 inf_le_right hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, matrixIdentity_1083, SubmoduleSystem.Sub.specIffTop] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [SubmoduleSystem.Sub.specIffTop]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.realize P S).directSum (T.o.pow κ)).1 := by
        rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl]
        exact ⟨hAddLeX, hy⟩
      have hm2Impl : Sum.elim x y ∈ (SubmoduleSystem.Sub.comap u' (⊥ : T.Sub κ)).1 := by
        rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6]
        show arithmeticAction T.W t x + arithmeticAction T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [arithmeticActionIdentity_11, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [SubmoduleSystem.Sub.subMatrixEq]
      exact ⟨hm1, hm2Impl⟩
    · rw [matrixInl_2, arithmeticActionIdentity_19]
      rfl
  have h2 : (A.red P K).map (intMatrixCast (AlgebraicClosureZMod P) (projLeftMatrix ι κ)) ≤
      A.red P S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast (AlgebraicClosureZMod P) t) ⊥ := by
    have hK' := ArithmeticGaussianGeometry.redBound P u' (S.directSum ⊤) ⊥
    rw [A.red_directSum, ArithmeticGaussianGeometry.redEqTop, ArithmeticGaussianGeometry.redEqBot] at hK'
    refine (SubmoduleSystem.Sub.monoIdentity _ hK').trans ?_
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.specIffTop] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz1Impl : z ∈ ((A.red P S).directSum ⊤).1 := SubmoduleSystem.Sub.iffIffConst.1 inf_le_left hz
    have hz2 : z ∈ (SubmoduleSystem.Sub.comap (intMatrixCast (AlgebraicClosureZMod P) u') ⊥).1 := SubmoduleSystem.Sub.iffIffConst.1 inf_le_right hz
    rw [SubmoduleSystem.Sub.subMatrixEq]
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hz1Impl
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, matrixIdentity_406, arithmeticActionIdentity_6] at hz2
    have hpr : arithmeticAction (A.res P).M.W (intMatrixCast (AlgebraicClosureZMod P) (projLeftMatrix ι κ)) z = fun i => z (.inl i) := by
      rw [matrixIdentity_379, arithmeticActionIdentity_19]
    rw [hpr]
    have h0 : intMatrixCast (AlgebraicClosureZMod P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [intMatrixCast, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, arithmeticActionEqZero, add_zero] at hz2
    have hm2Impl : (fun i => z (.inl i)) ∈ (SubmoduleSystem.Sub.comap (intMatrixCast (AlgebraicClosureZMod P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
      exact hz2
    exact ⟨hz1Impl.1, hm2Impl⟩
  have hW : T.localRank (A.realize P S ⊓ (T.scale 1 (T.o.pow κ)).comap t) ≤ T.localRank ((A.realize P K).map (projLeftMatrix ι κ)) :=
    ENNReal.toReal_mono (relNeTop_4 T (SubalgebraIsFractionRingCondition.monoIdentityLe _ (A.isPure_and_localRank_eq_rank P K).1.2.1))
      (T.relBound_3 h1 _)
  exact hW.trans (hA.trans ((FiniteMassSubmoduleSystem.strictMono_rank (M := (A.res P).M)).monotone h2))

theorem resRed {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((A.red P S).map (intMatrixCast _ t)) = (A.pl P).T.localRank ((A.realize P S).map t) := by
  apply le_antisymm
  · have hsplit := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := (A.res P).M) (intMatrixCast (AlgebraicClosureZMod P) t) (A.red P S)
    have hrk := comapSubmoduleIdentity_95 (A.isPure_and_localRank_eq_rank P S).1 t (comapSubmoduleBound_11 P t)
    have hk := grpOverBound_21 P t S
    have hlg : FiniteMassSubmoduleSystem.rank (M := (A.res P).M) (A.red P S) = (A.pl P).T.localRank (A.realize P S) := by
      rw [A.rank_red, (A.isPure_and_localRank_eq_rank P S).2]
    linarith
  · exact grpOverBound_19 P t S

end ZeroFreeHalfPlane
