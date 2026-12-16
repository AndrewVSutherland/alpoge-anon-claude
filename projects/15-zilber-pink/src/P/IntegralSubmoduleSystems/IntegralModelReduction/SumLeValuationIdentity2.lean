module

public import P.RationalPointApproximation.TruncationBounds.RelGrpOver
public import P.IntegralSubmoduleSystems.IntegralModelReduction.PadicValNat
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResRed

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

private theorem selEqAdd (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    selImpl ℤ (fun _ : Unit => i) * matrixInProof_375 (P : ℕ) v q e = PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, selImpl, matrixInProof_375, PadicValIntPureTheory.depIdentity_2]

private theorem relBound_66 (T : ClosedSubmoduleSystem) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (subringInProof_10 : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).comap subringInProof_10) ≤
      ∑ i : Fin q, T.rel S (U.comap (selImpl ℤ (fun _ : Unit => i) * subringInProof_10)) := by
  classical
  rw [SubmoduleSystem.Sub.powEqENNReal]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.comap (selImpl ℤ fun _ : Unit => i)).comap subringInProof_10) ≤
      ∑ i ∈ s, T.rel S (U.comap (selImpl ℤ (fun _ : Unit => i) * subringInProof_10)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, SubmoduleSystem.Sub.subEqTop_2, Finset.sum_empty]
      exact le_of_eq (T.rel_eq_zero_of_le le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, Finset.sum_insert ha, SubmoduleSystem.Sub.comapEqV]
      set XaImpl := U.comap (selImpl ℤ (fun _ : Unit => a) * subringInProof_10) with hOneStrictBound_4
      set Yb := (s.inf fun i => U.comap (selImpl ℤ fun _ : Unit => i)).comap subringInProof_10 with hYbEqLam
      refine (MeasuredSubmoduleSystem.relBound_2 T.toMeasuredSubmoduleSystem S (S ⊓ XaImpl) (XaImpl ⊓ Yb)).trans ?_
      rw [T.rel_inf]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm XaImpl Yb]
      exact MeasuredSubmoduleSystem.relBound_7 T.toMeasuredSubmoduleSystem S Yb XaImpl
  exact key Finset.univ

private theorem zModIdentity_168 (v : ℤ) : submatrixEqMul P (v : ZMod P) = (v : AlgebraicClosureZMod P) := by
  unfold submatrixEqMul
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem matrixIdentity_572 (v : ℤ) (q e : ℕ) :
    matrixInProof_66 (toZeroMatrix (onePoint_9 P (v : ZMod P))) q e =
      intMatrixCast (AlgebraicClosureZMod P) (trunc ℤ q e * symPowMatrix !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (toZeroMatrix (onePoint_9 P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (AlgebraicClosureZMod P)) = !![1, -(v : AlgebraicClosureZMod P); 0, 1] := by
    simp [toZeroMatrix, onePoint_9, zModIdentity_168]
  have hinv : (symPowMatrix (toZeroMatrix (onePoint_9 P (v : ZMod P))) e)⁻¹ = symPowMatrix !![(1 : AlgebraicClosureZMod P), (v : AlgebraicClosureZMod P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← matrixIdentity_16, hg, Matrix.mul_fin_two, ← matrixEqOne_3 (A := AlgebraicClosureZMod P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold matrixInProof_66
  rw [hinv]
  show _ = (trunc ℤ q e * symPowMatrix !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (AlgebraicClosureZMod P))
  rw [Matrix.map_mul, matrixIdentity_35]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem submoduleSystemSubLe_7 (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (SubmoduleSystem.Sub.monoIdentity g ho).trans ?_
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  rw [SubmoduleSystem.Sub.specIffTop] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, arithmeticActionEqSum]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

private theorem matrixIdentity_701 {q e : ℕ} {EvalDegreeCondition M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ EvalDegreeCondition i j - M i j) :
    intMatrixCast (AlgebraicClosureZMod P) EvalDegreeCondition = intMatrixCast (AlgebraicClosureZMod P) M := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem sumLePadicValNat (𝔟 : SaturatedFamily A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (padicValNatInProof_3 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.rank - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨EvalDegreeCondition, V, L, hVolumeBound, hBoundaryEqCanonicalHeights, naturalInProof_68, -⟩ := matrixEqFactorial (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.realize P (𝔟.b e) with hSdef
  set subringInProof_10 := matrixInProof_375 (P : ℕ) v q e with subringMatrix_15
  have hSP : (A.pl P).T.IsPure S := (A.isPure_and_localRank_eq_rank P (𝔟.b e)).1
  have hPrimrecSuccIdentity_3 : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.L_le_C ι ((A.pl P).T.pow_mem ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.scale (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have hptImpl : ∀ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.rank ∧
      (A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.realize P (𝔟.fiber ((s : ℚ), 1)) with hIdef
    have hIP : (A.pl P).T.IsPure I := (A.isPure_and_localRank_eq_rank P _).1
    have hIntSmulEqZsmul_2 : (A.pl P).T.localRank I = 𝔟.rank := by
      rw [hIdef, (A.isPure_and_localRank_eq_rank P _).2, 𝔟.tendstoNhdsUniqueEq (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.rank := hIntSmulEqZsmul_2 ▸ ENNReal.toReal_nonneg
    have hY : S.map (PadicValIntPureTheory.ev s e) ≤ I := by
      refine (A.map_realize_le P (PadicValIntPureTheory.ev s e) (𝔟.b e)).trans ((A.realize P).monotone ?_)
      rw [PadicValIntPureTheory.matrixIdentity_116]
      exact le_iSup (fun e => (𝔟.b e).map (monomialRow ((s : ℚ), 1) e)) e
    have hsum := PadicValIntPureTheory.relEqENNReal_5 (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [hIntSmulEqZsmul_2] at hsum
    have hNeInProof : (A.pl P).T.rel I (S.map (PadicValIntPureTheory.ev s e) ⊔ (A.pl P).T.scale (E : ℝ) I) + (A.pl P).T.rel (S.map (PadicValIntPureTheory.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hNeInProof
    refine ⟨?_, h2⟩
    have hENNRealIdentity_9 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at hENNRealIdentity_9
    have hle : relGrpOver_3 P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (PadicValIntPureTheory.ev s e) ⊔ (A.pl P).T.scale (E : ℝ) I)).toReal := by
      unfold relGrpOver_3
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have mulLeAdd : ∀ i : Fin q, (A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.comap (selImpl ℤ (fun _ : Unit => i) * subringInProof_10)) := by
    intro i
    rw [subringMatrix_15, selEqAdd, MeasuredSubmoduleSystem.relIdentity_6 (A.pl P).T.toMeasuredSubmoduleSystem]
  set B := (A.pl P).T.scale (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with hBdefImpl
  set C' := (A.pl P).T.scale ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with hCdef
  have hPolynomialIdentity_2 : U.pow (Fin q) = B := by
    rw [hU, hBdefImpl, ClosedSubmoduleSystem.nIdentity, ClosedSubmoduleSystem.univIdentitySupIdentityEq (T := (A.pl P).T) _ (by simpa [ClosedSubmoduleSystem.nIdentity] using hPrimrecSuccIdentity_3 Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.scale_mem_C _ _ (hPrimrecSuccIdentity_3 _)
  have hZImpl : S ⊓ B.comap subringInProof_10 ≤ C'.comap EvalDegreeCondition := by
    set Z := S ⊓ B.comap subringInProof_10 with spaceInProof_38
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.inf_comap_mem_C subringInProof_10 S hSP.1 B hBC
    have hXC : Z.map EvalDegreeCondition ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.map_mem_C EvalDegreeCondition Z hZC
    have indepInProof_41 : (Z.map EvalDegreeCondition).map V ≤ B := by
      rw [SubmoduleSystem.Sub.hIdentity, ← hVolumeBound]; exact SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have algebraMapInProof_149 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have hnatImpl : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [hnatImpl, padicValInt.of_nat]
    have hell : SubmoduleSystem.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map EvalDegreeCondition) = (A.pl P).T.scale (w : ℝ) (Z.map EvalDegreeCondition) := by
      rw [A.map_smul_eq_scale_padicValInt P (Z.map EvalDegreeCondition) hXC _ hc0, algebraMapInProof_149]
    have hAevalEqPow : (A.pl P).T.scale (w : ℝ) (Z.map EvalDegreeCondition) ≤ B := by
      rw [← hell]
      calc SubmoduleSystem.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map EvalDegreeCondition) = ((Z.map EvalDegreeCondition).map V).map L := by rw [SubmoduleSystem.Sub.hIdentity L V (Z.map EvalDegreeCondition), hBoundaryEqCanonicalHeights]
        _ ≤ B.map L := SubmoduleSystem.Sub.monoIdentity L indepInProof_41
        _ ≤ B := by
          rw [hBdefImpl, ← ClosedSubmoduleSystem.mapMatrixEqUnits (T := (A.pl P).T) _ L (hPrimrecSuccIdentity_3 _)]
          exact (ClosedSubmoduleSystem.monotoneInProof (T := (A.pl P).T) _ ((A.pl P).T.map_mem_C L _ (hPrimrecSuccIdentity_3 _)) (hPrimrecSuccIdentity_3 _)).2 (submoduleSystemSubLe_7 (A.pl P).T L le_rfl)
    have hX : Z.map EvalDegreeCondition ≤ C' := by
      have h2 : (A.pl P).T.scale (w : ℝ) C' = B := by
        rw [hCdef, hBdefImpl, ← ClosedSubmoduleSystem.singleEqMul (T := (A.pl P).T) _ _ (hPrimrecSuccIdentity_3 _)]; congr 1; ring
      refine (ClosedSubmoduleSystem.monotoneInProof (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.scale_mem_C _ _ (hPrimrecSuccIdentity_3 _))).1 ?_
      rw [h2]; exact hAevalEqPow
    exact SubmoduleSystem.Sub.comapSubmoduleIff.1 hX
  have hrel : (A.pl P).T.rel (S.map EvalDegreeCondition) C' ≤ (A.pl P).T.rel S (B.comap subringInProof_10) := by
    rw [MeasuredSubmoduleSystem.relIdentity_6 (A.pl P).T.toMeasuredSubmoduleSystem, ← (A.pl P).T.rel_inf S (B.comap subringInProof_10)]
    exact MeasuredSubmoduleSystem.relBound (A.pl P).T.toMeasuredSubmoduleSystem S hZImpl
  have hpowImpl : (A.pl P).T.rel S (B.comap subringInProof_10) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← hPolynomialIdentity_2]
    refine (relBound_66 (A.pl P).T S U subringInProof_10).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (mulLeAdd i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (hptImpl i).2
  set X := S.map EvalDegreeCondition with hAlgebraMapEqEval
  have hMatrixIdentity_70 : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.map_mem_C EvalDegreeCondition S hSP.1
  have hPrimrecSuccEqZero_3 : X ≤ (A.pl P).T.o.pow (Fin q) := submoduleSystemSubLe_7 (A.pl P).T EvalDegreeCondition hSP.2.1
  have hconv := ClosedSubmoduleSystem.convexOnIci (T := (A.pl P).T) hMatrixIdentity_70 hPrimrecSuccEqZero_3
  set t : ℝ := (E : ℝ) - w with htdef
  have ht1Impl : 1 ≤ t := by rw [htdef]; linarith
  have hIntSmulEqZsmul : (A.pl P).T.normLeN X 0 = 0 := by
    unfold ClosedSubmoduleSystem.normLeN
    rw [ClosedSubmoduleSystem.sIdentity (T := (A.pl P).T) (hPrimrecSuccIdentity_3 _), (A.pl P).T.rel_eq_zero_of_le hPrimrecSuccEqZero_3]; rfl
  have hMulEqBy_56 : t * (A.pl P).T.normLeN X 1 ≤ (A.pl P).T.normLeN X t := by
    have ht0Impl : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one ht0Impl]; exact ht1Impl
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 ht0Impl.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, hIntSmulEqZsmul] at this
    rw [one_div_mul_cancel ht0Impl.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this ht0Impl.le
    rw [← mul_assoc, mul_one_div_cancel ht0Impl.ne', one_mul] at h3
    exact h3
  have hJImpl : FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P (v : ZMod P))) q e)) =
      (A.pl P).T.normLeN X 1 := by
    rw [matrixIdentity_572, ← matrixIdentity_701 P naturalInProof_68]
    exact resRed P EvalDegreeCondition (𝔟.b e)
  have hRangeEqInfinitePlace_2 : t * (A.pl P).T.normLeN X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine hMulEqBy_56.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (hptImpl i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans hpowImpl)
  have hSumMemUniv : ∑ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (PadicValIntPureTheory.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.rank := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (hptImpl i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [hJImpl]
  linarith

theorem sumLeValuationIdentity {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.rank + E * valuationIdentity P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := matrixEqFactorial (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with starInProof_8
  have hρ : 0 ≤ 𝔟.rank := by
    rw [← 𝔟.tendstoNhdsUniqueEq (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.isPure_and_localRank_eq_rank P _).2]
    exact ENNReal.toReal_nonneg
  have hordImpl : 0 ≤ valuationIdentity P 𝔟 (v : ZMod P) q := vAddIffValuation P h _ q
  have hJImpl : FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.rank := by
    have := hordImpl; unfold valuationIdentity at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with padicValNatInProof_3 | padicValNatInProof_3
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast padicValNatInProof_3.trans hw
    have h2 : 0 ≤ (E : ℝ) * valuationIdentity P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) hordImpl
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hq0Impl hρ)
    calc ∑ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.rank :=
          Finset.sum_le_sum fun i _ => mulBoundInProof_47 P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.rank := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.rank + E * valuationIdentity P 𝔟 (v : ZMod P) q := by nlinarith
  · have hAddIdentity_70 : (w : ℝ) + 1 ≤ E := by exact_mod_cast padicValNatInProof_3
    have key := fun e => sumLePadicValNat          P 𝔟 v hq E e hAddIdentity_70
    have hlim := filterGt P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, relGrpOver_3 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.rank - ((E : ℝ) - w) * FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.rank)) key
    have hwJ : (w : ℝ) * FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.rank := by
      rcases le_or_gt 0 (FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q)) with hJ0Impl | hJ0Impl
      · calc (w : ℝ) * FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.rank) :=
              mul_le_mul hw' hJImpl hJ0Impl (by positivity)
          _ = 2 * q ^ 2 * 𝔟.rank := by ring
      · have : (w : ℝ) * FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hJ0Impl.le
        nlinarith [mul_nonneg (mul_nonneg hq0Impl hq0Impl) hρ]
    unfold valuationIdentity
    nlinarith

end ZeroFreeHalfPlane
