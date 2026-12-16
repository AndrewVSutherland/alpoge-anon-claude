module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationLamCondition
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ConstEqZero
public import P.IntegralSubmoduleSystems.IntegralModelReduction.FilterGt
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationIdentityEqZero
public import P.IntegralSubmoduleSystems.IntegralModelReduction.Matrix2
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SubgroupEquivProd
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelIdentity
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SupportMonomialEqMatrix
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem matrixIdentity_1078 {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* AlgebraicClosureZMod P} (u : O) {q e : ℕ} {EvalDegreeCondition : Matrix (Fin q) (Fin e) O}
    (naturalInProof_68 : ∀ i j, ((P : ℕ) : O) ∣ EvalDegreeCondition i j -
      (toidealMvPowerSeries (trunc ℤ q e) * symPowMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    EvalDegreeCondition.map ι = matrixInProof_66 (toZeroMatrix ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) q e := by
  have hdetImpl : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← matrixEqSupportMonomial_5 ι u, supportMonomialIdentity_7 ι hdetImpl q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have htrImpl : (toidealMvPowerSeries (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← htrImpl]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (AlgebraicClosureZMod P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := naturalInProof_68 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem relBound_79 (T : ClosedSubmoduleSystem) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

theorem submoduleSystemSubLe_14 (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

theorem sumLePadicValNat {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (Z : DepSubalgebraEndDegreeDepData B ι R) (𝔟 : SaturatedFamily M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (padicValNatInProof_3 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.rank - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        FiniteMassSubmoduleSystem.rank (M := R) ((Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) q e)) := by
  classical
  obtain ⟨EvalDegreeCondition, V, L, hVolumeBound, hBoundaryEqCanonicalHeights, naturalInProof_68, -⟩ := matrixEqFactorial_3 (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.grpOver (𝔟.b e) with hSdef
  have hSP : B.T.IsPure S := (B.hGrpOverIdentity (𝔟.b e)).1
  set X := B.optionEquivLeftEqAeval_3 EvalDegreeCondition S with hAlgebraMapEqEval
  have hPrimrecSuccIdentity_3 : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.L_le_C κ (B.T.pow_mem κ)
  set U : B.T.Sub Unit := B.T.scale (E : ℝ) (B.T.o.pow Unit) with hU
  have hYEqInl : ∀ i : Fin q, B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (selImpl ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.isoMapOrderIsoEq, B.xIdentity_19]
    congr 1
    ext k j
    have hij := congrFun (congrFun hVolumeBound i) j
    simp only [matrixInProof_522] at hij
    simp only [monomialRow, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, selImpl]
    rfl
  have hptImpl : ∀ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.rank ∧
      B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1)) with hIdef
    have hIP : B.T.IsPure I := (B.hGrpOverIdentity _).1
    have hIntSmulEqZsmul_2 : B.T.localRank I = 𝔟.rank := by
      rw [hIdef, (B.hGrpOverIdentity _).2, 𝔟.tendstoNhdsUniqueEq (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.rank := hIntSmulEqZsmul_2 ▸ ENNReal.toReal_nonneg
    have hY : B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) S ≤ I := by
      refine (B.toLinearMapIdentity (monomialRow (s, 1) e) (𝔟.b e)).trans (B.grpOver.monotone ?_)
      have mulLeAdd : (toF (𝔽 := 𝔽) (monomialRow (s, 1) e) : Matrix Unit (Fin e) 𝔽) = monomialRow (algebraMap O 𝔽 s, 1) e := by
        rw [toF, matrixIdentity_69, map_one]
      rw [mulLeAdd]
      exact le_iSup (fun e => (𝔟.b e).map (monomialRow (algebraMap O 𝔽 s, 1) e)) e
    have hsum := ArithmeticProofFramework.PadicValIntPureTheory.relEqENNReal_5 (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [hIntSmulEqZsmul_2] at hsum
    have hNeInProof : B.T.rel I (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) S ⊔ B.T.scale (E : ℝ) I) +
        B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hNeInProof
    refine ⟨?_, h2⟩
    have hENNRealIdentity_9 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at hENNRealIdentity_9
    have hle : B.relGrpOver_3 𝔟 s E ≤ (B.T.rel I (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) S ⊔ B.T.scale (E : ℝ) I)).toReal := by
      unfold relGrpOver_3
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have mulLeAdd : ∀ i : Fin q, B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.comap (selImpl ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [hYEqInl i, MeasuredSubmoduleSystem.relIdentity_6 B.T.toMeasuredSubmoduleSystem]
  set rulesImpl := B.T.scale (E : ℝ) (B.T.o.pow (Fin q)) with hBdefImpl
  set C' := B.T.scale ((E : ℝ) - w) (B.T.o.pow (Fin q)) with hCdef
  have hPolynomialIdentity_2 : U.pow (Fin q) = rulesImpl := by
    rw [hU, hBdefImpl, ClosedSubmoduleSystem.nIdentity, ClosedSubmoduleSystem.univIdentitySupIdentityEq (T := B.T) _ (by simpa [ClosedSubmoduleSystem.nIdentity] using hPrimrecSuccIdentity_3 Unit)]
  have hBC : rulesImpl ∈ B.T.C (Fin q) := B.T.scale_mem_C _ _ (hPrimrecSuccIdentity_3 _)
  have hXC : X ∈ B.T.C (Fin q) := B.matrixInProof_159 EvalDegreeCondition S hSP.1
  have hZImpl : X ⊓ rulesImpl.comap V ≤ C' := by
    set ZsImpl := X ⊓ rulesImpl.comap V with spaceInProof_38
    have hZC : ZsImpl ∈ B.T.C (Fin q) := B.T.inf_comap_mem_C V X hXC rulesImpl hBC
    have hZV : ZsImpl.map V ≤ rulesImpl := SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have algebraMapInProof_149 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have hnatImpl : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [hnatImpl, padicValInt.of_nat]
    have hell : SubmoduleSystem.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        ZsImpl = B.T.scale (w : ℝ) ZsImpl := by
      rw [B.subgroupEquivProd ZsImpl hZC _ hc0, algebraMapInProof_149]
    have hAevalEqPow : B.T.scale (w : ℝ) ZsImpl ≤ rulesImpl := by
      rw [← hell, ← hBoundaryEqCanonicalHeights, ← SubmoduleSystem.Sub.hIdentity L V ZsImpl]
      refine (SubmoduleSystem.Sub.monoIdentity L hZV).trans ?_
      rw [hBdefImpl, ← ClosedSubmoduleSystem.mapMatrixEqUnits (T := B.T) _ L (hPrimrecSuccIdentity_3 _)]
      exact (ClosedSubmoduleSystem.monotoneInProof (T := B.T) _ (B.T.map_mem_C L _ (hPrimrecSuccIdentity_3 _)) (hPrimrecSuccIdentity_3 _)).2
        (submoduleSystemSubLe_14 B.T L le_rfl)
    have h2 : B.T.scale (w : ℝ) C' = rulesImpl := by
      rw [hCdef, hBdefImpl, ← ClosedSubmoduleSystem.singleEqMul (T := B.T) _ _ (hPrimrecSuccIdentity_3 _)]; congr 1; ring
    refine (ClosedSubmoduleSystem.monotoneInProof (T := B.T) (w : ℝ) hZC (B.T.scale_mem_C _ _ (hPrimrecSuccIdentity_3 _))).1 ?_
    rw [h2]; exact hAevalEqPow
  have hrel : B.T.rel X C' ≤ B.T.rel X (rulesImpl.comap V) := by
    rw [← B.T.rel_inf X (rulesImpl.comap V)]
    exact MeasuredSubmoduleSystem.relBound B.T.toMeasuredSubmoduleSystem X hZImpl
  have hpowImpl : B.T.rel X (rulesImpl.comap V) ≤
      ∑ i : Fin q, B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← hPolynomialIdentity_2]
    refine (relBound_79 B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (mulLeAdd i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (hptImpl i).2
  have hPrimrecSuccEqZero_3 : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (SubmoduleSystem.Sub.monoIdentity EvalDegreeCondition ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.matrixInProof_271 EvalDegreeCondition)
  have hconv := ClosedSubmoduleSystem.convexOnIci (T := B.T) hXC hPrimrecSuccEqZero_3
  set t : ℝ := (E : ℝ) - w with htdef
  have ht1Impl : 1 ≤ t := by rw [htdef]; linarith
  have hIntSmulEqZsmul : B.T.normLeN X 0 = 0 := by
    unfold ClosedSubmoduleSystem.normLeN
    rw [ClosedSubmoduleSystem.sIdentity (T := B.T) (hPrimrecSuccIdentity_3 _), B.T.rel_eq_zero_of_le hPrimrecSuccEqZero_3]; rfl
  have hMulEqBy_56 : t * B.T.normLeN X 1 ≤ B.T.normLeN X t := by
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
  have hJImpl : FiniteMassSubmoduleSystem.rank (M := R) ((Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) q e)) =
      B.T.normLeN X 1 := by
    rw [← matrixIdentity_1078 u naturalInProof_68]
    exact Z.matrixSub_9 EvalDegreeCondition (𝔟.b e)
  have hRangeEqInfinitePlace_2 : t * B.T.normLeN X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine hMulEqBy_56.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (hptImpl i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans hpowImpl)
  have hSumMemUniv : ∑ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.optionEquivLeftEqAeval_3 (monomialRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.rank := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (hptImpl i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [hJImpl]
  linarith

theorem sumLeValuationIdentity {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (Z : DepSubalgebraEndDegreeDepData B ι R) {𝔟 : SaturatedFamily M}
    (h : 𝔟.HasFiniteDegree) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.rank + E * Z.valuationIdentity 𝔟 ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := matrixEqFactorial_3 (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with starInProof_8
  set x : OnePoint (AlgebraicClosureZMod P) := ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) with hx
  have hρ : 0 ≤ 𝔟.rank := by
    rw [← 𝔟.tendstoNhdsUniqueEq (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.hGrpOverIdentity _).2]
    exact ENNReal.toReal_nonneg
  have hordImpl : 0 ≤ Z.valuationIdentity 𝔟 x q := Z.vAddIffValuation h x q
  have hJImpl : FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) ≤ q * 𝔟.rank := by
    have := hordImpl; unfold DepSubalgebraEndDegreeDepData.valuationIdentity at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with padicValNatInProof_3 | padicValNatInProof_3
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast padicValNatInProof_3.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.valuationIdentity 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) hordImpl
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hq0Impl hρ)
    calc ∑ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.rank :=
          Finset.sum_le_sum fun i _ => B.mulBoundInProof_47 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.rank := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.rank + E * Z.valuationIdentity 𝔟 x q := by nlinarith
  · have hAddIdentity_70 : (w : ℝ) + 1 ≤ E := by exact_mod_cast padicValNatInProof_3
    have key := fun e => B.sumLePadicValNat        Z 𝔟 u hq E e hAddIdentity_70
    have hlim := Z.filterGt 𝔟              x q
    have hle : ∑ i : Fin q, B.relGrpOver_3 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.rank - ((E : ℝ) - w) * FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.rank)) key
    have hwJ : (w : ℝ) * FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.rank := by
      rcases le_or_gt 0 (FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q)) with hJ0Impl | hJ0Impl
      · calc (w : ℝ) * FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) ≤ (2 * q) * (q * 𝔟.rank) :=
              mul_le_mul hw' hJImpl hJ0Impl (by positivity)
          _ = 2 * q ^ 2 * 𝔟.rank := by ring
      · have : (w : ℝ) * FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hJ0Impl.le
        nlinarith [mul_nonneg (mul_nonneg hq0Impl hq0Impl) hρ]
    unfold DepSubalgebraEndDegreeDepData.valuationIdentity
    nlinarith

end PairCondition
end ZeroFreeHalfPlane.Field
