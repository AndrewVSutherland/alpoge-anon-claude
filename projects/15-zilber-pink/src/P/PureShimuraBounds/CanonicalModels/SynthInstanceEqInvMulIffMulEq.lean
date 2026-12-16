import P.PureShimuraBounds.CanonicalModels.SubmoduleMemSubring
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
open InvariantKernel.J (subMembership_6 maxIdentity)
variable {D : Dt} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura.F.CanonicalHeightsImpl) (boundedDegreePolynomial : SubringBaseCondition) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition)

theorem submoduleMatrix_10 (g : submoduleCompletion F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) B).trans (g.le B))
theorem ixImpl (g : submoduleCompletion F) (s : mvPowerSeries_3 D B) (m : subringInProof M B) : M ^ D.n ^ 2 ≤ F B :=
  have : mulIdentity (cardGt s.1) M 0 := ⟨m.2.2⟩
  have : mulIdentity (cardGt s.1) D.n 0 := ⟨s.2.1.1⟩
  submoduleMatrix_10 g (containsSpecialLinearIntermediate s.1 _)
include lv
theorem subringEqOne (g : submoduleCompletion F) (q : SubgroupSubgroupOfCarrier F D R) (b : R ≤ B) (m : subringInProof M B) (l : k ≤ F B) {u} (h : D.subringInProof_4 M k u) :
    (∀ y, subgroupEquiv_3 D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.subringEqOne (F B) (b.trans (succHG g B)) _ k l u (memPtsCastLe (maxIdentity lv m.1) (ixImpl g (ofNatLeSubsemiringDep q.sd b) m)) (subMembership_6 h)
include boundedDegreePolynomial it ho
theorem oneNeZeroZeroLe {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒞 : MatrixMvPolynomialCondition D.n ℝ → Prop} (p : 0 < M) (z : ContainsSpecialLinearImpl Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : mvPolynomialInProof_2.submoduleInProof_3 D M η w) (m : ∀ i, D.subringInProof_4 M (w * j) (f · i)) (d : TrdegOverCondition D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.subringInProof_4 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ expAevalIdentity Z (η y) ∧ expAevalIdentity Z (f y)) : TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨mvPolynomialInProof_2.minpolyIdentityMembership 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ hValueNonneg_29 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ mvPowerSeriesConstantCoeff_5 hOneBound_28 using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P colIdentityMemValuationSubring BinaryPolynomialImpl using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : mulIdentity (cardGt z) r 0 := ⟨l.1⟩
  have : mulIdentity (cardGt z) j 0 := ⟨l.2.1⟩
  have : mulIdentity (cardGt z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, CsImpl ℂ (cardGt z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, CsImpl ℂ (cardGt z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact hOneBound_28 y i⟩
  have supportEqUpdate : ElimCardValuationSubringCondition (A 1 Z) fun c : Unit × (κ → subringInProof_17 (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : subringInProof_17 (Fin r) j // Finsupp.weight 1 (finsuppAntidiagIffDegree μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (valuationLtOne_3 (c.2 i)) * u y i' = eval (x y) (valuationLtOne_3 (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (valuationLtOne_3 (c.2 i₀)) ≠ 0 := addSubmonoidImp z
  have cc : contDiffAtEqFderiv ℂ (κ → subringInProof_17 (Fin r) j → ℂ) ≤ A 1 Z := containsSpecialLinearIntermediate z _
  have e0 : ∀ y i, eval (x y) (valuationLtOne_3 fun μ : subringInProof_17 (Fin r) j => (P i).coeff (finsuppAntidiagIffDegree μ)) = σ y ^ j * f y i := fun y i => by
    rw [subringEqP (colIdentityMemValuationSubring i).totalDegree_le, hx, hom (colIdentityMemValuationSubring i), ← BinaryPolynomialImpl i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, c3Impl⟩, ofNatCond⟩ := (ForAllDataInProof.intermediateFieldInProof_10 Unit _ (A 1 Z) ((sAImpl z).factorialBoundIdentity 1) (Nat.zero_le _) cc _ supportEqUpdate () () (fun i μ => (P i).coeff (finsuppAntidiagIffDegree μ))
    ⟨fun i μ => by_contra fun n => μ.2 (colIdentityMemValuationSubring i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (hValueNonneg_29 _)) n₀)⟩).1
  rw [addIdentity_20] at ofNatCond
  have al : MvPolynomialMatrixCondition ℂ (A 1 (A 3 Z)) c := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ ((sAImpl z).factorialBoundIdentity 3) (Nat.zero_le _) (cc.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z)) _ _ (·.elim) ofNatCond
  rw [addIdentity_20] at al
  have hm : ∀ i, (valuationLtOne_3 (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range finsuppAntidiagIffDegree := by_contra fun q => n (coeffEqZero_5 _ q)
    exact by_contra fun q => n ((coeffIdentity_27 _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (valuationLtOne_3 (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := existsDvdRflFull lv boundedDegreePolynomial it ho (a := fun y i => eval (η y) (valuationLtOne_3 (c i))) (maxIdentity lv p) (fun i => ⟨subMembership_6 (fa i), subMembership_6 (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (valuationLtOne_3 (c i)) * f y i' - eval (η y) (valuationLtOne_3 (c i')) * f y i)
      ⟨(mvPolynomialInProof_2.minpolyIdentity D).sub_mem ((mvPolynomialInProof_2.minpolyIdentity D).mul_mem (fa i).1 (m i').1) ((mvPolynomialInProof_2.minpolyIdentity D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (hValueNonneg_29 ⟨y, e⟩)) (mvPowerSeriesConstantCoeff_5 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => c3Impl (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => valuationLtOne_3 (c i), inv_ne_zero t0, fun i => ⟨hm i, (matrixInProof_211 (fun μ => al (i, μ, ())) ((containsSpecialLinearIntermediate z _).trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem analyticAtLtMvPolynomial (g : submoduleCompletion F) : SubringCardCondition_4 F := fun D R q B b M w r η j κ _ f m l u v isHomogeneousIdentity d v' => by
  have z : ContainsSpecialLinearImpl B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (succHG g _).trans (succHG g _)
  have a' := a.trans (succHG g _)
  have : mulIdentity (cardGt z) w 0 := ⟨le_trans (by omega) l⟩
  have : mulIdentity (cardGt z) j 0 := ⟨le_trans (by omega) l⟩
  exact (oneNeZeroZeroLe lv boundedDegreePolynomial it ho m.1 (le_trans z a') (by omega) u.2 isHomogeneousIdentity d (fun k e _ => subringEqOne lv g q b m (e.trans (submoduleMatrix_10 g (containsSpecialLinearIntermediate z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      impOfNatLe h (((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans (g.le _)).trans (matrixEqTrace g (j := 4) (k := 9) (by omega) B))

end PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
