import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura PureShimura.Dt Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.FixedLocusForms.ModCastBetaReduceTheory ValInvImpTheory
open W (submoduleAddSubmonoid IsStarProjectionCondition existsFderivContDiff aevalIff_2)

variable {D : Dt}

theorem arithmeticActionEqY_8 (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (1 : memPts D.n) y = y := by
  simp [arithmeticAction, Matrix.map_one]
theorem arithmeticActionIdentity_156 (a b : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := by
  rw [← aevalIffEqArithmeticAction, mulIdentity_7, aevalIffIdentity, aevalIffEqArithmeticAction, aevalIffEqArithmeticAction]
theorem arithmeticActionMembership_21 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  aevalIffEqArithmeticAction γ y ▸ (existsEqNegOfNatSmul h).2.2.2 y m
theorem mulVecLinEqBot {α : FlipCondition D.n ℚ} (a : D.subsemiringDep D α) {U : CoeffConstantZeroCondition D.n} (h : D.aevalEqPolynomial U = ⊥) :
    D.aevalEqPolynomial (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : CoeffConstantZeroCondition D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem arithmeticActionInProof_19 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) {x : MatrixMvPolynomialCondition D.n ℝ} (c : D.FiniteDimensionalStarCondition x) : D.FiniteDimensionalStarCondition (arithmeticAction γ x) := by
  have a := existsEqNegOfNatSmul h
  obtain ⟨-, -, -, m, -⟩ := injMatrix D D (isAlgebraicIff γ) _ x a (submoduleSpanInduction (subDep_2 c.1))
  refine ⟨arithmeticActionMembership_21 h c.1, ?_⟩
  rw [← aevalIffEqArithmeticAction]
  change D.aevalEqPolynomial (D.subDep (matrixInProof_4 (isAlgebraicIff γ) *ᵥ x)) = ⊥
  rw [m]
  exact mulVecLinEqBot a c.2
theorem detBound_18 {B : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl B) (z : ValInvImpTheory.TotalDegreeCondition D B) : (isKillingDistinct D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (detBound_3 z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (isKillingDistinct D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((isKillingDistinct D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have b0Impl : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := evalGtIdentity factorialBoundIdentity b0Impl b0Impl
  have prodEqMul : D.n * (B * B) ≤ A 2 B := evalGtIdentity factorialBoundIdentity (up n1) m1
  have maxLeMaxRightMap : D.n * (D.n * (B * B)) ≤ A 3 B := evalGtIdentity factorialBoundIdentity (up n1) prodEqMul
  have primrecGtPair : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := finrankEqSubmodule factorialBoundIdentity maxLeMaxRightMap (up n1)
  have f4 : D.n.factorial ≤ A 4 B := up (traceEqZero factorialBoundIdentity n1)
  have q5 := evalGtIdentity factorialBoundIdentity f4 primrecGtPair
  exact (Nat.add_le_add_right h' 1).trans (ad factorialBoundIdentity q5 (coeffEqSupport factorialBoundIdentity (by decide)))
theorem detNatAbs_7 : W.PrimeMatrixCondition D D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 1) ((isKillingDistinct D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [aevalIff_2] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem arithmeticActionInProof_20 {F : ℕ → ℕ} (g : submoduleCompletion F) {B k c : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (isKillingDistinct D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : memPts D.n} {w : MatrixMvPolynomialCondition D.n ℝ}
    (st : subringMvPolynomial ((D.n * F B + 1) ^ B) t)
    (al : MvPolynomialMatrixCondition ℝ (F (((isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : MvPolynomialMatrixCondition ℝ (casesZero F B) (arithmeticAction t w) := by
  have bindEqAlgebraMap : ContainsSpecialLinearImpl (F B) := factorialBoundIdentity.trans (succHG g B)
  have a1 : (isKillingDistinct D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad factorialBoundIdentity hX (powIdentity_2 le_rfl)
  have a2 : (isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad factorialBoundIdentity a1 (powIdentity_2 hk)
  have a3 : (isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad factorialBoundIdentity a2 (coeffEqSupport factorialBoundIdentity (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have a4Impl : ((isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad bindEqAlgebraMap (finrankEqSubmodule bindEqAlgebraMap a3 hc) (powIdentity_2 (succHG g B))
  have ackBound_2 : F (((isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up a4Impl (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := evalGtIdentity bindEqAlgebraMap (hn.trans (succHG g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad bindEqAlgebraMap s1 (coeffEqSupport bindEqAlgebraMap (by decide))
  have s3Impl : (D.n * F B + 1) ^ B ≤ A 3 (F B) := finrankEqSubmodule bindEqAlgebraMap s2 (powIdentity_2 (succHG g B))
  have s4Impl : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up s3Impl (by decide : 3 ≤ 9)).trans (g.le _)).trans (succHG g _)
  have wittVector_5 : ContainsSpecialLinearImpl (F (F (F B))) := (bindEqAlgebraMap.trans (succHG g _)).trans (succHG g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans wittVector_5
  have fin : A 1 (F (F (F B))) ≤ casesZero F B := matrixAckMembership g (i := 3) (j := 1) le_rfl
  intro j
  change IsAlgebraicSubringCondition (casesZero F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), IsAlgebraicSubringCondition (AckLeAckLtAckRightTheory.finrankEqSubmodule^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    AckLeAckLtAckRightTheory.subringCard_2 (AckLeAckLtAckRightTheory.subringInProof_14 ((st j.1 l).1.trans (by exact_mod_cast s4Impl)) (by omega)) (AckLeAckLtAckRightTheory.subringMono (al (l, ())) ackBound_2) K2
  have hs := AckLeAckLtAckRightTheory.sumMembership_3 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((succHG g B).trans ((succHG g _).trans (succHG g _)))).trans (AckLeAckLtAckRightTheory.xLePow_2 4 _)) hm
  exact AckLeAckLtAckRightTheory.subringMono hs (by rw [← Function.iterate_add_apply]; exact (AckLeAckLtAckRightTheory.powBoundUnfold wittVector_5).trans fin)
theorem cosRed : SubmoduleCompletionCondition_3 := fun cos F g red gMemAdjoin dim subringEqOne D R s smImpl => by
  have e0 : ∀ B, F B ≤ casesZero F B := fun B => leRflSuccLe g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have sBImpl := castLeMatrix s hB
    have factorialBoundIdentity : ContainsSpecialLinearImpl B := sBImpl.1
    obtain ⟨c, hc, e⟩ := dim D B sBImpl smImpl
    have h := e D 1 _ Γ B k n (fun i y => f y i) smImpl le_rfl detNatAbs_7 lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have bindEqAlgebraMap : ContainsSpecialLinearImpl (F B) := factorialBoundIdentity.trans (succHG g B)
    have x0 : (isKillingDistinct D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad factorialBoundIdentity (detBound_18 factorialBoundIdentity (ofNatLeNatCastNatAbs sBImpl)) (coeffEqSupport factorialBoundIdentity (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((isKillingDistinct D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := finrankEqSubmodule bindEqAlgebraMap x0 hc
    exact (evalGtIdentity bindEqAlgebraMap p1 (powIdentity_2 (succHG g B))).trans (leRflSuccLe g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have sBImpl := castLeMatrix s hB
    have factorialBoundIdentity : ContainsSpecialLinearImpl B := sBImpl.1
    obtain ⟨c, hc, e⟩ := subringEqOne D.n B factorialBoundIdentity sBImpl.2.1.1
    refine e D _ le_rfl smImpl detNatAbs_7.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have locInProof_64 : R ≤ ((isKillingDistinct D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := gMemAdjoin D _ y (castLeMatrix s locInProof_64) (FixedLocusForms.Bc.impGcongrSubset sp le_self_add)
    have gen := (red D B sBImpl).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans factorialBoundIdentity)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have mLeN : y ∈ D.X := sp.1.1
    have realInProof_2 : arithmeticAction t (arithmeticAction γ y) ∈ D.X := arithmeticActionMembership_21 ht (arithmeticActionMembership_21 hγ mLeN)
    have ye : y = arithmeticAction (γ⁻¹ * t⁻¹) (arithmeticAction t (arithmeticAction γ y)) := by
      rw [← arithmeticActionIdentity_156, ← arithmeticActionIdentity_156, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, arithmeticActionEqY_8]
    have pIdentity_19 := (arithmeticActionIff.1 sec).2 _ hδ _ realInProof_2
    rw [ye, pIdentity_19, hf _ ⟨arithmeticActionInProof_19 ht cm, arithmeticActionInProof_20 g factorialBoundIdentity sBImpl.2.1.1 hk hc (detBound_18 factorialBoundIdentity (ofNatLeNatCastNatAbs sBImpl)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (castLeMatrix s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : memPts D.n, subringMvPolynomial (F B) γ → subringMvPolynomial (casesZero F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end PureShimuraBounds.MatrixNatCastNatAbsTheory
