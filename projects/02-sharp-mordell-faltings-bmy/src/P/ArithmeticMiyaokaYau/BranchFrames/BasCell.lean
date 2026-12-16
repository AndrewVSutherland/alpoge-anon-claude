import P.ArithmeticMiyaokaYau.BranchFrames.Coord2
import P.ArithmeticMiyaokaYau.BranchFrames.HprodDerivIdealSheafIteratePowLe

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem genBound_3 (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) {S : DepTauCardDepData} {k K : Type} [Field k] [Field K] [Algebra k K]
    [IrreducibleSubmoduleCondition k K] {D : BaseRedAlgebraMapOnFunData k K S} (hD : D.InjOnSubmoduleCondition) (ν : Fin S.g) (n : ℕ) (t : FlatComapBoundMemSpanData S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, SrcCompatAevalIffTgtData (D.Q (S.σ j)) (D.gen ν n t) ((D.oneLeValuation ν).rangeEqTop n j t) := by
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := wBound S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := BijectiveOfRealCondition.zModIff (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ normLePow D.X D.b S.L := hD.normLePow.1.le ⟨j, rfl⟩
  have hasImpl {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : SrcCompatAevalIffTgtData (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have hasDerivAtGtSingle {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : SrcCompatAevalIffTgtData (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ prodEqMul _)).2.1 _ (mem _ prodEqMul _)) (mem _ maxLeMaxRightMap _) (by omega), fun j =>
      (((hasImpl (mem _ prodEqMul _) _).mul cl (hasDerivAtGtSingle (mem _ prodEqMul _) _)).intermediateFieldGt cl
        ((hasImpl (mem _ prodEqMul _) _).mul cl (hasDerivAtGtSingle (mem _ prodEqMul _) _))).mul cl (hasImpl (mem _ maxLeMaxRightMap _) _)⟩
  · simp only [BaseRedAlgebraMapOnFunData.gen, MatrixDimDimData.rangeEqTop, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ modelInProof _) e2, fun j => (hasImpl (mem _ m1 _) _).mul cl (hasImpl (mem _ modelInProof _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using SrcCompatAevalIffTgtData.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ sizeInProof _), fun j => (hasImpl (mem _ sizeInProof _) _).smul cl _⟩

theorem genGenBound (cl : CardInjectiveSupportMonomialPrimes) (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (re : RegularImpl) : AbsoluteValueIsNonarchimedean := by
  intro S k K _ _ _ _ D hD v hvImpl ν n
  let g := D.gen ν n
  have g1 := genBound_3 cl re hD ν n
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := wBound S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := BijectiveOfRealCondition.zModIff (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ normLePow D.X D.b S.L := hD.normLePow.1.le ⟨j, rfl⟩
  have hasImpl {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : SrcCompatAevalIffTgtData (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have hasDerivAtGtSingle {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : SrcCompatAevalIffTgtData (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ sizeInProof).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun i _ => (hasImpl (mem _ sizeInProof i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((hasImpl h _).intermediateFieldGt cl (hasImpl h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < submatrixDet v ((D.oneLeValuation ν).rangeEqTop n) 1 := by
    refine lt_of_lt_of_le ?_ (((mapMulMulNeZeroEq.mvPolynomialIffEval k _ _ ((D.oneLeValuation ν).rangeEqTop n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.oneLeValuation ν).rangeEqTop n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.oneLeValuation ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : FlatComapBoundMemSpanData S) : ∃ c, (1 : FlatComapBoundMemSpanData S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.oneLeValuation ν).dimCarrier v n t = v c := by
    obtain ⟨c, hc⟩ := (mapMulMulNeZeroEq.spanInProof_7 k _ _ v ((D.oneLeValuation ν).rangeEqTop n) 1 hvImpl one).1
    rcases t with t | t
    exacts [⟨1, by simp [MatrixDimDimData.dimCarrier]⟩, ⟨c⁻¹, by simp [MatrixDimDimData.dimCarrier, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((mapMulMulNeZeroEq.mvPolynomialIffEval k _ _ ((D.oneLeValuation ν).matrixDim_2 n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.oneLeValuation ν).matrixDim_2 n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [MatrixDimDimData.matrixDim_2, Matrix.one_apply]
    simp [this, MatrixDimDimData.dimCarrier]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : FlatComapBoundMemSpanData S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.oneLeValuation ν).matrixDim_2 n l (.inr (j, σ, i))) * (D.oneLeValuation ν).dimCarrier v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun i _ => (hasImpl (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (hasImpl (mem _ modelInProof j) _)).2
    have h2 (c : FlatComapBoundMemSpanData S → k) (l) := (SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : FlatComapBoundMemSpanData S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.oneLeValuation ν).A i (S.σ l) * (D.oneLeValuation ν).D j (S.σ l)) =
          ((D.oneLeValuation ν).rangeEqTop n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ modelInProof j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((mapMulMulNeZeroEq.span k _ _ v _ 1 hvImpl one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, MatrixDimDimData.dimCarrier, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have finrankEqProd (a : Fin (dim S.g 2) → k) : idealEqLog v ((D.oneLeValuation ν).matrixDim_2 n) ((D.oneLeValuation ν).dimCarrier v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.oneLeValuation ν).matrixDim_2 n l (.inr (j, σ, i))) * (D.oneLeValuation ν).dimCarrier v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [MatrixDimDimData.matrixDim_2, MatrixDimDimData.dimCarrier]
    · simp only [Prod.forall]
  have cbImpl (φ) := sumIdentity_280 hvImpl (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have addGt_14 := sumIdentity_280 hvImpl (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (addGt_14 η).mp h1
    exact ⟨a, (finrankEqProd a).mpr ⟨ha, fun j => (key a j).mp ((cbImpl _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(addGt_14 _).mpr ⟨a, ((finrankEqProd a).mp ha).1, rfl⟩, fun j => (cbImpl _).mpr ((key a j).mpr (((finrankEqProd a).mp ha).2 j))⟩

theorem basCell (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) : AbsoluteValueCondition := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (wBound S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ normLePow D.X D.b S.L := hD.normLePow.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.oneLeValuation ν).coordImpl n t j = c j := by
    have : (fun l => (D.oneLeValuation ν).rangeEqTop n l t) = ∑ i, c i • (D.oneLeValuation ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((genBound_3 cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun i _ => SrcCompatAevalIffTgtData.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (BijectiveOfRealCondition.zModIff bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [MatrixDimDimData.coordImpl, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      ArithmeticRelativeFormCarrier v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.oneLeValuation ν).coordImpl n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (genBound_3 cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have k1Impl (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have k2Impl (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [MatrixDimDimData.maximalIdealIdentity, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (k1Impl (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (k2Impl (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (k1Impl t δ).mp (h.wr _ _ _) j
  · refine (k2Impl t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
