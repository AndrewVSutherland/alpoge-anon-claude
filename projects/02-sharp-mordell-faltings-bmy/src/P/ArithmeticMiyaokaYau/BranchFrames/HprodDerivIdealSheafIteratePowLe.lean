import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem sumIdentity_280 {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J] {v : AbsoluteValue k ℝ}
    (hvImpl : IsNonarchimedean v) {A : Set K} {g : J → K} (h : ∀ a ∈ A, ∃ t, g t = a) (h' : ∀ t, g t ∈ A ∨ g t = 0)
    (φ : K) : φ ∈ gramEqDet v A ↔ ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t := by
  constructor
  · rintro ⟨n, c, q, h1, rfl⟩
    refine Finset.sum_induction _ (fun φ => ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t) ?_
      ⟨0, by simp, by simp⟩ fun i _ => ?_
    · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun t => (hvImpl _ _).trans (max_le (hc t) (hc' t)), by simp [add_smul, Finset.sum_add_distrib]⟩
    · obtain ⟨t, ht⟩ := h _ (h1 i).1
      refine ⟨fun t' => if t' = t then c i else 0, fun t' => ?_, by simp [ite_smul, ht]⟩
      beta_reduce
      split_ifs
      exacts [(h1 i).2, by simp]
  · rintro ⟨c, hc, rfl⟩
    let e := (Fintype.equivFin {t // g t ∈ A}).symm
    refine ⟨_, fun i => c (e i), fun i => g (e i), fun i => ⟨(e i).2, hc _⟩, ?_⟩
    rw [e.sum_comp fun t => c t • g t, ← Finset.sum_subtype (Finset.univ.filter fun t => g t ∈ A) (by simp)
      fun t => c t • g t]
    exact (Finset.sum_filter_of_ne fun t _ h => (h' t).resolve_right fun e => h (by rw [e, smul_zero])).symm

theorem hprodDerivIdealSheafIteratePowLe : ArithmeticLocCondition_2 := by
  intro cl mapMulMulNeZeroEq re _ S k K _ _ _ _ D hD v hvImpl ν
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
  let g : FlatComapBoundMemSpanData S → K := Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) *
    D.G ν _ t.2.2) (Sum.elim (fun t => if ν ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)
  have g1 (t) : g t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, SrcCompatAevalIffTgtData (D.Q (S.σ j)) (g t) ((D.oneLeValuation ν).rangeEqTop ν j t) := by
    rcases t with t | t | t
    · exact ⟨mul ((re _ _ (mem _ prodEqMul _)).2.1 _ (mem _ prodEqMul _)) (mem _ maxLeMaxRightMap _) (by omega), fun j =>
        (((hasImpl (mem _ prodEqMul _) _).mul cl (hasDerivAtGtSingle (mem _ prodEqMul _) _)).intermediateFieldGt cl
          ((hasImpl (mem _ prodEqMul _) _).mul cl (hasDerivAtGtSingle (mem _ prodEqMul _) _))).mul cl (hasImpl (mem _ maxLeMaxRightMap _) _)⟩
    · simp only [g, MatrixDimDimData.rangeEqTop, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact ⟨mul (mem _ m1 _) (mem _ modelInProof _) e2, fun j => (hasImpl (mem _ m1 _) _).mul cl (hasImpl (mem _ modelInProof _) _)⟩
      · exact ⟨zero_mem _, fun j => by simpa using SrcCompatAevalIffTgtData.const cl (y := D.Q (S.σ j)) 0⟩
    · exact ⟨Submodule.smul_mem _ _ (mem _ sizeInProof _), fun j => (hasImpl (mem _ sizeInProof _) _).smul cl _⟩
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ sizeInProof).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun i _ => (hasImpl (mem _ sizeInProof i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((hasImpl h _).intermediateFieldGt cl (hasImpl h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < submatrixDet v ((D.oneLeValuation ν).rangeEqTop ν) 1 := by
    refine lt_of_lt_of_le ?_ (((mapMulMulNeZeroEq.mvPolynomialIffEval k _ _ ((D.oneLeValuation ν).rangeEqTop ν)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.oneLeValuation ν).rangeEqTop ν).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.oneLeValuation ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : FlatComapBoundMemSpanData S) : ∃ c, (1 : FlatComapBoundMemSpanData S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.oneLeValuation ν).dimCarrier v ν t = v c := by
    obtain ⟨c, hc⟩ := (mapMulMulNeZeroEq.spanInProof_7 k _ _ v ((D.oneLeValuation ν).rangeEqTop ν) 1 hvImpl one).1
    rcases t with t | t
    exacts [⟨1, by simp [MatrixDimDimData.dimCarrier]⟩, ⟨c⁻¹, by simp [MatrixDimDimData.dimCarrier, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((mapMulMulNeZeroEq.mvPolynomialIffEval k _ _ ((D.oneLeValuation ν).matrixDim_2 ν)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.oneLeValuation ν).matrixDim_2 ν).submatrix id Sum.inl = 1 := by
      ext i j
      simp [MatrixDimDimData.matrixDim_2, Matrix.one_apply]
    simp [this, MatrixDimDimData.dimCarrier]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : FlatComapBoundMemSpanData S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.oneLeValuation ν).matrixDim_2 ν l (.inr (j, σ, i))) * (D.oneLeValuation ν).dimCarrier v ν (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun i _ => (hasImpl (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (hasImpl (mem _ modelInProof j) _)).2
    have h2 (c : FlatComapBoundMemSpanData S → k) (l) := (SrcCompatAevalIffTgtData.mprInProof cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : FlatComapBoundMemSpanData S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.oneLeValuation ν).A i (S.σ l) * (D.oneLeValuation ν).D j (S.σ l)) =
          ((D.oneLeValuation ν).rangeEqTop ν).mulVec c := by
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
  have finrankEqProd (a : Fin (dim S.g 2) → k) : idealEqLog v ((D.oneLeValuation ν).matrixDim_2 ν) ((D.oneLeValuation ν).dimCarrier v ν) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.oneLeValuation ν).matrixDim_2 ν l (.inr (j, σ, i))) * (D.oneLeValuation ν).dimCarrier v ν (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [MatrixDimDimData.matrixDim_2, MatrixDimDimData.dimCarrier]
    · simp only [Prod.forall]
  have cbImpl (φ) := sumIdentity_280 hvImpl (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), (ν : ℕ) ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : ν ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have addGt_14 := sumIdentity_280 hvImpl (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (addGt_14 η).mp h1
    exact ⟨a, (finrankEqProd a).mpr ⟨ha, fun j => (key a j).mp ((cbImpl _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(addGt_14 _).mpr ⟨a, ((finrankEqProd a).mp ha).1, rfl⟩, fun j => (cbImpl _).mpr ((key a j).mpr (((finrankEqProd a).mp ha).2 j))⟩

end Arithmetic.Parshin.DataImpl
