import P.PureShimuraBounds.SpreadingOutSubrings.RowPowThree

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank DepTauCardDepData)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData)
open MonodromyFramework.AlgImpl (yMemPts_2)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n N : ℕ} {c : LstSubgroupCondition μ n} {y : MatrixMvPolynomialCondition D.n ℝ}
local notation "elimInProof_8" => algebraMap ℂ (IdealMembershipIsOpenIsCompactData.M μ)

theorem comapEqValuation (jt : MvPolynomialSpanBoundCondition) (r : c.CoeffEvalCondition y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ CutOutInWeightContainsSpecial D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.ValuationNatAbsCondition y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, b1Impl, b2Impl, b3Impl, b4Impl⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite b4Impl
  have := Fintype.ofFinite s
  have kkImpl := fun x => (((jt D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((kkImpl x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (b3Impl ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (kkImpl x).2 ((k x).1 h) _ _ (b1Impl p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) b4Impl).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp b4Impl q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, b2Impl m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem lieInProof_63 {F : Type} [Field F] {s : Fin N → FlipCondition N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = continuousInProof_2 s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, continuousIdentity_3]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [mulVecDotProductEq, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, mulIdentity_3, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (continuousInProof_2 _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : PureShimura.N.EqvSymCondition) (auImpl : PureShimura.N.SubfieldCountableCondition) (va : FiniteDimensionalFinrankCondition_2) (jt : MvPolynomialSpanBoundCondition) (aevalMemSubmodule : MvPolynomialAnalyticOnNhdCondition) : SubfieldSubringCondition :=
    fun T D o m K μ ψ n a c x L prodEqZero hc coeffIffRange axImpl hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := coeffIffRange x axImpl
  have hy := r.1
  have j0Impl := (jt D K μ n c).1
  have matrixIdentityEqToP := fun y r => ((jt D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := comapEqValuation jt r rk k
  obtain ⟨X, hX⟩ := mulEqOne_19 rk
  obtain ⟨𝓔, toNatInProof_18⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.CoeffEvalCondition y → SubringMatrixCondition_7 μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => toNatInProof_18 ▸ ⟨monomialMemK r _ _ j, rfl⟩
  have cardBound_4 : ∀ j, CutOutInWeightContainsSpecial D ((1 - X * E₀ : FlipCondition D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : FlipCondition D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have submatrixInProof : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => j0Impl _ (cardBound_4 j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := toNatInProof_18 ▸ Matrix.ext fun i => congrFun (submatrixInProof _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := mulEqOne_19 v1
    have := e0.mul hy ((SubringMatrixCondition_7.const hy X).mul hy (SubringMatrixCondition_7.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (SubringMatrixCondition_7.const hy X)).fderivIdentity hy d
  have mvPolynomialInProof_12 := (SubringMatrixCondition_7.const hy X).mul hy gi
  have y1Impl := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have y0Impl := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), submatrixInProof]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at mvPolynomialInProof_12 y1Impl y2
  generalize X * (V * X)⁻¹ = Y₀ at mvPolynomialInProof_12 y0Impl
  have un : ∀ {p q : MatrixMvPolynomialCondition s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, y1Impl, vecMul_one] using congrArg (· ᵥ* Y) h
  have subfieldIdentity_3 : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have subalgebraInProof_26 : ∀ u e, ∃ ρ : MatrixMvPolynomialCondition s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, g0Impl⟩, h⟩ := powerSeriesExpand prodEqZero hL (c.row u e ᵥ* Y) fun j =>
      ⟨(subringInProof_10.inlIdentity_2 hy (fun k => ⟨monomialMemK r u e k, rfl⟩) fun k => mvPolynomialInProof_12 k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := rowIdentity_5 (c := c) (isUnitMat γ) q fun b => (hc b).1 ▸ pullSubringEq prodEqZero va p q (existsVal_2 a axImpl b).choose_spec
        have hMatEqMatrix : 𝓔.map π * (idealEqFinrank (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := toNatInProof_18 ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ hMatEqMatrix.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := aevalMemSubmodule T D o m K μ ψ n a c x L prodEqZero hc coeffIffRange axImpl hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (toNatInProof_18 ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, mulEqOne_42 prodEqZero hL va _ g0Impl⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => g0Impl (z ▸ (subringInProof_10.aevalIff hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, toNatInProof_18, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using subalgebraInProof_26
  obtain ⟨S, hS⟩ := auxData (μ := μ) hy
  have nb := filterUpwardsSelfMemNhdsWithin r
  have mvPolynomialIff : ∀ y, c.CoeffEvalCondition y → ∀ x, D.natDegreeNeEval_2 y *ᵥ x = x → c.ValuationNatAbsCondition y 1 x := fun y r x e =>
    (matrixIdentityEqToP y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have hColIdentityIdentity : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have matrixSumApply := AutomorphicForms.P.chartMulIdentity ch auImpl hy
    have traceEqMul : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((AutomorphicForms.P.E D (o.pr x))⁻¹ * D.natDegreeNeEval_2 (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => fEqG_4 hy (nb.mono fun y r => ⟨_, subringInProof_10.inlIdentity_2 r.1 (fun k => ⟨monomialMemK r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (subringInProof_10 μ y 0) (mvPolynomialIff y r _ (funext fun k => congrFun (congrFun (show D.natDegreeNeEval_2 y *
          (AutomorphicForms.P.E D y * ((AutomorphicForms.P.E D (o.pr x))⁻¹ * D.natDegreeNeEval_2 (o.pr x) * Y₀)) = AutomorphicForms.P.E D y * ((AutomorphicForms.P.E D (o.pr x))⁻¹ * D.natDegreeNeEval_2 (o.pr x) * Y₀) by
            rw [← matrixSumApply.b, Matrix.mul_assoc (D.natDegreeNeEval_2 D.y₀), ← Matrix.mul_assoc (AutomorphicForms.P.E D y), ← Matrix.mul_assoc (D.natDegreeNeEval_2 y),
              (AutomorphicForms.P.chartMulIdentity ch auImpl r.1).a]) k) i) u e l)).mpr (subringInProof_10.aevalIff r.1)⟩)
    have hAevalIdentity_52 := e0.mul hy ((hS _ hy).mul hy (.const hy ((AutomorphicForms.P.E D (o.pr x))⁻¹ * D.natDegreeNeEval_2 (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ matrixSumApply.u, ← Matrix.mul_assoc _⁻¹] at hAevalIdentity_52
    generalize S * ((AutomorphicForms.P.E D (o.pr x))⁻¹ * D.natDegreeNeEval_2 (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at traceEqMul hAevalIdentity_52
    have q : SubringMatrixCondition_7 μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : FlipCondition s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact SubringMatrixCondition_7.ackMembership hy j i
      have := (matrixIdentityEqToP _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ y0Impl :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (subringFoldr r (w j) (b j) _).2.symm.trans ((congrArg _ ((rowEqCoeff c _ _ _).symm.trans (j0Impl _ this _ _))).trans (subringInProof_10.aevalIff hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← y0Impl]
      subst hV
      exact (congrArg (subringInProof_10 μ _ _) this).mpr (hAevalIdentity_52 j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.fderivIdentity hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ traceEqMul u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from toNatInProof_18 ▸ traceEqMul _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • comapIdentity D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    fEqG_4 hy (nb.mono fun y r => ⟨_, subringInProof_10.inlIdentity_2 r.1 (fun k => ⟨monomialMemK r u e k, rfl⟩) fun k =>
      subringInProof_10.inlIdentity_2 r.1 (hS y r.1 k) fun j => subringInProof_10.const r.1 _, by
        have t := mvPolynomialIff y r _ (AutomorphicForms.P.chartImpl ch auImpl r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change subringInProof_10 μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ AutomorphicForms.P.E D y *ᵥ (-I • comapIdentity D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(matrixIdentityEqToP y r _).1.2 (by simp [MonodromyFramework.AlgImpl.ofRealIdentity_9, show D.ofRealIdentity_2 y *ᵥ comapIdentity y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq (comapIdentity y) (comapIdentity y)) k)]) [] e le_rfl]
          simpa using subringInProof_10.aevalIff r.1
        | [i], _ =>
          rw [((jt D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (subringInProof_10.ackMembership r.1).existsCharZeroIsAlgClosed r.1
          · simpa [t] using subringInProof_10.aevalIff r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : MatrixMvPolynomialCondition s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, toNatInProof_18]; rfl))
      · simp [hColIdentityIdentity u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x axImpl i _ _ ((hL _).1 f.2).choose_spec)
  let matrixIdentityToLieHom : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have polynomialDerivative_8 : ∀ i f, φ (matrixIdentityToLieHom i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have contDiffAtInProof : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) toNatInProof_18).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have colIdentity : ∀ u e, ∃ t : FlipCondition s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.colIdentity (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, rowEqCoeff, Matrix.sub_apply, mul_apply, transpose_apply, LstSubgroupCondition.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (matrixIdentityToLieHom i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [mulEqAdd_9, transpose_map, contDiffAtInProof] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (matrixIdentityToLieHom i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => polynomialDerivative_8 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, rowEqCoeff]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => colIdentity (w i) (b i)
  let P : RangeIsAlgClosedCondition L s.N n := ⟨fun b => ⟨_, (hL _).2 (existsVal_2 a axImpl b)⟩, matrixIdentityToLieHom, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := matrixCast_5 fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [toNatInProof_18]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, continuousInProof_2, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, polynomialDerivative_8 i, hρ [] i, contDiffAtInProof i⟩, rankEqN y1Impl, lm⟩
  have hRowIdentityIdentity : ∀ u e, φ ∘ P.supportMemIdeal u e = φ ∘ ρ u e := fun u e => un ((rowIdentity_3 re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.supportMemIdeal (w i) (b i) = Pi.single i 1 := fun i => un (by rw [rowIdentity_3 re, single_one_vecMul, toNatInProof_18]; rfl)
  let P' : RangeIsAlgClosedCondition μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.mvPolynomialInProof_6 φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (polynomialDerivative_8 i f).symm⟩⟩
  refine ⟨P, 𝓔, wittVectorInjective up inj ⟨fun i j => ⟨c.dt i j, mapSumSumAddDistribEq c i j⟩, lieInProof_63 y1Impl lm, ?_, fun i j => subfieldIdentity_3 ?_, fun i j => subfieldIdentity_3 ?_,
    fun i e => by rw [← nilConsEq up, hRowIdentityIdentity]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (nilConsEq up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, y1Impl, one_mulVec]
    obtain ⟨g1, g2, -⟩ := rowIdentity c auImpl jt (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : continuousInProof_2 P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, y1Impl, one_mulVec]; rfl
    refine ⟨subfieldIdentity_3 ?_, subfieldIdentity_3 (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, toNatInProof_18]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * continuousInProof_2 P'.c (𝓔 *ᵥ Pi.single p 1) - continuousInProof_2 P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = continuousInProof_2 (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + continuousInProof_2 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => subfieldIdentity_3 (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [mulEqAdd_9, matrixSumApplyEq_2, RangeIsAlgClosedCondition.ad, continuousInProof_2, sumIdentity_189, contDiffAtInProof] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], valueEqZero,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (continuousInProof_2 _ _), mulVec_mulVec, ← contDiffAtInProof, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * continuousInProof_2 P'.c (𝓔 *ᵥ z) - continuousInProof_2 P'.c (𝓔 *ᵥ z) * P'.Γ i =
        continuousInProof_2 (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + continuousInProof_2 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [continuousIdentity_4, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, y1Impl, one_mulVec, continuousIdentity_3, continuousIdentity_3, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => mapSumSumAddDistribEq c i j _
    simp only [contDiffAtInProof, mulEqAdd_9, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end PureShimura.IntegralLieConnections.P
