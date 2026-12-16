import P.PureShimuraVarieties.RootsAndWeights.StarOneStar

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ}
  {z : FlipCondition m ℝ} {n : valuationSubringArithmeticAction → ℤ} {K : SchemeBranchSmoothCurveIntegralData E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : valuationSubringArithmeticAction → PrimrecConstCondition ι} {c : FlipCondition m ℂ}

theorem subIdentity_294 (U : Finset ι) : inlGtInr Uᶜ = 1 - inlGtInr U := by
  rw [inlGtInr, inlGtInr, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem rankEqCard_2 (U : Finset ι) : (inlGtInr U).rank = U.card := by
  classical
  rw [inlGtInr, rank_diagonal]; simp
theorem rankIdentity_19 (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι) : (mvPolynomialIdentity_20 σ Y).rank = Y.rank := rankIdentity_3 σ.toRingHom Y
theorem matrixEqCard (k : submoduleSubmonoidEnd J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : PrimrecConstCondition ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : FlipCondition D.n ℝ}
    {A : FlipCondition m ℝ} (b : ∀ x, ρ (matrixInProof_8 t *ᵥ x) * (G * fderivEqAdd U * G') = G * fderivEqAdd U * G' * ρ x) (r : subringInProof_35 β (G * inlGtInr U * G') e)
    (o : g * matrixInProof_6 t = matrixInProof_6 t * g ∧ IsUnit A ∧ A * matrixInProof_6 a = matrixInProof_6 a * A ∧ ∀ j, A * matrixInProof_6 (ϱ j) = (∑ l, g l j • matrixInProof_6 (ϱ l)) * A) :
    ∃ X X', Q β X (matrixInProof_12 A) ∧ Q β X' (matrixInProof_12 A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * mvPolynomialIdentity_20 σ (G * inlGtInr U * G') = mvPolynomialIdentity_20 σ (G * inlGtInr V * G') * X σ ∧ mvPolynomialIdentity_20 σ (G * inlGtInr U * G') * X' σ = X' σ * mvPolynomialIdentity_20 σ (G * inlGtInr V * G') := by
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg matrixInProof_12 (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 powBoundInProof))
  replace oneMemPow := congrArg matrixInProof_12 oneMemPow
  replace oneBound := congrArg matrixInProof_12 oneBound
  simp only [map_mul, map_one, matrixIdentity_55] at u oneMemPow oneBound
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, matrixInProof_12 A * matrixZModIdentity ϱ x = matrixZModIdentity ϱ (matrixInProof_12 g *ᵥ x) * matrixInProof_12 A := fun x => by
    have := fun j => congrArg matrixInProof_12 (mulBoundInProof_4 j)
    simp only [map_mul, matrixIdentity_55, elimGt_2 fun l => g l _] at this
    simp only [matrixZModIdentity, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize matrixInProof_12 A⁻¹ = B', matrixInProof_12 A = B at u u' v oneBound
  obtain ⟨X, q⟩ := k.isAdicCompleteIdeal oneBound
  obtain ⟨X', q'⟩ := k.isAdicCompleteIdeal (c := B') (by linear_combination (norm := noncomm_ring) u * matrixInProof_8 a * B' - B' * matrixInProof_8 a * u' - B' * oneBound * B')
  have w : G * fderivEqAdd U * G' = 1 - (G * inlGtInr U * G' + G * inlGtInr U * G') := by 
    rw [mvPolynomialEqDiagonal, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, mvPolynomialIdentity_20 σ (G * inlGtInr U * G') * mvPolynomialIdentity_20 σ (G * inlGtInr U * G') = mvPolynomialIdentity_20 σ (G * inlGtInr U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, mulIdentity_484]
  have ofRealIdentity_5 : Q β (fun σ => mvPolynomialIdentity_20 σ (G * inlGtInr U * G')) (matrixInProof_8 e) := Q.totalDegreeEqAeval r
  have cardLeIntermediateField := Q.ackMembership.intermediateFieldGt (ofRealIdentity_5.add ofRealIdentity_5)
  have t2 := k.f.ext (cardLeIntermediateField.mul cardLeIntermediateField) .ackMembership fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have matrixAddBoundGt := fun x => k.f.ext ((k.matrixInProof_4 (matrixInProof_8 t *ᵥ x)).mul cardLeIntermediateField) (cardLeIntermediateField.mul (k.matrixInProof_4 x)) fun σ => by
    have := congrArg (mvPolynomialIdentity_20 σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← matrixIdentity_169] at this
  generalize 1 - (matrixInProof_8 e + matrixInProof_8 e) = T at cardLeIntermediateField t2 matrixAddBoundGt
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .ackMembership u σ
  obtain ⟨l, hl⟩ := k.subringInProof_42 (((cardLeIntermediateField.mul q').mul cardLeIntermediateField).mul q) (fun x => by
    have := matrixAddBoundGt (matrixInProof_12 g *ᵥ x)
    rw [mulVec_mulVec, ← oneMemPow, ← mulVec_mulVec] at this
    have s : B' * matrixZModIdentity ϱ (matrixInProof_12 g *ᵥ matrixInProof_8 t *ᵥ x) = matrixZModIdentity ϱ (matrixInProof_8 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * matrixZModIdentity ϱ (matrixInProof_8 t *ᵥ x) * B' - B' * matrixZModIdentity ϱ (matrixInProof_12 g *ᵥ matrixInProof_8 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * matrixZModIdentity ϱ (matrixInProof_8 t *ᵥ x) = matrixZModIdentity ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * matrixAddBoundGt x * T + t2 * matrixZModIdentity ϱ x * T - T * matrixZModIdentity ϱ (matrixInProof_8 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : mvPolynomialIdentity_20 σ (G * inlGtInr Uᶜ * G') = 1 - mvPolynomialIdentity_20 σ (G * inlGtInr U * G') := by rw [subIdentity_294, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (mvPolynomialIdentity_20 σ (G * inlGtInr V * G')).trace = V.card := fun V => by
    rw [traceIdentity_21, trace_mul_cycle, i', one_mul]; simp [inlGtInr]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : SubfieldSubringCondition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr A0Impl A1 tendstoGtAtTop r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := subfieldInProof_5 M
  have cm := M.algebraMapEqSingle.1.mem.2.1
  have := cm.1
  have := notIsEmptyIffMem M.algebraMapEqSingle.1
  have i := o.inv.1
  have instLogDetMax : ∀ {Y Y' : PrimrecConstCondition ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace tendstoGtAtTop : subringInProof_35 β (1 * inlGtInr (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : subringInProof_35 β (G * inlGtInr (U 1) * G') (e 1) := by
    rw [subringInProof_35, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => mvPolynomialIdentity_20 σ (1 * inlGtInr (U 0) * 1)) (matrixInProof_8 (e 0)) := Q.totalDegreeEqAeval tendstoGtAtTop
  have q1Impl : Q β (fun σ => mvPolynomialIdentity_20 σ (G * inlGtInr (U 1) * G')) (matrixInProof_8 (e 1)) := Q.totalDegreeEqAeval r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (mvPolynomialIdentity_20 σ (1 * inlGtInr (U 0) * 1)).rank ≤ (mvPolynomialIdentity_20 σ (G * inlGtInr V₁ * G') * mvPolynomialIdentity_20 σ (1 * inlGtInr V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, rankIdentity_19, rankIdentity_19, one_mul, one_mul, mul_one, mul_one, rankEqCard_2, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (instLogDetMax i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have aevalIff_2 : ∀ c : FlipCondition m ℚ, c.rank = (matrixInProof_8 c).rank := fun c => (rankIdentity_3 (Rat.castHom ℂ) c).symm
  have rr : ∀ c : FlipCondition m ℝ, c.rank = (matrixInProof_12 c).rank := fun c => (rankIdentity_3 ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (matrixInProof_12 p))⟩ := k.f.existsMatrixOfReal_2 (X := fun σ => (if valuationSubringInProof E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show valuationSubringInProof E σ (.refl ℂ) ↔ valuationSubringInProof E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show valuationSubringInProof E (grpOver σ) (.refl ℂ) ↔ valuationSubringInProof E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show grpOver σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], starIdentity_14, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.starRingEndEqPadicAlgCl k.pr k.matrixInProof_10 qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, algebraMapIdentity_4 (p := f) (hf.trans (congrArg (f.aeval ·) (matrixIdentity_55 a).symm)), fun d => ?_, injectiveMatrix_5 ((map_mul matrixInProof_12 _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [aevalIff_2, k.f.uNeFinrank q0, k.f.uNeFinrank q1Impl, rankIdentity_19, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (instLogDetMax i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (instLogDetMax i).1, rankEqCard_2, cr.1]
  · rw [aevalIff_2, aevalIff_2, ofRealIdentity_7, k.f.uNeFinrank q0, k.f.uNeFinrank (q1Impl.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.mvPolynomialEqCoeff_3 k.al.1 k.pr k.matrixInProof_10).2
  · simpa [valuationSubringInProof] using k.f.inj qp .aevalIff (d ▸ map_zero matrixInProof_12) (.refl ℂ)
  obtain ⟨xNeZeroIsHomogeneousXNotMem, hMulOneOneMul, a0, -, b0Impl⟩ := matrixEqCard k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact A0Impl x) tendstoGtAtTop (b 0).2
  obtain ⟨injectiveNeSubmatrix, hRankMulEqRightOfDetNeZero, -, a1, b1Impl⟩ := matrixEqCard k i (fun x => by
    have : G' * (ρ (matrixInProof_8 (t 1) *ᵥ x) * G) * fderivEqAdd (U 1) = fderivEqAdd (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (matrixInProof_8 (t 1) *ᵥ x) * G * fderivEqAdd (U 1) * G' +
      G * fderivEqAdd (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.evalEqFderiv (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.evalEqFderiv starRingAut
  simp only [rr, map_mul, matrixIdentity_55]
  rw [k.f.uNeFinrank (q0.mul qp), k.f.uNeFinrank ((((q1Impl.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if valuationSubringInProof E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨y0Impl, V₀, v0, finsuppStrictBound, -⟩ := b0Impl (K.s t)
      obtain ⟨y1Impl, V₁, v1, -, w1Impl⟩ := b1Impl (K.s t)
      rw [one_smul, mul_one (mvPolynomialIdentity_20 _ _), mul_one (_ * mvPolynomialIdentity_20 _ _), w1Impl, mul_assoc _ (xNeZeroIsHomogeneousXNotMem _), finsuppStrictBound, ← mul_assoc _ _ (xNeZeroIsHomogeneousXNotMem _),
        rank_mul_eq_left_of_det_ne_zero _ _ (instLogDetMax y0Impl).2, mul_assoc (hRankMulEqRightOfDetNeZero _), rank_mul_eq_right_of_det_ne_zero _ _ (instLogDetMax y1Impl).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.starIdentity cm).imp (fun y => SchemeBranchSmoothCurveIntegralData.submoduleEqM fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (SchemeBranchSmoothCurveIntegralData.submoduleEqM fun x v => (y x v).trans (u₁ x v)))
end PureShimura.MinusculeWeights.S
