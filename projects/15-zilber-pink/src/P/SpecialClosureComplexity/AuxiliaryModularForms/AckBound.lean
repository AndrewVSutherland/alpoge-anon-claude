import P.SpecialClosureComplexity.AdicGaloisRepresentations.LieMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module Filter Topology PureShimura.AdelicGaloisAction
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open E (snocLast DualCondition subringInProof_13 canonicalHeights_3 subfieldInProof_2)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : LieLattice n} {S : EvenAevalIdentityValuationData}
abbrev ackBound_6 (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* intermediateFieldInProof_12 l := algebraMap ℚ_[l] (intermediateFieldInProof_12 l)
omit [Fact l.Prime] in
theorem aevalIffIdentity (α : PrimrecConstCondition m n ℚ) (β : PrimrecConstCondition n r ℚ) (y : MatrixMvPolynomialCondition r ℝ) : aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem aevalIffEqArithmeticAction_4 (γ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 (SubgroupZModCondition.isAlgebraicIff γ.1) y = arithmeticAction γ y := congrArg (· *ᵥ y) (E.ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ)
omit [Fact l.Prime] in
theorem lieInProof_21 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : FlipCondition n K} (h : Lie.IsUnitCondition L g) : Lie.IsUnitCondition L (g.map f) :=
  ⟨h.1.map f.mapMatrix, mapMatrixInProof_3 f h.2⟩
omit [Fact l.Prime] in
theorem mulEqLie {K : Type} [Field K] {g : FlipCondition n K} (h : Lie.IsUnitCondition L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.IsUnitCondition L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), MvPolynomialIsHomogeneousCondition.fderivIdentity h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem mulLeMin {D₀ D : Dt} {ι N N' X X'} (h : PrimeMatrixCondition D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : PrimeMatrixCondition D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : Dt} {U₀ 𝔱 : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {k : snocLast} {p E : ℕ} {v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p} {w : ℕ → memPts D.n} {W : FlipCondition D.n ℚ_[l]}
  {ε : FlipCondition D.n (intermediateFieldInProof_12 l)}
omit [Fact l.Prime] in
theorem expSym_38 (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (C : D.BaseBaseIsAlgebraicYData) {γ : memPts D.n} (h : γ ∈ D.subMembership 3) (z : FlipCondition D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : expSym N (γ.1 * z) (z * γ.1) :=
  tendstoGtAtTop_2 D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => expSym_3⟩) z q N p
theorem adjugateMatrix_6 (h : ∀ j, w j ∈ D.subMembership 3 ∧ expSym (l ^ j) (w j).1 (w (j + 1)).1) (t : ExpCondition_3 (fun j => (w j).1) W) : adjugateMatrix D.L W := by
  obtain ⟨W', t'⟩ := existsExpCondition (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := expSym_5 (expSym_5 (expSym_3 (A := (w j)⁻¹.1)) (h j).2) (expSym_3 (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact isSymmInProof this
  exact adjugateMatrix_2 (t.mvPolynomialIsHomogeneous_2 fun j a => (((canonicalHeights D 3).1 _).1 (h j).1).1.1 a ▸ expSym_3)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ expSym_3).trans oneIdentity_30) t.valuationLePow t'.valuationLePow
theorem expConditionGt (h : SubringGenEvalCanData S U₀ y k v E x w 𝔱 W) : ExpCondition_3 (fun j => (w j).1) W := h.lim.congr fun _ => mvPolynomialCast _
theorem adjugateMatrix_4 (h : SubringGenEvalCanData S U₀ y k v E x w 𝔱 W) : adjugateMatrix D.L W := adjugateMatrix_6 (fun j => ⟨(h.prodEqZero j).1, (h.prodEqZero j).2.1⟩) (expConditionGt h)
theorem fderivExpSym (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (h : SubringGenEvalCanData S U₀ y k v E x w 𝔱 W) : ProjectiveVarietiesCondition_3 D W :=
  fderivInProof_5 (expConditionGt h) fun z q j => expSym_38 tendstoGtAtTop_2 (S.C D) (h.prodEqZero j).1 z q _ (mvPolynomialPolynomial j)
omit [Fact l.Prime] in
theorem cutNBound (h : InvariantKernel.PlaceValuationIdentityCondition D) : IsStarProjectionCondition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.existsMvPolynomialIdeal.1
theorem nBound_2 {V : Set (MatrixMvPolynomialCondition D.n ℚ_[l])} {N : adjoinFiniteDimensional D.n (intermediateFieldInProof_12 l)} (h : ∀ a ∈ V, ε *ᵥ (ackBound_6 l ∘ a) ∈ N) : algebraMapMemV ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem ackBoundMembership {V : Set (MatrixMvPolynomialCondition D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (ackBound_6 l ∘ a) ∈ algebraMapMemV ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem ackBoundMemSubmodule (c : ε ∈ prodGt D.L (intermediateFieldInProof_12 l)) (e : D.cenImpl 𝔱 = 𝔱) (h : Lie.IsUnitCondition D.L W) {a} (m : a ∈ algebraMapMemV ε (W.mulVec '' (submoduleMatrixProjectiveVarieties '' (𝔱 : Set _)))) :
    (W.map (ackBound_6 l))⁻¹ *ᵥ a ∈ Submodule.span (intermediateFieldInProof_12 l) (subIffIdeal (intermediateFieldInProof_12 l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine nBound_2 ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := mulEqLie (lieInProof_21 (ackBound_6 l) h)
  rw [← e]
  refine yMemSubmodule_4 fun t' u' => ?_
  rw [← one_mulVec (subIffIdeal _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← MvPolynomialIsHomogeneousCondition.colIdentity a'.2, ← polynomialIdentity_9 c, mapMatrixIdentity, ← MvPolynomialIsHomogeneousCondition.colIdentity (lieInProof_21 (ackBound_6 l) h).2,
    show ackBound_6 l ∘ submoduleMatrixProjectiveVarieties t = _ from mapRatCastCoeffIdentityEq _ t, mvPolynomialIdentity_24, mvPolynomialIdentity_22, cenIff.1 (e.ge u) t' u', show subIffIdeal (intermediateFieldInProof_12 l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem existsInjectiveLoc (S : EvenAevalIdentityValuationData) : LatticeSubgroupExtCondition S := by
  intro w2Impl existsInjective measureValuationBound loc idemCen evalEqFderiv engelBound subringInProof_18 D₀ U₀ y k l _ ε selImpl cr mt aevalEqZero ikImpl pr lieSub_15 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, minimalInProof_3, a, ⟨a0, a1⟩, st, le, nz, analyticAtInProof, l1, constantCoeffEqAdd, ht, valuationBound⟩ := existsInjective D₀ U₀ y k l ε selImpl cr mt aevalEqZero ikImpl pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := mvPolynomialIff_2.2 pr.2.1
  have kw := (adjugateMatrix_4 st).1
  obtain ⟨h, lieInProof_140, hl⟩ := measureValuationBound _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 minimalInProof_3 (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (vEqLinearMap c pr.1 pr.2.2 nz
    (analyticAtInProof.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (analyticAtInProof a0) constantCoeffEqAdd (fun e => nz (le_bot_iff.1 (analyticAtInProof.trans_eq e)))
    (minpolySeparable_6 st.pt.2.2.1 st.pt.2.2.2 (lieInProof_21 (ackBound_6 l) kw) (ackBoundMemSubmodule c st.pt.2.2.2 kw a1)) valuationBound
  refine ⟨minimalInProof_3, a, h, lieInProof_140, analyticAtInProof, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, powerSeriesCardLe, oneLtLog, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε minimalInProof_3 a h lieInProof_140 pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ analyticAtInProof) (le ▸ analyticAtInProof.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨smImpl, ⟨X₀, toAffinePoint⟩, pl, -⟩ := powerSeriesCardLe.toAffinePoint
  have sl : Top.CastAddCondition D₀ := let ⟨_, E, p, a, _⟩ := selImpl; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := w2Impl D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 smImpl le_rfl (mulLeMin toAffinePoint (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, t3Impl, univPiFinset, -⟩ := powerSeriesCardLe.subringCoefficientNormMap
  obtain ⟨c₁, hz⟩ := subringInProof_18 D l M ε' smImpl prodEqMul maxLeMaxRightMap modelInProof pl Z w₀ _ _ _ em (idemCen D l M ε' smImpl prodEqMul maxLeMaxRightMap modelInProof pl (.inr ⟨D₀, ι, X₀, sl, toAffinePoint⟩) oneLtLog)
    (t1 Z (.inr t2)).1 t3Impl univPiFinset
  obtain ⟨c₂, he⟩ := engelBound D₀ D ι sl cr
  obtain ⟨k₂, k1Impl, k2Impl, hc⟩ := evalEqFderiv D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M powerSeriesCardLe m1 prodEqMul maxLeMaxRightMap modelInProof
  have isIntegralZMod := valuationLeOne_6 st.pt.1 k1Impl k2Impl.2.1
  have ixImpl := valuationLeOne_6 st.pt.2.1 k1Impl k2Impl.2.1
  obtain ⟨η, hy⟩ := existsNeIffBase isIntegralZMod
  obtain ⟨η', hx⟩ := existsNeIffBase ixImpl
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, natDegreeBound, finrankEqProd, differentiableOnIdentity, inlInProof_17, bbImpl, comapIffValuation⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have x2Impl : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, isHomogeneousIdentity, subringInProof_8, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv natDegreeBound (by
      rintro b (rfl | rfl)
      exacts [subalgebraArithmeticAction (st.prodEqZero _).1 ixImpl (normLeHeight hx xl.1.2), ⟨isIntegralZMod, normLeHeight hy xl.1.1⟩]) k2Impl xl.2
    (Nat.Coprime.mul_left (st.existsMvPolynomialIdeal.2.2.2.2.coprime_mul_right_right).symm (st.existsMvPolynomialIdeal.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.prodEqZero j).2.2 finrankEqProd differentiableOnIdentity (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) inlInProof_17)
  have := hz _ w' f B (gen M prodEqMul maxLeMaxRightMap α₀ u₀) isHomogeneousIdentity subringInProof_8 fun s α u b finrankEqProd => by
    obtain ⟨γ, g, β, m, e⟩ := comapIffValuation s α u b finrankEqProd
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← aevalIffIdentity, ← Matrix.mul_assoc, e, aevalIffIdentity, aevalIffEqArithmeticAction_4, isHomogeneousIdentity.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y isIntegralZMod.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have y1Impl : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine bbImpl.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) y1Impl)
  rw [pow_succ]
  nlinarith
end PureShimura.E7
