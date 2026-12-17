import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FromBlocksFromBlocksMultiply
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.Subgroup
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.LeftMulMatrixNoncommRing
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.MatrixMulTraceMulCycle

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix SiegelModularVarieties TraceFormEmbeddings NormedSpace
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 subgroupRingAut Pair DenMatrixCondition)
open InvariantKernel (traceLeMul TrdegOverCondition instValuationSubringMax submonoidInProof_4 submonoidEnd_2 rangeInclusion)
open InvariantKernel.A
variable {D : Dt} {m g g' X Y : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a e' : FlipCondition m ℚ} {z A : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {h : FlipCondition D.n ℝ} {x y v : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {i : Fin 2} {l α : FlipCondition D.n ℚ}
theorem matrixIdentity_125 {n : ℕ} (b c : FlipCondition n ℚ) : matrixInProof_6 (b * c) = matrixInProof_6 b * matrixInProof_6 c := map_mul matrixInProof_82 b c
theorem matrixEqTrace_10 (b : FlipCondition m ℚ) : (matrixInProof_6 b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem castAddInProof_2.r {b b' : FlipCondition m ℚ} (j : castAddInProof_2 ψ b b') : castAddInProof_2 (matrixInProof_6 ψ) (matrixInProof_6 b) (matrixInProof_6 b') := (matrixIdentity_125 bᵀ ψ).symm.trans ((congrArg matrixInProof_6 j).trans (matrixIdentity_125 _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem commuteElimCard_2 (f : aevalIff_2 (t i) v = v) : Commute (elimCard_3 ρ v) (matrixInProof_6 (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (matrixInProof_6 (e i)) ∘ₗ continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_6 (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (matrixInProof_6 (e i)) ∘ₗ continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_6 (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = isAdicCompleteIdeal (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [isAdicCompleteIdeal, c]
      have := congrArg matrixInProof_6 (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [matrixIdentity_125, matrixIdentity_125, matrixEqElimCard, ← matrixIdentity_337, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, matrixIdentity_81 (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show matrixInProof_82 (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem matrixElimCard (v) : castAddInProof_2 (matrixInProof_6 ψ) (elimCard_3 ρ v) (-elimCard_3 ρ v) := (diagonalEqZero_2 p v).trans (mul_neg _ _).symm
theorem matrixInProof_424 (v) : castAddInProof_2 (matrixInProof_6 ψ) (Jy ρ z v) (-Jy ρ z v) := by
  rw [castAddInProof_2, Jy, transpose_add, transpose_smul, add_mul, smul_mul_assoc, diagonalEqZero_2 p, addIff_9.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem mulIdentity_630 {x'} (u : A * Jy ρ z x = Jy ρ z x' * A) : A * wyImpl ρ z x = wyImpl ρ z x' * A := by
  have : A * (Real.pi / 2) • Jy ρ z x = (Real.pi / 2) • Jy ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem mulEqRank (u : subringInProof_7 ρ ψ a h (e i) e') : e' * e' = e' ∧ castAddInProof_2 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨i1Impl, i2Impl, -⟩ := mulEqDet p u
  obtain ⟨-, -, -, b1Impl, b2Impl, b3Impl, -⟩ := p.inv i
  have k : matrixInProof_6 e' = cjImpl i1Impl (matrixInProof_6 (e i)) := by rw [← mul_one (matrixInProof_6 e'), ← i2Impl, ← mul_assoc, w]; rfl
  have j : castAddInProof_2 (matrixInProof_6 ψ) A A⁻¹ := by rw [castAddInProof_2, ← mul_one (_ * _), ← i2Impl, ← mul_assoc, u.1]
  have j' : castAddInProof_2 (matrixInProof_6 ψ) A⁻¹ A := by rw [castAddInProof_2, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, i2Impl, transpose_one, one_mul]
  have d : e' * e' = e' := injectiveMatrix_7 ((matrixIdentity_125 _ _).trans (by rw [k, ← map_mul, ← matrixIdentity_125, b1Impl, ← k]; rfl))
  have c : matrixInProof_6 a = cjImpl i1Impl (matrixInProof_6 a) := show matrixInProof_6 a = A * matrixInProof_6 a * A⁻¹ by rw [u.2.1, mul_assoc, i2Impl, mul_one]
  refine ⟨d, injectiveMatrix_7 ((matrixIdentity_125 _ _).trans (.trans ?_ (matrixIdentity_125 _ _).symm)), injectiveMatrix_7 ((matrixIdentity_125 _ _).trans (.trans ?_ (matrixIdentity_125 _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (castAddInProof_2.r b2Impl)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => castAddInProof_2 (matrixInProof_6 ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← matrixIdentity_125, b3Impl, matrixIdentity_125]
  · rw [← traceEqRank d, ← traceEqRank b1Impl, ← matrixEqTrace_10, ← matrixEqTrace_10, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [i1Impl, one_mul])
omit p in
theorem bkImpl (hh : h ∈ subgroupInProof_4 D) (c : matrixInProof_6 l * h = h * matrixInProof_6 (t i)) (f : aevalIff_2 l v = v) : ∃ w, h *ᵥ w = v ∧ aevalIff_2 (t i) w = w :=
  have I := mulNonsingInvAddBound (connectedComponentInSubsetIsClosed hh)
  ⟨_, I.symm.submatrixIdentity v, by rw [← I.submatrixIdentity (aevalIff_2 _ _), aevalIff_2, mulVec_mulVec _ h]; exact congrArg _ (by rw [← matrixInProof_6, ← c, ← mulVec_mulVec, I.symm.submatrixIdentity]; exact f)⟩
theorem singleEqMul_5 (hh : h ∈ subgroupInProof_4 D) (c : matrixInProof_6 l * h = h * matrixInProof_6 (t i)) (u : subringInProof_7 ρ ψ a h (e i) e') (f : aevalIff_2 l v = v) : Commute (elimCard_3 ρ v) (matrixInProof_6 e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := bkImpl hh c f
  exact (IsUnit.of_mul_eq_one _ (mulEqDet p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (commuteElimCard_2 p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure subringInProof : Prop where
  id : e' * e' = e' ∧ castAddInProof_2 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  mvPolynomialNeAeval : ∀ v, aevalIff_2 l v = v → Commute (elimCard_3 ρ v) (matrixInProof_6 e')
  ne : (subgroupRingAut D (matrixInProof_6 l)).Nonempty
  mv : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), (∃ h ∈ subgroupInProof_4 D, h *ᵥ y = x ∧ subringInProof_7 ρ ψ a h (e i) e') ∧ Jy ρ z x ^ 2 * matrixInProof_6 e' = -matrixInProof_6 e' ∧
    Commute (matrixInProof_6 e') (Jy ρ z x) ∧ matrixInProof_6 ψ * wyImpl ρ z x * matrixInProof_6 e' = matrixInProof_6 ψ * Jy ρ z x * matrixInProof_6 e' ∧
    ∀ v ∈ D.pp x, aevalIff_2 l v = v → (elimCard_3 ρ v ^ 2 * matrixInProof_6 e').trace = q * instValuationSubringMax D x v
variable (R : subsemiringMvPolynomial ρ ψ a z y t e X q)
include R
theorem psImpl (hx : x ∈ D.X) : (matrixInProof_6 ψ * wyImpl ρ z x).PosDef := vIdentityLiftExp R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem aMembership (hx : x ∈ D.X) : castAddInProof_2 (matrixInProof_6 ψ * wyImpl ρ z x) (matrixInProof_6 a) (-matrixInProof_6 a) := by
  rw [castAddInProof_2, ← mul_assoc, matrixIdentity_128 R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (commuteInProof_3 R.pair.1 (.refl _) (commuteElimCard R.pair.1 x).symm).eq]
theorem mvPolynomialInProof_3 (n : submonoidInProof_4 D Y α) (c : l * α = α * t i) (r : AutomorphicForms.StarCastGtCondition D (matrixInProof_6 l)) (u : subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e') : subringInProof ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (matrixIdentity_125 _ _).symm.trans ((congrArg matrixInProof_6 c).trans (matrixIdentity_125 _ _))
  have cm := fun v => singleEqMul_5 (v := v) p n.2.1 c u
  have x0 : matrixInProof_6 α *ᵥ y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨(connectedComponentInSubsetIsClosed n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨mulEqRank p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := vIdentity_3 x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have singleIdentity : Commute (matrixInProof_6 e') (matrixInProof_6 a) := (matrixIdentity_125 _ _).symm.trans ((congrArg matrixInProof_6 (mulEqRank p u).2.2.1.symm).trans (matrixIdentity_125 _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := liftIdentity_2 (liftExp p v) u
  have w' : matrixInProof_6 e' * (exp (elimCard_3 ρ v) * A) = exp (elimCard_3 ρ v) * A * matrixInProof_6 (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : matrixInProof_6 l * (exp (ad D.L ℝ v) * matrixInProof_6 α) = exp (ad D.L ℝ v) * matrixInProof_6 α * matrixInProof_6 (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (matrixInProof_6 l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := mulMemSubgroup (expMemSubgroup v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (elimCard_3 ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * matrixInProof_6 α = h at u' c' hh hx
  obtain ⟨i1Impl, i2Impl, -⟩ := mulEqDet p u'
  have two : Jy ρ z (h *ᵥ y) ^ 2 * matrixInProof_6 e' = -matrixInProof_6 e' := (IsUnit.of_mul_eq_one _ i2Impl).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (mulIdentity_211 p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, commuteInProof_7 p singleIdentity (cm _ hx.2).symm, ?_, fun v idealSpan f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (wyImpl ρ z _ * ·) (LT.A.AddSubmonoidSubmoduleCarrier.expEqE ((mul_assoc _ _ _).symm.trans (sq (Jy ρ z _) ▸ two))),
      ← mul_assoc (wyImpl ρ z _), L.expEqOne_2, one_mul]
  obtain ⟨v, rfl, f'⟩ := bkImpl hh c' f
  have I := mulNonsingInvAddBound (connectedComponentInSubsetIsClosed hh)
  obtain ⟨s, b⟩ := idealSpan
  rw [show instValuationSubringMax D _ _ = instValuationSubringMax D y v from I.instValuationSubringMax y v, ← R.totalDegreeEqTrace.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.submatrixIdentity v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.submatrixIdentity]⟩ f', ← mul_one (_ * matrixInProof_6 e'), ← i2Impl,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, i1Impl, one_mul]
theorem zMemSubmodule : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = matrixInProof_6 a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (matrixInProof_6 a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (matrixInProof_6 a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-matrixInProof_6 a) ^ k := (isUnitMatrix_6 p).mul_left_cancel (by
    rw [← addIff_9.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, castAddInProof_2.pow ((matrixIdentity_128 p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = matrixInProof_6 a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem traceLePow (V : subringInProof ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : castAddInProof_2 (matrixInProof_6 ψ) (matrixInProof_6 a) (-matrixInProof_6 a) := (matrixIdentity_128 p).trans (mul_neg _ _).symm
  have w := commuteInProof_3 p (.refl _) (commuteElimCard p x).symm
  obtain ⟨P, P', o, Q⟩ := mulIdentity_312 (psImpl R hx.1)
  have logLeSubmodule : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : castAddInProof_2 (Pᵀ * P) (matrixInProof_6 a) (-matrixInProof_6 a) := Q ▸ aMembership R hx.1
  have b1Impl := absLeOfSqLeSqSingleLeSum o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← matrixIdentity_125, matrixEqTrace_10]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have b2Impl : ∀ k, Bd (X + 2) (k * (1 + m)) (cjImpl (mul_eq_one_comm.1 o) (matrixInProof_6 a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul logLeSubmodule b1Impl
  have := (zMemRange (psImpl R hx.1) (psImpl R hx.1) (w.pow_left k).eq (j.pow k) ((matrixIdentity_125 _ _).symm.trans (congrArg matrixInProof_6 V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((traceLePow_3 o (j'.pow k) logLeSubmodule (b2Impl k)).trans (idealBound logLeSubmodule (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [matrixIdentity_81 a, matrixIdentity_81 e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← matrixIdentity_81, matrixEqTrace_10] at this
  exact_mod_cast this

end PureShimura.FixedLocusForms.hMap_24
