import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SinCommute
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.TraceFormEmbeddings
open Matrix Finset NormedSpace Filter Topology
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition SecNilIsNilpotentSecData PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition AevalIffSubgroupCondition)
open InvariantKernel.A
variable {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A B : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {g h : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ}
open InvariantKernel (MemPtsSubMembershipCondition SubsemiringDepMatrixCondition)
open FixedLocusForms.Bc
variable {X : ℕ} {q : ℚ}

theorem matrixIdentity_153 {c : FlipCondition m ℚ} {N : ℕ} : DenMatrixCondition N c ↔ ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ k • matrixInProof_6 c ∈ matrixInProof_65.range :=
  denIffCastRingHom.trans (exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => by
    choose f hf using fun i j => Subring.mem_bot.1 (h i j)
    exact ⟨of f, Matrix.ext fun i j => by simpa [matrixInProof_65, matrixInProof_6] using congrArg ((↑) : ℚ → ℝ) (hf i j)⟩,
  fun ⟨f, h⟩ i j => Subring.mem_bot.2 ⟨f i j, Rat.cast_injective (α := ℝ) (by simpa [matrixInProof_65, matrixInProof_6] using congrFun₂ h i j)⟩⟩)
theorem matrixEqIdealIdentity (A : FlipCondition m ℤ) : matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A) = matrixInProof_65 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrixIdentity_503 {n : ℕ} (γ : FlipCondition n ℤ) (v : MatrixMvPolynomialCondition n ℤ) : isAdicCompleteIdeal (zeroLocusGt (γ *ᵥ v)) = matrixInProof_65 γ *ᵥ isAdicCompleteIdeal (zeroLocusGt v) := funext fun i => by
  simp [isAdicCompleteIdeal, zeroLocusGt, matrixInProof_65, mulVec, dotProduct]
theorem matrixIdentity_337 {n : ℕ} (α : FlipCondition n ℚ) (v : MatrixMvPolynomialCondition n ℚ) : matrixInProof_6 α *ᵥ isAdicCompleteIdeal v = isAdicCompleteIdeal (α *ᵥ v) := funext fun i => by simp [isAdicCompleteIdeal, matrixInProof_6, mulVec, dotProduct]
variable (ρ a) in
def subgroupInProof_3 (d : ℕ) : Set (FlipCondition m ℝ) := {1, matrixInProof_6 a} ∪ Set.range fun v : MatrixMvPolynomialCondition D.n ℤ => d • elimCard_3 ρ (isAdicCompleteIdeal (zeroLocusGt v))
theorem submoduleEqAdd_3 {d k r : ℕ} (u : Lift ρ ψ a g A) (i : B * A = 1) (k1Impl : k = 1 ∨ r = 1)
    (h : ∀ v, ∃ v', k • g *ᵥ isAdicCompleteIdeal (zeroLocusGt v) = isAdicCompleteIdeal (zeroLocusGt v) + r • isAdicCompleteIdeal (zeroLocusGt v')) {j : ℕ} : ∀ x ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ j,
    ∃ y ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ j, k ^ j • (A * x * B) = x + r • y := fun x => finrankEqSubmodule (cjImpl i) k r (by
  have i' := mul_eq_one_comm.1 i
  have f : ∀ x ∈ subgroupInProof_3 ρ a d, A * x = x * A → ∃ y ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d), k • (A * x * B) = x + r • y := fun x m c =>
    ⟨((k : ℤ) - 1) • x, Submodule.smul_mem _ _ (Submodule.subset_span m), by
      rw [c, mul_assoc, i', mul_one]
      rcases k1Impl with rfl | rfl <;> module⟩
  rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
  exacts [f _ (.inl (.inl rfl)) (by simp), f _ (.inl (.inr rfl)) u.2.1, let ⟨v', e⟩ := h v
    ⟨_, Submodule.subset_span (.inr ⟨v', rfl⟩), show k • (A * (d • _) * B) = d • _ + r • d • _ by
      rw [mul_smul_comm, u.2.2, smul_mul_assoc, mul_assoc, i', mul_one, smul_comm, smul_comm r, ← smul_add, castInProof_3, castInProof_3, castInProof_3,
        ← map_nsmul _ k, e, map_add, map_nsmul]⟩]) k1Impl

theorem singleEqProdIdentity (R : subsemiringMvPolynomial ρ ψ a z y t e X q) (hx : x ∈ D.X) (v) : -(elimCard_3 ρ (L.matrixInProof_21 D.L x *ᵥ v) * elimCard_3 ρ v).trace ≤ X * instValuationSubringMax D x v := by
  have k : ∀ v, |(elimCard_3 ρ v ^ 2).trace| ≤ X * instValuationSubringMax D x v := fun v => by
    obtain ⟨u, -, h, -⟩ := vIdentity_3 hx R.cut.2.1
    have l := liftExp R.pair.1 u
    obtain ⟨i, j, -⟩ := mulEqDet R.pair.1 l
    have := R.totalDegreeEqTrace.2.2 (exp (ad D.L ℝ u) *ᵥ v)
    rwa [h, show instValuationSubringMax D _ _ = instValuationSubringMax D x v from (mulNonsingInvAddBound (connectedComponentInSubsetIsClosed (expMemSubgroup u))).instValuationSubringMax x v, ← mul_one (_ ^ 2), ← j, sq, ← mul_assoc, mul_assoc _ _ (exp _),
      ← l.2.2, ← mul_assoc, ← l.2.2, trace_mul_comm, ← mul_assoc, ← mul_assoc, i, one_mul, ← sq] at this
  have h := (L.yMemPts hx).1
  have n : instValuationSubringMax D x (L.matrixInProof_21 D.L x *ᵥ v) = instValuationSubringMax D x v := by
    simpa only [L.matrixEqY] using Is.instValuationSubringMax (a := D.y₀) (a' := D.y₀) (m := D.mem) (m' := D.mem) ⟨L.matrixEqOne_6 h, L.matrixInProof_71 h⟩ x v
  have k1Impl := (abs_le.1 (k (L.matrixInProof_21 D.L x *ᵥ v + v))).1
  have k2Impl := (abs_le.1 (k (L.matrixInProof_21 D.L x *ᵥ v - v))).2
  generalize L.matrixInProof_21 D.L x *ᵥ v = u at *
  simp only [instValuationSubringMax, castInProof_3, map_add, map_sub, sq, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub, trace_mul_comm (continuousLinearMapProj_2 ρ v) (continuousLinearMapProj_2 ρ u),
    mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at n k1Impl k2Impl ⊢
  rw [n] at k1Impl k2Impl
  linarith

theorem submoduleGtAct (fromBlocksEqZero : MemPtsSubMembershipCondition) (addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition) (n m : ℕ) : ∃ c : ℕ, ∀ (D : Dt) ρ ψ a z y t e X q, D.n ≤ n → subsemiringMvPolynomial (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ matrixInProof_6 ψ * wyImpl ρ z x = Pᵀ * P ∧ (∀ b ∈ subgroupInProof_3 ρ a d, b ∈ matrixInProof_65.range) ∧ submoduleInProof_6 (N := N) {b | Commute b (matrixInProof_6 a)}
      (Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, c3Impl, h3⟩ := And.intro (addBoundMinpolyIdentity_2 n) (And.intro (fromBlocksEqZero n) (uniformMordellCountSharpEqRoot m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * c3Impl, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, psImpl⟩ := R.pair
  have o : D.subsemiringDep D 1 := (p.inv 0).2.1 ▸ subsemiringDep_2 (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, polynomialMvPolynomial, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (matrixIdentity_153.2 ⟨1, one_pos, le_rfl, 1, by simp [matrixIdentity_81]⟩)
    ⟨R.cut.2.1, by simp [matrixIdentity_81]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x polynomialMvPolynomial
  obtain ⟨P, P', i, eQImpl⟩ := mulIdentity_312 (show (matrixInProof_6 ψ * wyImpl ρ z x).PosDef from vIdentityLiftExp p R.cut.2.1 psImpl hx)
  have i' := mul_eq_one_comm.1 i
  choose k mvPolynomialInProof k1Impl k2Impl using fun j => matrixIdentity_153.1 (R.den.1 j)
  have logLeSubmodule : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • matrixInProof_6 (ρ j) ∈ matrixInProof_65.range := ⟨∏ j, k j, prod_pos fun j _ => mvPolynomialInProof j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (k1Impl j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (k2Impl j) _⟩
  have int : ∀ b ∈ subgroupInProof_3 ρ a d, b ∈ matrixInProof_65.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := matrixIdentity_153.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [elimCard_3, smul_sum, smul_comm d, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, matrixInProof_6 a} ∪ Set.range fun j => d • elimCard_3 ρ (isAdicCompleteIdeal (zeroLocusGt (U.1ᵀ j)))
  have s1 : s ⊆ subgroupInProof_3 ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (matrixInProof_6 a)ᵀ * (Pᵀ * P) = Pᵀ * P * -matrixInProof_6 a := by
    rw [← eQImpl, ← mul_assoc, matrixIdentity_128 p, neg_mul, mul_neg, mul_assoc, mul_assoc, (commuteInProof_3 p (.refl _) (commuteElimCard p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (FlipCondition m ℝ)) = {b | Commute b (matrixInProof_6 a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (commuteElimCard p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← matrixIdentity_81, ← elimCardEqMatrix, ← one_mulVec (Pi.single j 1), ← map_one matrixInProof_65, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, castInProof_3, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (continuousLinearMapProj_2 ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • elimCard_3 ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (aMemAdjoin_2 p psImpl R.hcAnd u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (cjImpl i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (logLeSubmodule.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine absLeOfSqLeSqSingleLeSum i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [matrixInProof_6, trace, mul_apply] using this) two_pos.le
      refine absLeOfSqLeSqSingleLeSum (y := -(d • elimCard_3 ρ (L.matrixInProof_21 D.L x *ᵥ isAdicCompleteIdeal (zeroLocusGt (U.1ᵀ j))))) i (by
        simp only [← eQImpl, transpose_smul, smul_mul_assoc, ← mul_assoc, diagonalEqZero_2 p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, elimCardIdentity_2 p hx, mul_assoc]) (by positivity) ?_
      have b1Impl := (singleEqProdIdentity R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (valueNonneg_24 hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1Impl d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact idealBound logLeSubmodule (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans logLeSubmodule)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans logLeSubmodule)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (matrixInProof_6 a)ᵀ * bᵀ = bᵀ * (matrixInProof_6 a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have hUNotMemP : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (traceEqSum i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * matrixInProof_6 a = matrixInProof_6 a * y from hUNotMemP.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * matrixInProof_6 a - aQ * y - (matrixInProof_6 a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, eQImpl, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩

end PureShimura.FixedLocusForms.TraceFormEmbeddings
