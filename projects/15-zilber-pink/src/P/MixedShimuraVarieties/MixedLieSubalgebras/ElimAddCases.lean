import P.SiegelModularVarieties.EtaleCoordinates.NatAddCastAdd

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g r : ℕ}

theorem subringIdentityIdentity_9 (x y : idealMvPowerSeries_2 g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem dotProductMulVecVecMulTransposeEq_2 (B : subringInProof_9 g r ℝ) (m : Fin r → ℝ) (w : idealMvPowerSeries_2 g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem mulIdentity_616 (B V : subringInProof_9 g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ bkImpl B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [bkImpl, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProductMulVecVecMulTransposeEq_2, dotProductMulVecVecMulTransposeEq_2,
    subringIdentityIdentity_9 (V *ᵥ m)]
  ring

theorem matrixLogIdentity_4 (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    matrixLog (mulMembership 1 b c *ᵥ y) = matrixLog y - b *ᵥ ofRealIdentity_4 y ∧ ofRealIdentity_4 (mulMembership 1 b c *ᵥ y) = ofRealIdentity_4 y ∧ bbImpl (mulMembership 1 b c *ᵥ y) =
      bbImpl y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixLog y - c *ᵥ ofRealIdentity_4 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ ofRealIdentity_4 y := by
  have e0 : y ∘ e3Impl g r = Sum.elim (matrixLog y) (Sum.elim (bbImpl y) (-ofRealIdentity_4 y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (mulMembership 1 b c *ᵥ y) ∘ e3Impl g r = Sum.elim (matrixLog y - b *ᵥ ofRealIdentity_4 y) (Sum.elim (bbImpl y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixLog y -
      c *ᵥ ofRealIdentity_4 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ ofRealIdentity_4 y) (-ofRealIdentity_4 y)) := by
    rw [mulMembership, detEqFromCols, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem toREqOne : toR (1 : matrixSymplecticGroup g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mulMembershipIdentity_9 (h2 : TendstoFilterCondition) (h3 : MorGtIsSymmCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) (b : subringInProof_9 g r ℚ)
    (c : subalgebraInProof_3 r ℚ) (hc : c.IsSymm) (hb : ∀ p q : subringInProof_9 g r ℝ, (bkImpl p q).IsSymm) :
    linearIndependentEqInl (castToBlocks (mulMembership 1 b c) T) (mulMembership 1 b c *ᵥ y) = linearIndependentEqInl T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, toREqOne, Matrix.one_mul] at a3
  have equivPerm : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [addEqMul, mul_right_comm]
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := (h3 g r).2.1 (rankLeMinpoly T) hT.2 (morGt T + matrixInProof_4 b)
    (ssImpl T + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T)))
    (a2.add (IsSymm.map (A := matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := matrixLogIdentity_4 b c y
  have hJImpl : matrixInProof_4 (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [matrixInProof_4, J, one_apply, apply_ite]
  have q1Impl : submoduleMatrixProjectiveVarieties (matrixLog y - b *ᵥ ofRealIdentity_4 y) = submoduleMatrixProjectiveVarieties (matrixLog y) - matrixInProof_4 b *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y) := by
    rw [← matrixIdentity_769]; funext i; simp [submoduleMatrixProjectiveVarieties]
  have q3Impl : submoduleMatrixProjectiveVarieties (bbImpl y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ matrixLog y - c *ᵥ ofRealIdentity_4 y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ ofRealIdentity_4 y) =
      submoduleMatrixProjectiveVarieties (bbImpl y) - (matrixInProof_4 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ submoduleMatrixProjectiveVarieties (matrixLog y) - matrixInProof_4 c *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y) +
        (2 : ℝ)⁻¹ • (matrixInProof_4 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ matrixInProof_4 b *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y) := by
    rw [← hJImpl, show (matrixInProof_4 b)ᵀ = matrixInProof_4 bᵀ from rfl]
    simp only [← matrixIdentity_769]
    funext i; simp only [submoduleMatrixProjectiveVarieties, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, matrixLogIdentity_2 b1Impl, b2Impl, b3Impl, b4Impl, matrixLogIdentity_2 hT, g1, g2, continuousLinearMapInProof, q1Impl, q3Impl, valuationStrictBound_2, valuationStrictBound_2, add_mulVec, sub_add_add_cancel, equivPerm, equivPerm]
  generalize submoduleMatrixProjectiveVarieties (matrixLog y) = x
  generalize submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y) = m
  generalize submoduleMatrixProjectiveVarieties (bbImpl y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - matrixInProof_4 b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (morGt T *ᵥ m + matrixInProof_4 b *ᵥ m)) +
      (m ⬝ᵥ (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T)) *ᵥ m + m ⬝ᵥ (β - (matrixInProof_4 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - matrixInProof_4 c *ᵥ m +
        (2 : ℝ)⁻¹ • (matrixInProof_4 b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ matrixInProof_4 b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ morGt T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      mulIdentity_616, dotProductMulVecVecMulTransposeEq_2, smul_eq_mul]
    linarith [subringIdentityIdentity_9 (matrixInProof_4 b *ᵥ m) x, subringIdentityIdentity_9 (matrixInProof_4 b *ᵥ m) (matrixInProof_4 b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, sumIdentity_90 m, sumIdentity_90 m, sumIdentity_90 m, matrixIdentity_510] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def elimAddCases_2 {M : ℕ} (k : elimAddCases g r M) : idealMvPowerSeries_2 (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -inlIdentity k.1 j)

theorem addCasesInlIdentityEq {M : ℕ} (T : Pt (g + r)) (k : elimAddCases g r M) : co M T k = linearIndependentEqInl T (elimAddCases_2 k) := by
  rw [co, elimAddCases_2]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [inlIdentity]
  · simp only [Fin.addCases_right, inlIdentity, Option.elim]; split_ifs <;> simp

theorem matrixLogEqInlIdentity {M : ℕ} (k : elimAddCases g r M) : submoduleMatrixProjectiveVarieties (matrixLog (elimAddCases_2 k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ ofRealIdentity_4 (elimAddCases_2 k) = inlIdentity k.1 ∧
    fderivEqZero (submoduleMatrixProjectiveVarieties (bbImpl (elimAddCases_2 k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [ofRealIdentity_4, elimAddCases_2], funext fun j => by simp [fderivEqZero, submoduleMatrixProjectiveVarieties, bbImpl, elimAddCases_2]⟩
  rintro (i | i)
  · show ((elimAddCases_2 k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [elimAddCases_2]
  · show ((elimAddCases_2 k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [elimAddCases_2]

theorem addIdentity_11 {M : ℕ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (k : elimAddCases g r M) : co M T k =
    ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ submoduleMatrixProjectiveVarieties (inlIdentity k.1)) k.2 * ex (fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity k.1)) ⬝ᵥ ssImpl T *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity k.1)) / 2) := by
  rw [addCasesInlIdentityEq, matrixLogIdentity_2 hT, (matrixLogEqInlIdentity k).1, (matrixLogEqInlIdentity k).2.1, (matrixLogEqInlIdentity k).2.2, add_zero]; rfl

theorem wittVectorIdentity_135 {M : ℕ} {T : Pt (g + r)} (hT : T.IsSymm) (k : elimAddCases g r M) : co M T k =
    wittVector_6 (rankLeMinpoly T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (zzImpl T *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity k.1))) *
      ex (fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity k.1)) / 2) := by
  rw [addCasesInlIdentityEq, inlInrIdentity_5, tsum_congr (inlInrEqMatrixLog hT _), tsum_mul_right, (matrixLogEqInlIdentity k).1, (matrixLogEqInlIdentity k).2.1,
    (matrixLogEqInlIdentity k).2.2, add_zero]; rfl

theorem spanBoundEqIntermediateField_2 {M : ℕ} (τ : Pt g) (c : toLexInProof g M) : spanBound M τ c = intermediateFieldInProof_9 τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [spanBound, ThetaGaloisAction.inrIdentity_2, intermediateFieldIdentity_14]
  congr 1
  funext i; simp

theorem valueEqZero_123 {M : ℕ} (τ : Pt g) : ringHomBound M τ 0 = spanBound M τ := funext fun c => by
  rw [ringHomBound, valuationStrictBound_2, spanBoundEqIntermediateField_2, add_zero]; simp [oneIdentity]

theorem spanBoundIdentity {M : ℕ} {T : Pt (g + r)} (hT : T.IsSymm) (c : toLexInProof g M) : co M T (none, c) = spanBound M (rankLeMinpoly T) c := by
  have : fderivEqZero (submoduleMatrixProjectiveVarieties (inlIdentity (none : Ox r))) = 0 := funext fun j => by simp [fderivEqZero, submoduleMatrixProjectiveVarieties, inlIdentity]
  rw [wittVectorIdentity_135 hT, this, mulVec_zero, zero_dotProduct, zero_div, oneIdentity, mul_one, spanBoundEqIntermediateField_2, intermediateFieldIdentity_9]

section Prod
variable {g₁ r₁ : ℕ}

theorem inlIdentity_71 {s : Pt (g₁ + r₁)} {T : Pt (g + r)} (hs : s ∈ detEqUniv g₁ r₁) (hT : T ∈ detEqUniv g r)
    (y : idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r)) → ℚ) : linearIndependentEqInl (boundedDegreeMembership s T) y =
      linearIndependentEqInl s (y ∘ Sum.map (elimBoxEq g₁ r₁ g r ∘ .inl) (elimBoxEq g₁ r₁ g r ∘ .inl)) *
        linearIndependentEqInl T (y ∘ Sum.map (elimBoxEq g₁ r₁ g r ∘ .inr) (elimBoxEq g₁ r₁ g r ∘ .inr)) := by
  rw [inlInrIdentity_5, inlInrIdentity_5, inlInrIdentity_5, tsum_mul_tsum_of_summable_norm (summableGtInlInr hs _) (summableGtInlInr hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ elimBoxEq g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ elimBoxEq g₁ r₁ g r ∘ .inl) +
        (u ∘ elimBoxEq g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ elimBoxEq g₁ r₁ g r ∘ .inr) := fun u v =>
    ((elimBoxEq g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : mvPolynomialEqDet y (Fin.appendEquiv g₁ g n) ∘ elimBoxEq g₁ r₁ g r ∘ .inl =
      mvPolynomialEqDet (y ∘ Sum.map (elimBoxEq g₁ r₁ g r ∘ .inl) (elimBoxEq g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [elimBoxEq]
  have primrecGtUnpair : mvPolynomialEqDet y (Fin.appendEquiv g₁ g n) ∘ elimBoxEq g₁ r₁ g r ∘ .inr =
      mvPolynomialEqDet (y ∘ Sum.map (elimBoxEq g₁ r₁ g r ∘ .inr) (elimBoxEq g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [elimBoxEq]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (boundedDegreeMembership s T *ᵥ u) ∘ elimBoxEq g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ elimBoxEq g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ elimBoxEq g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [boundedDegreeMembership, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [inlInr_98, inlInr_98, inlInr_98, ← addEqMul, d, d (mvPolynomialEqDet _ _), d (submoduleMatrixProjectiveVarieties _), ← Function.comp_assoc (boundedDegreeMembership s T *ᵥ _),
    ← Function.comp_assoc (boundedDegreeMembership s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← primrecGtUnpair]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem injectiveInlIdentity : Function.Injective (inlIdentity : Ox r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, inlIdentity (some p) = inlIdentity (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [inlIdentity, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [inlIdentity] using congrFun h q.1.1
  · simpa [inlIdentity] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have h6Impl := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 h6Impl
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem inlIdentityIdentity_2 {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : Ox R) : ∃ o' : Ox r, inlIdentity o' = inlIdentity o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [inlIdentity, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [inlIdentity, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [inlIdentity, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [inlIdentity, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem inlIdentityEqZero {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : Ox r) : ∃ o : Ox R, inlIdentity o ∘ f = inlIdentity o' ∧ inlIdentity o ∘ f' = inlIdentity none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [inlIdentity, hf.injective.eq_iff],
      funext fun j => by simp [inlIdentity, hd]⟩

end Prod

theorem matrixGt_53 (h2 : TendstoFilterCondition) (hA : SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_7) (h1 : SubringSubalgebraCondition) (h3 : MorGtIsSymmCondition) : B1Impl := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), fderivEqZero (submoduleMatrixProjectiveVarieties m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [fderivEqZero, submoduleMatrixProjectiveVarieties]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => mulMembershipIdentity_9 h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, matrixGt_44 hA hT, fun M k => ⟨?_, spanBoundIdentity hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (e3Impl g r).symm) (e3Impl g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (e3Impl g r).symm = Y at e ⊢
    rw [matrixLogIdentity_2 hT, show matrixLog Y = x from funext fun i => e (.inl i), show bbImpl Y = b from funext fun j => e (.inr (.inl j)),
      show ofRealIdentity_4 Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [addIdentity_11 hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ hSizeLePow using inlIdentityIdentity_2 s1
    choose ρ₂ hSizeLePow_2 using inlIdentityIdentity_2 s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [addCasesInlIdentityEq, addCasesInlIdentityEq, addCasesInlIdentityEq, inlIdentity_71 hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [elimAddCases_2, elimBoxEq, hSizeLePow, hSizeLePow_2]
    · obtain ⟨o, oneMemPow, powBoundInProof⟩ : ∃ o : Ox (r₁ + r), inlIdentity o ∘ Fin.castAdd r = inlIdentity k₁.1 ∧ inlIdentity o ∘ Fin.natAdd r₁ = inlIdentity k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(inlIdentityEqZero s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, inlIdentityEqZero s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (injectiveInlIdentity ((hSizeLePow o).trans oneMemPow)) (funext ?_), Prod.ext (injectiveInlIdentity ((hSizeLePow_2 o).trans powBoundInProof)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end OptimalSubvarieties.B
