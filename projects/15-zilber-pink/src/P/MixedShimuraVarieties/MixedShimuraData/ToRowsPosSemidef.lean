import P.MixedShimuraVarieties.JacobiForms.Split

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : subalgebraInProof_3 r ℚ} {f : Pt (g + r) → ℂ} {Q : Set (subalgebraInProof_3 r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

def evalGtIdentity (o : Ox r) : subalgebraInProof_3 r ℚ := Matrix.of fun i j => inlIdentity o i * inlIdentity o j / 2
theorem inlIdentityIdentity_5 (o : Ox r) (S : Pt r) :
    charPIsLocalRing (evalGtIdentity o) S = ex ((fun j => (inlIdentity o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (inlIdentity o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    evalGtIdentity, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def ElimInrCondition_2 (μ : subalgebraInProof_3 r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : subalgebraInProof_3 r ℝ, Y.PosDef → 0 ≤ (matrixInProof_4 μ * Y).trace
theorem matrixIsSymm_6 (t : ℚ) (o : Ox r) : ElimInrCondition_2 ((t * t) • evalGtIdentity o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [evalGtIdentity, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * inlIdentity o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, evalGtIdentity, matrixInProof_4,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem subalgebraGt_4 : SubalgebraEndIdemSupportIdentityData fun _ => {μ : subalgebraInProof_3 r ℚ | ElimInrCondition_2 μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [matrixInProof_4]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [matrixInProof_4, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem univGt_2 : SubalgebraEndIdemSupportIdentityData fun _ => (Set.univ : Set (subalgebraInProof_3 r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem addIdentity_11 (b1Impl : B1Impl) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (x : elimAddCases g r M) :
    co M T x = ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ fun j => inlIdentity x.1 j) x.2 * charPIsLocalRing (evalGtIdentity x.1) (ssImpl T) := by
  rw [inlIdentityIdentity_5]; exact (((b1Impl g r).1 T h).2.2.2 M x).1
theorem spanBoundIdentity (b1Impl : B1Impl) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (x : toLexInProof g M) : co M T (none, x) = spanBound M (rankLeMinpoly T) x :=
  (((b1Impl g r).1 T h).2.2.2 M (none, x)).2
theorem LstSubgroupCondition.morGtIdentity_12 (H : LstSubgroupCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) :
    morGt (T + distBound_6 g S) = morGt T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.addIdentity_49 hτ v hs, H.morGtEqV hτ v hs, H.morGtEqV hτ v (hs.add hS)]
theorem spanBoundBound (G : ValuationCondition g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ → δ ≤ ‖spanBound M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem cBound_13 (H : LstSubgroupCondition) (G : ValuationCondition g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, baseVarInProof γ → ∀ T, MorGtSubmoduleCondition c T →
    ‖f (arithmeticActionImpl γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖charPIsLocalRing μ (ssImpl T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ detEqUniv g r, ‖f T‖ ≤ C * ‖spanBound M (rankLeMinpoly T)‖ ^ k * ‖charPIsLocalRing μ (ssImpl T)‖ := by
  obtain ⟨δ, d0, hd⟩ := spanBoundBound G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.maxLeMaxRightMap g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.addMemIsUnitNonsingInvIff a (baseVarInProof.fderivIdentity a) t
  rw [inv_mul_cancel, colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl] at e
  have h1 := h _ (baseVarInProof.fderivIdentity a) _ b
  have h2 := H.spanBoundEqDen G.maxIdentity (baseVarInProof.fderivIdentity a) b.1 k
  rw [← e] at h1 h2
  rw [normEqExp_5, H.addIdentity_165 a t, ← normEqExp_5] at h1
  have h3 : δ ^ (2 * k) ≤ ‖spanBound M (rankLeMinpoly (arithmeticActionImpl γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem valuationSubringGt (H : LstSubgroupCondition) (b1Impl : B1Impl) (G : ValuationCondition g M c 𝒯) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (x : elimAddCases g r M) :
    valuationSubringInProof_5 M 1 (evalGtIdentity x.1) fun T => co M T x := by
  refine ⟨fun T t => (((b1Impl g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.arithmeticActionIdentity_3 t s
    rw [addIdentity_11 b1Impl a, addIdentity_11 b1Impl t, b, d, H.morGtIdentity_12 t s, addEqMul_19]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, finsuppAntidiagIffDegree⟩ := submoduleInProof_8.mono
    refine cBound_13 H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := finsuppAntidiagIffDegree γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have n2Impl : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, n2Impl, pow_one, addIdentity_11 b1Impl t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem valuationSubringInProof_5.natDegreeIdentity (H : LstSubgroupCondition) (polynomialMvPolynomial : MatrixPosSemidefCondition) (l : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid (g + r))} (h : valuationSubringInProof_5 M (2 * k) μ f) (p : ElimInrCondition_2 μ)
    (i : IsAlgebraicInlIdentityCondition Γ k f) : SubgroupMatrixDifferentiableOnFrom Γ k μ f := by
  refine ⟨h.differentiableAtGtTop, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.valuationLePow
  choose D hD using fun x : toLexInProof g M => polynomialMvPolynomial g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t psImpl => (b _ (H.aevalMemO a t)).trans ?_⟩
  have n1 : ‖spanBound M (rankLeMinpoly T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert psImpl.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ pNeEval (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef psImpl⟩
  have n2Impl : ‖charPIsLocalRing μ (ssImpl (arithmeticActionImpl γ.1 T))‖ ≤ 1 := by
    rw [normEqExp_5, H.addIdentity_165 a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.maxLeMaxRightMap g r).1 T t).2.2.1.1 sg))
  rw [H.spanBoundEqDen l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) n2Impl).trans (by gcongr)

theorem mulIdentity_48 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (matrixInProof_12 A * B).map im = A * B.map im := by
  ext i j; simp [matrixInProof_12, Matrix.mul_apply, im_sum]
theorem fromBlocksPosSemidef {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem pullPosSemidef {τ : Pt g} (c0 : 0 < c) (h : MatrixIsSymmHermiteHermiteData c τ) (v : subringInProof_9 g r ℝ) (s : Pt r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((mvPolynomialEqAeval τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have spanUniv_3 : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (matrixInProof_36 τ * matrixInProof_12 v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [matrixInProof_36, matrixInProof_12, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [mvPolynomialEqAeval]
  generalize matrixInProof_36 τ * matrixInProof_12 v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((matrixInProof_12 a)ᵀ * Z + Zᵀ * matrixInProof_12 a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((matrixInProof_12 a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact mulIdentity_48 aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, spanUniv_3,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (fromBlocksPosSemidef p1 a).add ((fromBlocksPosSemidef PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, spanUniv_3, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def matrixInProof_43 (c : ℝ) (v : subringInProof_9 g r ℝ) : Pt r := I • matrixInProof_12 ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem matrixIsSymm_16 (c : ℝ) (v : subringInProof_9 g r ℝ) : (matrixInProof_43 c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (matrixIsSymm_3 ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem matrixEqToRows_2 (c : ℝ) (v : subringInProof_9 g r ℝ) : (matrixInProof_43 c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold matrixInProof_43
  generalize (c ^ 2 / 2) • (1 : subalgebraInProof_3 r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [matrixInProof_12]
theorem matrixBound_106 (c : ℝ) {v : subringInProof_9 g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-matrixInProof_43 c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : subalgebraInProof_3 r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (matrixInProof_43 c v i j).im = _ := congrFun (congrFun (matrixEqToRows_2 c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem valuationSubringInProof_44 (H : LstSubgroupCondition) (G : ValuationCondition g M c 𝒯) {Γ : Subgroup (submoduleAddSubmonoid (g + r))} (hΓ : BaseVarCondition Γ)
    (h : SubgroupMatrixDifferentiableOnFrom Γ k μ f) : valuationSubringInProof_5 M (2 * k) μ f := by
  obtain ⟨N, inlInr_2, hN⟩ := hΓ.2
  obtain ⟨G₀, subgroupInProof_16, residueEqZero⟩ := submoduleZModEqAlg (g := g) (r := r) N inlInr_2 baseVarInProof
  have c0 := G.red.1
  have : ∀ γ : submoduleAddSubmonoid (g + r), ∃ C : ℝ, baseVarInProof γ → ∀ T ∈ detEqUniv g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (arithmeticActionImpl γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : baseVarInProof γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (subgroupInProof_16.image C).bddAbove
  obtain ⟨E, subalgebraInProof_4, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : subringInProof_9 g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖charPIsLocalRing μ (-matrixInProof_43 c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => normLeExp_14 μ _ (matrixBound_106 c a)⟩
  refine ⟨h.holo, h.index, cBound_13 H G (mul_nonneg (abs_nonneg B) subalgebraInProof_4) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := residueEqZero γ a
  have ε := baseVarInProof.mul a (baseVarInProof.fderivIdentity y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, fractionRingAlgebraMap, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.subIsSymmEq hτ v hs] at fractionRingAlgebraMap
  rw [H.morGtEqV hτ v hs] at bv
  have modularFormEta := hs.add (matrixIsSymm_16 c v).neg
  have m := H.zModIff hτ v (matrixIsSymm_16 c v)
  have b := (hC γ' y _ m (pullPosSemidef c0 fractionRingAlgebraMap _ _ (matrixEqToRows_2 c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have k1Impl := (H.arithmeticActionIdentity_3 m modularFormEta).2.2.2 γ' y
  rw [← H.addIdentity_49 hτ v (matrixIsSymm_16 c v), show matrixInProof_43 c v + (s + -matrixInProof_43 c v) = s by abel] at k1Impl
  have k2Impl : f _ = charPIsLocalRing μ _ * _ := h.index _ (H.aevalMemO y m) _ modularFormEta
  rw [← k1Impl.1, addEqMul_19] at k2Impl
  rw [← k1Impl.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.sIdentity_12 hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.addMemIsUnitNonsingInvIff y ε t, H.denIdentity_3 y ε t, h.inv _ (hN _ ε z) _ (H.aevalMemO y t), k2Impl]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) subalgebraInProof_4)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem closedIdentity_2 (b1Impl : B1Impl) (subringInProof_18 : ValuationConditionDifferentiableOn) (G : ValuationCondition g M c 𝒯) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) (h : f ∈ submoduleInProof_61 g M k Q)
    (hom : ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) {T ∈ detEqUniv g r | f T = 0} := by
  obtain ⟨D, grImpl⟩ := submoduleInProof_8.matrixEqFinitePlace
  obtain ⟨u, w, -, rfl⟩ := valuationSubringEqSupport h
  choose C C0 hC using fun μ => (w μ).valuationLePow
  choose N hN using fun μ : subalgebraInProof_3 r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine subringInProof_18 g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).differentiableAtGtTop
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖spanBound M (rankLeMinpoly T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      spanBoundIdentity b1Impl t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have n2Impl : ‖charPIsLocalRing μ (ssImpl T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (normLeExp_14 μ _ (grImpl T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : LstSubgroupCondition) (st : SubgroupOverCondition) (l : MatrixZModCondition g M 𝒯) {θ : Pt (g + r) → elimAddCases g r M → ℂ}
    (h0 : ∀ T ∈ detEqUniv g r, ∀ x, θ T (none, x) = spanBound M (rankLeMinpoly T) x) : ∃ e, 0 < e ∧ ∀ γ, baseVarInProof γ →
      (∀ T ∈ detEqUniv g r, IdealIndRenameBindData (θ T) (θ (arithmeticActionImpl γ.1 T))) → ∀ T ∈ detEqUniv g r, ∀ s, θ (arithmeticActionImpl γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring a
  have k : ∀ T ∈ detEqUniv g r, ∀ s : ℂ, θ (arithmeticActionImpl γ.1 T) = s • θ T → spanBound M (arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) = s • spanBound M (rankLeMinpoly T) :=
    fun T t s hs => funext fun x => by rw [← H.actIdentity_3 d t, ← h0 _ (H.aevalMemO a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ adjoinLeSubmodule g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.zModIff hτ 0 isSymm_zero)
    have := k _ (H.zModIff hτ 0 isSymm_zero) s y
    rw [H.subIsSymmEq hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (rankLeMinpoly T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (rankLeMinpoly T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.intermediateFieldIdentity_4 d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end OptimalSubvarieties.JacobiForms
