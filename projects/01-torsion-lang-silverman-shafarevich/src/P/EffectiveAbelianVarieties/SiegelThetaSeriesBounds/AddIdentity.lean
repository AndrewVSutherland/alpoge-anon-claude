import P.EffectiveAbelianVarieties.LevelThetaRelations.HomogeneousEqConst
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.SNeFractionalIdeal
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.IsCompactBound

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

theorem PhaseSurjectiveRelBoundPhaseData.nullEqPow : ∃ s : PhaseSurjectiveRelBoundPhaseData g M, s.NullConditionCondition ∧ s.mvPolynomialIffEval = inlIsRight M := by
  let s : PhaseSurjectiveRelBoundPhaseData g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.mvPolynomialIffEval = inlIsRight M := by
    funext P r
    simp [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, s]
  have k (P) : s.NullCondition P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, FromBlocksDetCondition.ackMembership, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem PhaseSurjectiveRelBoundPhaseData.existsNullCondition (r s : PhaseSurjectiveRelBoundPhaseData g M) :
    ∃ u : PhaseSurjectiveRelBoundPhaseData g M, ∀ P Q R, r.NullCondition P Q → s.NullCondition Q R → u.NullCondition P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.surjectiveInProof_4.comp r.surjectiveInProof_4, s.surjectiveInProof_5.comp r.surjectiveInProof_5,
    fun x => by rw [mul_pow, r.powEqOne, s.powEqOne, one_mul], fun χ h => s.relBound_6 _ (r.relBound_6 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', hValueNonneg_32, hslInProof, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero hValueNonneg_32 c0, mul_ne_zero hslInProof d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, h', PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem PhaseSurjectiveRelBoundPhaseData.NullConditionCondition.existsNullCondition {r s : PhaseSurjectiveRelBoundPhaseData g M} (hr : r.NullConditionCondition) (hs : s.NullConditionCondition) :
    ∃ u : PhaseSurjectiveRelBoundPhaseData g M, u.NullConditionCondition ∧ ∀ P Q R, r.NullCondition P Q → s.NullCondition Q R → u.NullCondition P R := by
  obtain ⟨u, hu⟩ := r.existsNullCondition s
  refine ⟨u, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, hZImpl, e'⟩ := hs.1 Y hY
    exact ⟨Z, hZImpl, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z hZImpl
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem existsCastPosPosOfNeZero {K : ℕ} (h : HermiteCondition K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, hermiteInProof_6 P (fun i => n i / M) ≤ hermiteInProof_6 P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | hermiteInProof_6 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * hermiteInProof_6 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hermiteInProof_6, mul_add] at h2
    have h6Impl : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at h6Impl
      exact h6Impl.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : hermiteInProof_6 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [hermiteInProof_6, hermiteInProof_2]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => hermiteInProof_6 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : hermiteInProof_6 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem addIdentity_1026 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    hermiteInProof_6 (Ω, z + mapsToIdentity Ω a) x = hermiteInProof_6 (Ω, z) (x + a.1) - hermiteInProof_6 (Ω, z) a.1 := by
  have e (i) : (mapsToIdentity Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← mulVecDotProductGt_2]; simp [mapsToIdentity, ofRealIdentity]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [hermiteInProof_6, hermiteInProof_2, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem MatrixIsSymmHermiteHermiteData.addIdentity_115 (h : MatrixIsSymmHermiteHermiteData Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, MatrixCarrierReducedPhaseData M (Ω, w) ∧ z = w + mapsToIdentity Ω (nNeValuation M l) := by
  obtain ⟨n, hn⟩ := existsCastPosPosOfNeZero (P := (Ω, z)) h.aevalEqZero_3 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ ofRealIdentity x) i).re
  refine ⟨(-n, fun i => M * m i), z + mapsToIdentity Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + mapsToIdentity Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ ofRealIdentity x) i).re - m i := by
      simp [mapsToIdentity, ofRealIdentity]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [addIdentity_1026 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : nNeValuation M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [nNeValuation, weierstrassPIdentity, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.pNeEval.algebraMapEqAeval
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem existsNullCondition_6 (hM : M ≠ 0) (h₂ : Even M) (h : subringMvPolynomial Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) (z : Fin g → ℂ) :
    ∃ (s : PhaseSurjectiveRelBoundPhaseData g M) (w : Fin g → ℂ), s.NullConditionCondition ∧ s.NullCondition (Ω, z) (W, w) := by
  have surjectiveMulVec {Z : Matrix (Fin g) (Fin g) ℂ} (k : subringMvPolynomial Z) (w) : ∃ a, mapsToIdentity Z a = w := by
    obtain ⟨E, hE⟩ := k.algebraMapEqAeval
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := PhaseSurjectiveRelBoundPhaseData.nullEqPow (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, FromBlocksDetCondition.ackMembership, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.existsMatrix_7
    obtain ⟨s, hs⟩ := T.existsNullCondition_6 hM h₂
    have k (Z) (hZImpl : subringMvPolynomial Z) (a) : s.NullCondition (Z, mapsToIdentity Z a) (f Z, mapsToIdentity (f Z) (T.map a)) :=
      (hf Z hZImpl).2.2.elim fun κ => hs _ _ κ a hZImpl (hf Z hZImpl).1
    have mod : s.NullConditionCondition := by
      constructor
      · rintro ⟨Z, v⟩ hZImpl
        obtain ⟨a, rfl⟩ := surjectiveMulVec (Z := Z) hZImpl v
        exact ⟨_, (hf Z hZImpl).1, k Z hZImpl a⟩
      · rintro ⟨Z, v⟩ hZImpl
        obtain ⟨a, rfl⟩ := surjectiveMulVec (Z := Z) hZImpl v
        obtain ⟨Y, hY, rfl⟩ := (hf Z hZImpl).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.existsNullCondition mod
    obtain ⟨a, rfl⟩ := surjectiveMulVec (reflTail_2 c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (reflTail_2 c h) a)⟩

theorem addIdentity_115 (hM : M ≠ 0) (h₂ : Even M) (h : subringMvPolynomial P.1) :
    ∃ (s : PhaseSurjectiveRelBoundPhaseData g M) (Q : MatrixCarrier g), s.NullConditionCondition ∧ MatrixCarrierReducedPhaseData M Q ∧ s.NullCondition P Q := by
  obtain ⟨W, hW, c⟩ := sNeFractionalIdeal h
  obtain ⟨r, v, r₁, r₂⟩ := existsNullCondition_6 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.addIdentity_115 hM v
  obtain ⟨s, hs⟩ := homogeneousEqConst (g := g) hM l
  have mod : s.NullConditionCondition := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - mapsToIdentity X.1 (nNeValuation M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + mapsToIdentity X.1 (nNeValuation M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - mapsToIdentity X.1 (nNeValuation M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.existsNullCondition mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.pNeEval)⟩

end ExplicitAbelianVarieties
