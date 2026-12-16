import P.ExplicitAbelianVarieties.ThetaConstants.VecMulPhase
import P.ExplicitAbelianVarieties.ThetaConstants.MvPolynomialValuation

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem surjectiveIdentity_2 (hM : M ≠ 0) (f : FinInProof (Fin g) → FinInProof (Fin g))
    (h₁ : ∀ b : FactorialCarrier (Fin g) M, ArithmeticActionToGrpCondition M (f (explicitBounds_4 b)) 0)
    (h₂ : ∀ b : FactorialCarrier (Fin g) M, ∃ b' : FactorialCarrier (Fin g) M,
      ArithmeticActionToGrpCondition 1 (f (explicitBounds_4 b')) (explicitBounds_4 b)) :
    ∃ (σ : FactorialCarrier (Fin g) M → FactorialCarrier (Fin g) M) (η : FactorialCarrier (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, ArithmeticActionToGrpCondition 1 (f (explicitBounds_4 b)) (explicitBounds_4 (σ b))) ∧ ∀ e Ω z b,
        phaseInProof_2 b • inlInrTerm e Ω z (f (explicitBounds_4 b)) = η b • phaseInProof_2
          (σ b) • inlInrTerm e Ω z (explicitBounds_4 (σ b)) := by
  have h₃ (b : FactorialCarrier (Fin g) M) :
    ∃ (b' : FactorialCarrier (Fin g) M) (l : _),
    f (explicitBounds_4 b) = explicitBounds_4 b' + explicitBounds_2 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).existsAddIdentitySubSub hM
    exact ⟨b', l, by simpa [nNeValuation, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : ArithmeticActionToGrpCondition 1 (f (explicitBounds_4 b)) (explicitBounds_4 (σ b)) :=
    ⟨l b, by simp [hσ, nNeValuation]⟩
  refine ⟨σ, fun b =>
    phaseInProof_2 b * expInProof_3 (((l b).1 ⬝ᵥ (l b).2 : ℤ) + explicitBounds (explicitBounds_4 (σ b))
      (explicitBounds_2 (l b))) / phaseInProof_2 (σ b),
    fun b => (h₂ b).imp fun b' e => bIdentity_19 ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : FactorialCarrier (Fin g) M) : phaseInProof_2 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, symEqOne hM]
    simp
  · rw [hσ, addEqExp_13, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show phaseInProof_2 (σ b) ≠ 0 from expNeZero _)]

theorem SymMapSymSymMapData.existsNullCondition_6 (T : SymMapSymSymMapData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : PhaseSurjectiveRelBoundPhaseData g M, ∀ Ω W κ a, IsSymmPosDefCondition Ω → IsSymmPosDefCondition W → T.MatrixDetCondition_2 Ω W κ →
      s.NullCondition (Ω, explicitBounds_3 Ω a) (W, explicitBounds_3 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.phaseEqSym
  obtain ⟨σ, η, hσ, hη, hc, mulLeAdd⟩ := surjectiveIdentity_2 hM γ.map (fun b => ((γ.hIff M _ _).2
    (actionInProof_8 hM dvd_rfl b)).trans (γ.map_zero.mvPolynomialCastNeZero h₂ hM))
    fun b => γ.existsEquivApplySymmApply_2 hM h₂ (actionInProof_8 hM dvd_rfl b)
  have k (b : FactorialCarrier (Fin g) M) : (γ.phase (explicitBounds_4 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, valuationIntegerIdentity, ← nNeValuation, γ.powEqOne M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (explicitBounds_4 b) * η b) fun b =>
    γ.phase (explicitBounds_4 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a mvPowerSeriesPderiv hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.hIff 4 _ _).1 (hq.trans (γ.map_zero.mvPolynomialCastNeZero (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.actionInProof two_ne_zero (one_dvd 2)).trans ((γ.hIff 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := dNeSym mvPowerSeriesPderiv 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.symIdentity_26 mvPowerSeriesPderiv hW
  obtain ⟨d₃, B₃, hPhase_4, t₃, e₃⟩ := dNeSym hW (explicitBounds_3 W (T.map a)) (-T.map a)
  have z₃ : explicitBounds_3 W (T.map a) + explicitBounds_3 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), smulFstSmulSndEq_2]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) hPhase_4, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (explicitBounds_4 b) * η b) • inlIsRight M _ (.inl (σ b))) ᵥ* _
    rw [inlIdentity_12 mvPowerSeriesPderiv, inlIdentity_12 hW, mul_smul, ← mulLeAdd, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (explicitBounds_4 b) * η b) • inlIsRight M _ (.inr (σ b)))
      ᵥ* _
    rw [inrIdentity_4 mvPowerSeriesPderiv, inrIdentity_4 hW, mul_smul (γ.phase _), ← mulLeAdd, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : expInProof_3 (explicitBounds (explicitBounds_4 b) a) * expInProof_3
      (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map a + T.map (explicitBounds_4 b))) *
        expInProof_3 (explicitBounds (T.map a + (T.map (explicitBounds_4 b) + nNeValuation 2 T.mulMemOfReal))
          (-T.map a)) =
        expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map (explicitBounds_4 b))) := by
      rw [← expIdentity_4, ← expIdentity_4, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (explicitBounds_4 b)]
      congr 2
      simp only [explicitBounds, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination phaseInProof_2 b * d₁ * κ * d₃ * e

theorem homogeneousEqConst (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : PhaseSurjectiveRelBoundPhaseData g M,
    ∀ Ω z, IsSymmPosDefCondition Ω → s.NullCondition (Ω, z + explicitBounds_3 Ω (nNeValuation M l)) (Ω, z) := by
  have h₀ : ArithmeticActionToGrpCondition M (nNeValuation M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, mulLeAdd⟩ :=
    surjectiveIdentity_2 hM (nNeValuation M l + ·) (fun b => (addSubCancelLeft_2 _ b).trans h₀)
    fun b => (((actionInProof_8 hM dvd_rfl b).trans
      h₀.symm).existsAddIdentitySubSub hM).imp fun _ => ArithmeticActionToGrpCondition.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    expInProof_3 (explicitBounds (explicitBounds_4 b) (nNeValuation M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z mvPowerSeriesPderiv => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, valuationIntegerIdentity, nNeValuation,
      explicitBoundsIdentity, explicitBoundsIdentity_2, subIdentity_5]
    generalize (valuationInteger b).1 ⬝ᵥ l.2 - (valuationInteger b).2 ⬝ᵥ l.1 = k
    rw [expInProof_3, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := dNeSym mvPowerSeriesPderiv z (nNeValuation M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • inlIsRight M _ (.inl b)) ᵥ* _
    rw [inlIdentity_12 mvPowerSeriesPderiv, inlIdentity_12 mvPowerSeriesPderiv, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((expInProof_3 (explicitBounds (explicitBounds_4 b) (nNeValuation M l)) * η b) • inlIsRight
      M _ (.inr (σ b))) ᵥ* _
    rw [inrIdentity_4 mvPowerSeriesPderiv, inrIdentity_4 mvPowerSeriesPderiv, mul_smul, ← mulLeAdd, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

theorem PhaseSurjectiveRelBoundPhaseData.nullEqPow :
    ∃ s : PhaseSurjectiveRelBoundPhaseData g M, s.NullConditionCondition ∧ s.mvPolynomialIffEval = inlIsRight M := by
  let s : PhaseSurjectiveRelBoundPhaseData g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.mvPolynomialIffEval = inlIsRight M := by
    funext P r
    simp [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, s]
  have k (P) : s.NullCondition P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, FromBlocksDetCondition.ackMembership, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem PhaseSurjectiveRelBoundPhaseData.existsNullCondition (r s : PhaseSurjectiveRelBoundPhaseData g M) :
    ∃ u : PhaseSurjectiveRelBoundPhaseData g M, ∀ P Q R, r.NullCondition P Q → s.NullCondition Q R → u.NullCondition P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.surjectiveInProof_4.comp r.surjectiveInProof_4, s.surjectiveInProof_5.comp r.surjectiveInProof_5,
    fun x => by rw [mul_pow, r.powEqOne, s.powEqOne,
      one_mul], fun χ h => s.relBound_6 _ (r.relBound_6 χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', hValueNonneg_32, hslInProof, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero hValueNonneg_32 c0, mul_ne_zero hslInProof d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, h', PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem PhaseSurjectiveRelBoundPhaseData.NullConditionCondition.existsNullCondition {r s : PhaseSurjectiveRelBoundPhaseData g M} (hr : r.NullConditionCondition)
    (hs : s.NullConditionCondition) :
    ∃ u : PhaseSurjectiveRelBoundPhaseData g M, u.NullConditionCondition ∧ ∀ P Q R, r.NullCondition P Q → s.NullCondition Q R →
      u.NullCondition P R := by
  obtain ⟨u, hu⟩ := r.existsNullCondition s
  refine ⟨u, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, hZImpl, e'⟩ := hs.1 Y hY
    exact ⟨Z, hZImpl, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z hZImpl
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem existsCastPosPosOfNeZero {K : ℕ} (h : HermiteCondition K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, hermiteInProof_6 P (fun i => n i / M) ≤ hermiteInProof_6 P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | hermiteInProof_6 P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * hermiteInProof_6 P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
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
  have zero : hermiteInProof_6 P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [hermiteInProof_6, hermiteInProof_2]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => hermiteInProof_6 P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : hermiteInProof_6 P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem addIdentity_759 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : FinInProof (Fin g))
    (x : Fin g → ℝ) :
    hermiteInProof_6 (Ω, z + explicitBounds_3 Ω a) x = hermiteInProof_6 (Ω, z) (x + a.1) - hermiteInProof_6 (Ω,
      z) a.1 := by
  have e (i) : (explicitBounds_3 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← mulVecDotProductGt]; simp [explicitBounds_3, explicitBounds_5]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [hermiteInProof_6, hermiteInProof_2, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem MatrixIsSymmHermiteHermiteData.addIdentity_115 (h : MatrixIsSymmHermiteHermiteData Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, MatrixCarrierReducedPhaseData M (Ω, w) ∧ z = w + explicitBounds_3 Ω (nNeValuation M l) := by
  obtain ⟨n, hn⟩ := existsCastPosPosOfNeZero (P := (Ω, z)) h.aevalEqZero_3 hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ explicitBounds_5 x) i).re
  refine ⟨(-n, fun i => M * m i), z + explicitBounds_3 Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + explicitBounds_3 Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ explicitBounds_5 x) i).re - m
      i := by
      simp [explicitBounds_3, explicitBounds_5]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [addIdentity_759 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : nNeValuation M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [nNeValuation, explicitBounds_2, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.pNeEval.existsToFunMapAdd
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem existsNullCondition_6 (hM : M ≠ 0) (h₂ : Even M) (h : IsSymmPosDefCondition Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) (z : Fin g → ℂ) :
    ∃ (s : PhaseSurjectiveRelBoundPhaseData g M) (w : Fin g → ℂ), s.NullConditionCondition ∧ s.NullCondition (Ω, z) (W, w) := by
  have surjectiveMulVec {Z : Matrix (Fin g) (Fin g) ℂ} (k : IsSymmPosDefCondition Z) (w) :
    ∃ a, explicitBounds_3 Z a = w := by
    obtain ⟨E, hE⟩ := k.existsToFunMapAdd
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := PhaseSurjectiveRelBoundPhaseData.nullEqPow (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, FromBlocksDetCondition.ackMembership, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.existsMatrix_7
    obtain ⟨s, hs⟩ := T.existsNullCondition_6 hM h₂
    have k (Z) (hZImpl : IsSymmPosDefCondition Z) (a) :
      s.NullCondition (Z, explicitBounds_3 Z a) (f Z, explicitBounds_3 (f Z) (T.map a)) :=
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

theorem addIdentity_115 (hM : M ≠ 0) (h₂ : Even M) (h : IsSymmPosDefCondition P.1) :
    ∃ (s : PhaseSurjectiveRelBoundPhaseData g M) (Q : MatrixCarrier g), s.NullConditionCondition ∧ MatrixCarrierReducedPhaseData M Q ∧
      s.NullCondition P Q := by
  obtain ⟨W, hW, c⟩ := sNeFractionalIdeal h
  obtain ⟨r, v, r₁, r₂⟩ := existsNullCondition_6 hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.addIdentity_115 hM v
  obtain ⟨s, hs⟩ := homogeneousEqConst (g := g) hM l
  have mod : s.NullConditionCondition := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - explicitBounds_3 X.1 (nNeValuation M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + explicitBounds_3 X.1 (nNeValuation M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - explicitBounds_3 X.1 (nNeValuation M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.existsNullCondition mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.pNeEval)⟩

end ExplicitAbelianVarieties

end
