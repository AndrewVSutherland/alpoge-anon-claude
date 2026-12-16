import P.MumfordTateHeights.EffectiveLieBounds.ExtNatAdd
import P.MixedShimuraVarieties.MixedLieSubalgebras.EsToR
import P.MumfordTateHeights.ThetaValueBounds.ScLinearOrderedCommGroupWithZero

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.ProjectivizationRepTheory
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.EffectiveLieBounds
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition PolynomialMonicCondition Le algebraMapIdentity_5 intermediateFieldBound)
open OptimalSubvarieties.B (fderivGt finsuppAntidiagIffDegree evalIff_4 fderivEqZero cardIdentity_2)

variable {g r M : ℕ}

theorem finiteDimensionalLeFinrank_4 (k : snocLast) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : snocLast,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem differentialEqAevalAeval {ι : Type} (k : snocLast) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : snocLast), FiniteDimensional ℚ K → k ≤ K → ∃ K' : snocLast, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : snocLast, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem coordLeWithZero (h1 : PolynomialMonicCondition) {x : κ → ℂ} {y : κ' → ℂ} (hy : AlgImpl y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : AlgImpl x ∧ sInfAlg x ≤ sInfAlg y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem isAlgebraicAdjoin_2 (h0 : submoduleField) {k : snocLast} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : SubmoduleMatrixCondition k x) (x0 : x ≠ 0) : AlgImpl x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem valueNonneg_199 (h0 : submoduleField) {x : κ → ℂ} (h : AlgImpl x) : 0 ≤ sInfAlg x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem residualByPow (h1 : PolynomialMonicCondition) {ι : Type} {x : κ → ℂ} (hx : AlgImpl x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, AlgImpl ![1, γ p] ∧ sInfAlg ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    AlgImpl (fun i => x i * ∏ p ∈ s, e p i) ∧ sInfAlg (fun i => x i * ∏ p ∈ s, e p i) ≤ sInfAlg x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨q1Impl, q2Impl⟩ := coordLeWithZero h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨q1Impl, q2Impl.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (maxLeMaxRightMap : MorGtIsSymmCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) :
    T + distBound_6 g S ∈ detEqUniv g r ∧ rankLeMinpoly (T + distBound_6 g S) = rankLeMinpoly T ∧ morGt (T + distBound_6 g S) = morGt T ∧
      ssImpl (T + distBound_6 g S) = ssImpl T + S ∧ ∀ k : elimAddCases g r M, co M (T + distBound_6 g S) k = co M T k * ex (fderivGt S k.1 / 2) := by
  obtain ⟨-, a2, -, a4Impl⟩ := (maxLeMaxRightMap g r).1 T hT
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 (morGt T) _ (a2.add hS)
  rw [a4Impl]
  refine ⟨b1Impl, b2Impl, b3Impl, b4Impl, fun ⟨o, c⟩ => ?_⟩
  rw [B.morGtIdentity b1Impl, B.morGtIdentity hT, b2Impl, b3Impl, b4Impl, B.fderivGtIdentity, add_div, B.addEqMul, mul_assoc]

theorem isSymmIdentity_2 (t : Ox r → ℂ) (h : t none = 0) : ∃ S : Pt r, S.IsSymm ∧ ∀ o, fderivGt S o = t o := by
  obtain ⟨S, s1, s2, s3Impl⟩ : ∃ S : Pt r, S.IsSymm ∧ (∀ i, S i i = t (B.ringHomEqSupport i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.ringHomEqSupport i) + t (B.ringHomEqSupport j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.ringHomEqSupport i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.ringHomEqSupport i) + t (B.ringHomEqSupport j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.ringHomEqSupport j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [fderivGt, h, dotProduct, fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [fderivGt, show fderivEqZero (finsuppAntidiagIffDegree (some ⟨(i, i), h'⟩)) = _ from B.singleIdentity_71 i]) (s2 i)
  · have e' : i < j := e
    have : fderivEqZero (finsuppAntidiagIffDegree (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, a, e'.ne]
      · by_cases b : k = j
        · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, b, e'.ne']
        · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, a, b]
    have h2 : fderivGt S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [fderivGt, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, s3Impl i j e']
    ring

theorem betaDvdMulLeft : ExtSubmoduleFieldCondition_7 := by
  intro X h0 h1 killingFormEqZero hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := killingFormEqZero r
  have maxLeMaxRightMap := X.matrixIdentity_5.2.2.1
  have hNeInProof : ∀ {g : ℕ}, ∀ T ∈ detEqUniv g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (rankLeMinpoly T) hT.2).1 (morGt T *ᵥ finsuppAntidiagIffDegree o))
    exact ⟨i, by rw [B.morGtIdentity hT]; exact mul_ne_zero hi (B.valueNeZero _)⟩
  have hn0Impl : ∀ {g : ℕ}, ∀ T ∈ detEqUniv g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := hNeInProof T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, singleIdentity⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (elimAddCases g₁ r M) * Fintype.card (elimAddCases (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨k1Impl, k2Impl, k3, k4⟩ ⟨⟨_, hEvalEqBy, nInProof_4, tb⟩, _, sU, linearMapFstAdd⟩ ad hvImpl => ?_⟩
  choose c hc using hNeInProof T₁ t₁
  obtain ⟨S₁, hLogInProof_6, q₁⟩ := isSymmIdentity_2 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) maxLeMaxRightMap t₀ hLogInProof_6.neg
  obtain ⟨u₁, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := shift (M := M) maxLeMaxRightMap t₁ hLogInProof_6
  have ez := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ hLogInProof_6.neg
  rw [neg_neg] at ez
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [ez] at hz
  have hη : ∀ o, co M (T₁ + distBound_6 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [hNLeT_2, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← primrecGtUnpair] at ad
  rw [← wittVector] at hvImpl
  have hValuePos_3 := hc none
  clear primrecGtUnpair wittVector hNLeT_2 q₁ ez hc
  generalize co M T₁ (none, c none) = η at hη hValuePos_3
  generalize T₁ + distBound_6 g₁ S₁ = T at u₁ u4 hz hη ad hvImpl
  have hj : ∀ o x y, ∃ j, co M (T₀ + distBound_6 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (morSubalgebraEndGt T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + distBound_6 g₀ (-S₁)) i = co M (morSubalgebraEndGt T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = rtImpl (co M (morSubalgebraEndGt T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := hNeInProof _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [rtImpl, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := isAlgebraicAdjoin_2 h0 k4 (hn0Impl _ k1Impl)
  have z0 := valueNonneg_199 h0 az
  obtain ⟨axImpl, pxImpl⟩ := coordLeWithZero h1 az (hn0Impl _ u₀) hValuePos_3 hx
  obtain ⟨ar, pr⟩ := OptimalSubvarieties.ThetaValueBounds.I.algLeCard h1 az z0
  obtain ⟨ay, pyImpl⟩ := coordLeWithZero h1 ar (hn0Impl _ u₁) (inv_ne_zero hValuePos_3) hy
  obtain ⟨hAnalyticAtPiIffIdentity, pderivCMul⟩ := OptimalSubvarieties.ThetaValueBounds.I.algLeCard h1 ay (valueNonneg_199 h0 ay)
  have submatrixInProof : SubmoduleMatrixCondition k (co M (T₀ + distBound_6 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ hValuePos_3, e, e']; exact k4 j j'
  have ry : SubmoduleMatrixCondition k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero hValuePos_3), e, e']; exact div_mem (k4 _ _) (k4 _ _)
  obtain ⟨D, χ, D0Impl, D1, hχ, hL⟩ := ho L Y hEvalEqBy linearMapFstAdd
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D0Impl.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : Pt r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * ssImpl T).trace := ⟨_, rfl⟩
  have hIsSymmIdentity_2 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have uniformPointsIffValuationSubring : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [singleIdentity, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) uniformPointsIffValuationSubring
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have pairIdentity : matrixInProof_4 (algebraMapIdentity_5 1 (0 : OptimalSubvarieties.subringInProof_9 g₁ r ℤ)) = 0 := by ext i j; simp [matrixInProof_4, algebraMapIdentity_5]
  have step : ∀ (p : Fin r × Fin r) (K : snocLast), FiniteDimensional ℚ K → k ≤ K → ∃ K' : snocLast, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      AlgImpl ![1, ex (S₂ p.1 p.2 / 2)] ∧ sInfAlg ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (sInfAlg (rtImpl (co M T)) + 1) := by
    intro p K submoduleZMod_8 hXIdentity_3
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, submoduleZMod_8, hXIdentity_3 k3, fun i j => hXIdentity_3 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos uniformPointsIffValuationSubring))
      (sU.trans (Submodule.span_mono fun w ⟨w1Impl, Z, w2Impl, submoduleExpSym⟩ => ⟨w1Impl, Z, fun i j => (w2Impl i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), submoduleExpSym⟩))
      (fun w hw => by
        have := ad.2.2
        generalize ofRealIdentity (rankLeMinpoly T) = Jm at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, nInProof_4 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [pairIdentity, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have mvPolynomialSubring : intermediateFieldBound T (algebraMapIdentity_5 1 0) = ssImpl T := by
      rw [intermediateFieldBound, pairIdentity]; ext i j; simp [bkImpl, matrixInProof_12]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * intermediateFieldBound T (algebraMapIdentity_5 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.powEqI, mvPolynomialSubring, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have inlInr_2 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finiteDimensionalLeFinrank_4 K₁ inlInr_2 m₁
    have hAlgEqDivMem : AlgImpl ![1, ex (S₂ p.1 p.2 / 2)] := isAlgebraicAdjoin_2 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, hAlgEqDivMem, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ hAlgEqDivMem).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (valueNonneg_199 h0 hAlgEqDivMem) (Nat.one_le_cast.2 inlInr_2)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [valueNonneg_199 h0 hAnalyticAtPiIffIdentity]))))
  obtain ⟨K, submoduleZMod_8, hXIdentity_3, addSubmonoidInProof_2, toAffinePoint_10⟩ := differentialEqAevalAeval k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → elimAddCases g₀ r M → ℂ := fun p i => ex (fderivEqZero (finsuppAntidiagIffDegree i.1) p.1 * (S₂ p.1 p.2 * fderivEqZero (finsuppAntidiagIffDegree i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, fderivEqZero (finsuppAntidiagIffDegree i.1) j = 0 ∨ fderivEqZero (finsuppAntidiagIffDegree i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4]
      · simp only [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.oneIdentity]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.oneIdentity]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, isDedekindDomainHeightOneSpectrum⟩ := shift (M := M) maxLeMaxRightMap t₀ (hLogInProof_6.neg.add hIsSymmIdentity_2)
  have vAddRingChar : co M (T₀ + distBound_6 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + distBound_6 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [isDedekindDomainHeightOneSpectrum, (shift maxLeMaxRightMap t₀ hLogInProof_6.neg).2.2.2.2, B.fderivGtIdentity, add_div, B.addEqMul, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, fderivGt, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have hUnivEqMul_2 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, hLogInProof_6.neg.add hIsSymmIdentity_2, ?_, hXIdentity_3, addSubmonoidInProof_2.trans ?_, ⟨v₀, submoduleZMod_8, hXIdentity_3 k3, fun i j => ?_⟩, ?_⟩
  · have := (submoduleMatrix_6 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (ssImpl T) ((maxLeMaxRightMap g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [hUnivEqMul_2, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right uniformPointsIffValuationSubring (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, toAffinePoint_10 p hp]
    rw [vAddRingChar, mul_div_mul_comm]
    exact mul_mem (hXIdentity_3 (submatrixInProof i j)) (div_mem (m i) (m j))
  · rw [vAddRingChar]
    refine (residualByPow h1 axImpl (hn0Impl _ u₀) (fun p => (step p k k2Impl le_rfl).elim fun _ h => h.2) (fun _ _ => B.valueNeZero _) he
      Finset.univ).2.trans ?_
    have w1Impl : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w2Impl : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have submoduleExpSym := one_le_pow₀ (n := a) w1Impl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w2Impl (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w1Impl (Nat.le_add_left _ _)))) (by linarith))
    have submoduleInProof_20 := pderivCMul.trans (mul_le_mul_of_nonneg_left (pyImpl.trans pr) (Nat.cast_nonneg _))
    rw [hUnivEqMul_2, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at submoduleInProof_20
    generalize Fintype.card (elimAddCases g₁ r M) * Fintype.card (elimAddCases (g₀ + g₁) r M) = q at submoduleInProof_20 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at submoduleExpSym ⊢
    have hValuationEqMax : sInfAlg (rtImpl (co M T)) + 1 ≤ ((q : ℝ) + 1) * (sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hValuationEqMax (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans submoduleExpSym)),
      mul_le_mul_of_nonneg_right submoduleExpSym z0]

end OptimalSubvarieties.ProjectivizationRepTheory
