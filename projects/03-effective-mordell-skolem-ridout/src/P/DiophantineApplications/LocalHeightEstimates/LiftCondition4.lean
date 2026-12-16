module
public import P.DiophantineApplications.LocalHeightEstimates.LogBound
public import P.DiophantineApplications.LocalHeightEstimates.MatrixNeZero

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Finset

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem valueNonpos_29 {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private theorem hNonneg_2 {t y f : K} {g : ℕ} {H : ℝ} (h : InlCondition F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, coeffInProof_56, -, -⟩ := h
  have := coeffInProof_56 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem inlCondition_35 (t y : K) : InlCondition F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => valueNonpos_29 ?_,
    fun j => valueNonpos_29 ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem inlCondition_29 (t y : K) : InlCondition F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => valueNonpos_29 ?_,
    fun j => valueNonpos_29 ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem inlCondition_4 {t y f : K} {g j : ℕ} {H : ℝ} (h : InlCondition F t y g H f) (hj : j ≤ g) :
    InlCondition F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := hNonneg_2 h
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, hBd.trans (by omega), fun i l => ?_, coeffInProof_57, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact coeffInProof_56 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem aevalMemAdjoin (O : pointsImpl F K) {t : K} (hOMembership_3 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem hOMembership_3 n)

omit [NumberField F] in
private theorem eval₂_mem (O : pointsImpl F K) {t y : K} (hOMembership_3 : t ∈ O.1) (hyO : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (aevalMemAdjoin O hOMembership_3 c) (O.1.pow_mem hyO n)

private theorem fMembership_29 (hV : DerivationValuationCondition) {t y f : K} {g : ℕ} {H : ℝ} (h : InlCondition F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ InlCondition F t y g H b ∧
      ∀ O : pointsImpl F K, t ∈ O.1 → y ∈ O.1 → valueImpl O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := hNonneg_2 h
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  have hBDistinct : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, hBDistinct, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [hBd]
  · rw [coeff_C]; split_ifs
    · exact coeffInProof_57 l
    · rw [coeff_zero, AbcStatement.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (valueNonpos_29 (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O hOMembership_3 hyO hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ hBDistinct]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O hOMembership_3 hyO A)

end PairFilterLogUpdateCommData

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem mulDistinct (hV : DerivationValuationCondition) (O : pointsImpl F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    valueImpl O (a * b) = valueImpl O a * valueImpl O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem valueEqAeval_3 (hV : DerivationValuationCondition) (O : pointsImpl F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (hb0Impl : valueImpl O b ≠ 0) : b⁻¹ ∈ O.1 ∧ valueImpl O (a / b) = valueImpl O a / valueImpl O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have hbiImpl : b⁻¹ ∈ O.1 := hinv b hb0Impl
  refine ⟨hbiImpl, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply hb0Impl
    simpa using hc 0
  have hv1 : valueImpl O (1 : K) = 1 := by simpa using hc 1
  have h1 := mulDistinct hV O hb hbiImpl
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, mulDistinct hV O ha hbiImpl, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem encardLeCard_2 {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem detLeCard_4 {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem addLePow_207 (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, hclos, -⟩ := hAlgebraMapIdentity_8 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, h6Impl⟩ := hclos i b x y hx hy
    exact ⟨h1, h2, h3, h6Impl⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem finsuppLeCard (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := addLePow_207 hAlgebraMapIdentity_8 hG g
  have g0Impl : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) g0Impl
  have a1 : G g ≤ G^[1] g := (cl 0 g g g0Impl g0Impl).2.2.2
  have hPowEqLeTrans_40 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have hPowEqAddMem_4 : 2 * g ≤ G^[2] g := (cl 1 2 g hPowEqLeTrans_40 g1).2.1
  have hPowEqMul_13 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g hPowEqAddMem_4 (up 0 2 g (by norm_num) g0Impl)).2.1
  have a4Impl : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ hPowEqMul_13 (up 2 3 _ (by norm_num) hPowEqAddMem_4)).2.1
  have ackBound_2 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ hPowEqAddMem_4 hPowEqAddMem_4).2.2.2
  have phiInProof : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ ackBound_2 ackBound_2).2.2.2
  have ackBound_3 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ phiInProof phiInProof).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have s3Impl : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) a4Impl)).1
  have s4Impl : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ s3Impl (up 3 8 _ (by norm_num) ackBound_2)).1
  have cardGt : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ s4Impl (up 5 9 _ (by norm_num) ackBound_3)).1
  have synthInstanceCheckSynthOrder := (cl 10 _ _ cardGt (up 5 10 _ (by norm_num) ackBound_3)).1
  exact (up 11 99 _ (by norm_num) synthInstanceCheckSynthOrder).trans (hG' g)

private theorem logBound_5 (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := addLePow_207 hAlgebraMapIdentity_8 hG g
  have g0Impl : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) g0Impl
  have a1 : G g ≤ G^[1] g := (cl 0 g g g0Impl g0Impl).2.2.2
  have hPowEqLeTrans_40 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have wittVector_7 : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have uEqPow : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have hPowEqAddMem_4 : 2 * g ≤ G^[2] g := (cl 1 2 g hPowEqLeTrans_40 g1).2.1
  have ackBound_2 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ hPowEqAddMem_4 hPowEqAddMem_4).2.2.2
  have phiInProof : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ ackBound_2 ackBound_2).2.2.2
  have ackBound_3 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ phiInProof phiInProof).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) hPowEqLeTrans_40) ackBound_3).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) wittVector_7) ackBound_2).1
  have c3Impl : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ phiInProof c2).2.1
  have ofNatCond : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) hPowEqLeTrans_40)
      c3Impl).1
  have ofNatCond_2 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ ofNatCond (up 1 6 _ (by norm_num) a1)).1
  have dvdRflAlg : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 uEqPow).2.2.1
  have dvdRflMk : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ ofNatCond_2 (up 2 7 _ (by norm_num) dvdRflAlg)).1
  have htFinrankBound := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) dvdRflMk).2.1
  exact (up 9 99 _ (by norm_num) htFinrankBound).trans (hG' g)

private theorem hGHliftLe (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := addLePow_207 hAlgebraMapIdentity_8 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section MatrixSpanCondition
variable {L F : Type} [Field L] [Field F]

private theorem valuationEqOne (z : PointImpl L F) : z.val 1 = 1 := by
  simp only [PointImpl.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem algebraMapInProof_2 (z : PointImpl L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [PointImpl.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem eqOrNeInvZeroEq (z : PointImpl L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← algebraMapInProof_2 z hx hx', mul_inv_cancel₀ h0, valuationEqOne]
  exact eq_inv_of_mul_eq_one_right h

private theorem mvPolynomialIdentity_17 (z : PointImpl L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, algebraMapInProof_2 z hx hy', eqOrNeInvZeroEq z hy hy' h0, div_eq_mul_inv]

end MatrixSpanCondition

theorem liftCondition_107 : LiftCondition_121 := by
  classical
  intro hAlgebraMapIdentity_8 hV hspanImpl G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.aevalEqAlgebraMap
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have memSpanPair : 0 ≤ H₀ := by
    have h0 : 0 ≤ height P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_2 _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := hAlgebraMapIdentity_8 G hlift.1
  obtain ⟨hli, -, hgleImpl, -, -⟩ := hspanImpl F K 𝓑
  have hcard2 : 1 < Fintype.card 𝓑.CardCarrier := lt_of_lt_of_le (by norm_num) (hgen.trans hgleImpl)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card hcard2
  have hCircleMapNeNormZero : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ hCircleMapNeNormZero, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have hDr : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := valueNeZero_318 hK 𝓑.D 𝓑.hOneIdentity hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans hgleImpl).trans hS.card_le
  have hInlConditionIdentity_3 : ∀ a, InlCondition F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    inlCondition_4 (hS.basis a.1).2 (by have := a.2.isLt; have := hS.cardBound_5 a.1; omega)
  have hInlConditionIdentity_2 : InlCondition F 𝓑.t y (2 * g) H₀ 𝓑.t := inlCondition (inlCondition_35 _ _) (by omega) memSpanPair
  have hLevelMapEqBy : InlCondition F 𝓑.t y (2 * g) H₀ y := inlCondition (inlCondition_29 _ _) (by omega) memSpanPair
  have hdegImpl : ∀ n, g ≤ n → DegreeLe P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.hOneIdentity (hdegImpl n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have hOneBound_47 : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have hAlgebraMapSubalgebraEnd : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : InlCondition F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (hInlConditionIdentity_3 a₀) (hInlConditionIdentity_3 a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have hrrImpl : InlCondition F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (inlCondition (hInlConditionIdentity_3 a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have hMonoIdentity_6 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      hAlgebraMapSubalgebraEnd)
  have hEt := (hMonoIdentity_6.2 _ _ hrrImpl (inlCondition hInlConditionIdentity_2 (hg₂.trans hg₃) (hH₂.trans hAlgebraMapSubalgebraEnd))).2.2 hDr
  have hValueEqZero_43 := (hMonoIdentity_6.2 _ _ hrrImpl (inlCondition hLevelMapEqBy (hg₂.trans hg₃) (hH₂.trans hAlgebraMapSubalgebraEnd))).2.2 hDr
  have dependsOnInProof_13 := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (hInlConditionIdentity_3 a₀) (hInlConditionIdentity_3 a₀)).2.1 hCircleMapNeNormZero
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose hMonoIdentity_23 fMembershipBasis fMembershipBasis_4 fMembershipBasis_5 using fun l => fMembership_29 hV (hS.basis l).1 𝓑.transcendental
  choose valuationLePow hbd0 fMembershipBasis_2 fMembershipBasis_3 using fun l => fMembership_29 hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, powerSeriesCoeff_13, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with hmonoInProof_3
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with encardInProof_12
  let B₁ : Set (pointsImpl F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (pointsImpl F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | valueImpl O (hMonoIdentity_23 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) < ht (valueImpl O (hMonoIdentity_23 l))}
  let B₃ : Set (pointsImpl F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | valueImpl O (valuationLePow l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) < ht (valueImpl O (valuationLePow l))}
  let B₄ : Set (pointsImpl F K) := {O | Δ.eval (valueImpl O 𝓑.t) = 0}
  let pointsValue_2 : Set (pointsImpl F K) := {O | valueImpl O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) < ht (valueImpl O (𝓑.s a₀))}
  let pointsValue : Set (pointsImpl F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (valueImpl O r')) < ht (valueImpl O 𝓑.t)}
  let pointsValue_3 : Set (pointsImpl F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (valueImpl O r')) < ht (valueImpl O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (encardLeCard_2 _ _ _ fun l _ => (hR₁.2 _ _ (fMembershipBasis_4 l) (fMembershipBasis_4 l)).2.1 (fMembershipBasis l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (encardLeCard_2 _ _ _ fun l _ => (hR₁.2 _ _ (fMembershipBasis_2 l) (fMembershipBasis_2 l)).2.1 (hbd0 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c} := by
      intro O hO
      have hO' : Δ.eval (valueImpl O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (MatrixIsSymmHermiteHermiteData.matrixNeZero_13 𝓑)).2
          hO')) rfl
    have hNatDegreeEqBy_27 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := detLeCard_4 (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.hTableLeAdd l l' 0 h0
          have h2 := hS.cardBound_5 l
          have h3 := hS.cardBound_5 l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hNatDegreeEqBy_27)
    refine (Set.encard_le_encard hsub).trans ((encardLeCard_2 _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have hAddIdentity_14 : pointsValue_2.encard ≤ G (2 * g) := dependsOnInProof_13
  have hValueNeZero_19 : pointsValue.encard ≤ G g₃ := hEt
  have hAddIdentity_58 : pointsValue_3.encard ≤ G g₃ := hValueEqZero_43
  have hself := hGHliftLe hAlgebraMapIdentity_8 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ pointsValue_2 ∪ pointsValue ∪ pointsValue_3, hcard.trans hself, fun u hu => ⟨(powerSeriesCoeff_13 u hu).1,
    inlCondition (powerSeriesCoeff_13 u hu).2 hself (mul_le_mul_of_nonneg_right (by exact_mod_cast hself) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hself) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (pointsImpl F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (finsuppLeCard hAlgebraMapIdentity_8 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        hAddIdentity_14) hValueNeZero_19) hAddIdentity_58
  · intro L _ _ D ι z O S' E hO hzO hzcImpl hD hAlgebraMapEqBy_19 hValueDistinct_2 hS' hE finsuppSingle_53
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Impl⟩, h7⟩ := hO
    obtain ⟨hOMembership_3, hyO, hMem_2⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have hAddIdentity_23 : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      fMembershipBasis_5 l O hOMembership_3 hyO fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have aevalDerivative_7 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      fMembershipBasis_3 l O hOMembership_3 hyO fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have hAevalEqArithmetic : Δ.eval (valueImpl O 𝓑.t) ≠ 0 := h4
    have hValueNeInl : valueImpl O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have hValueEqNotLt : ht (valueImpl O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (valueImpl O r')) := not_lt.1 h6Impl
    have hValueEqNotLt_2 : ht (valueImpl O y) ≤ G g₃ * (1 + H₃ + ht (valueImpl O r')) := not_lt.1 h7
    have hSMemO : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem hOMembership_3 _) (aevalDerivative_7 _)
    have hAIdentity_2 : MvPolynomialLenData 𝓑 y (ht (valueImpl O 𝓑.t) + ht (valueImpl O y) + ∑ l, ht (valueImpl O (𝓑.ω l)) +
        ∑ l, ht (valueImpl O (𝓑.dual l))) O := by
      have hValueNeZero_18 : 0 ≤ ∑ l, ht (valueImpl O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
      have hd0Impl : 0 ≤ ∑ l, ht (valueImpl O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
      have ht0Impl := valueNonneg_2 (valueImpl O 𝓑.t)
      have hy0 := valueNonneg_2 (valueImpl O y)
      refine ⟨hMem_2, hAevalEqArithmetic, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨hOMembership_3, by linarith⟩
      · exact ⟨hyO, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (valueImpl O (𝓑.ω l))) (fun _ _ => valueNonneg_2 _)
          (Finset.mem_univ l)
        exact ⟨hAddIdentity_23 l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (valueImpl O (𝓑.dual l))) (fun _ _ => valueNonneg_2
          _)
          (Finset.mem_univ l)
        exact ⟨aevalDerivative_7 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, valueImpl O (𝓑.D u / u) = valueImpl O (𝓑.D u) / valueImpl O u := fun u hu =>
      (valueEqAeval_3 hV O (hValueDistinct_2 u hu).2.1 (hValueDistinct_2 u hu).1 (hValueDistinct_2 u hu).2.2).2
    have hDetDistinct : valueImpl O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ hAIdentity_2 fun u hu => (hValueDistinct_2 u hu).2.2
    have infinitePlaceInProof_41 := logBound_340 Ξ (fun u => valueImpl O (𝓑.D u) / valueImpl O u) (fun u w => w
        (valueImpl O u) = 1)
      (x₁ := valueImpl O (𝓑.s a₁)) hValueNeInl S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν hLogHeightEqSumNonneg => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν hLogHeightEqSumNonneg
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have hZcLeLog_2 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = valueImpl O (𝓑.D u) / valueImpl O u := by
          intro u hu
          obtain ⟨hUMemO, hMemUnionRightIdentity, hu0⟩ := hValueDistinct_2 u hu
          have e1 := hzO u hUMemO
          have e2 := hzO _ hMemUnionRightIdentity
          have hUNeDivNeZero : u ≠ 0 := fun h => hu0 (by rw [h, hDetDistinct])
          have hAlgebraMapNeRoot : ι u ≠ 0 := (map_ne_zero ι).2 hUNeDivNeZero
          rw [hD u, mvPolynomialIdentity_17 z e2.1 e1.1 (hAlgebraMapEqBy_19 _ e1.1 (by rw [e1.2]; exact hu0)) hAlgebraMapNeRoot, e1.2, e2.2]
        have hsmImpl := finsuppSingle_53 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(hzcImpl c).2] at this
              exact this.le
            rw [(hzO _ (hValueDistinct_2 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at hsmImpl
        convert hsmImpl using 2 <;> funext v
        · exact (hZcLeLog_2 _ (ha v)).symm
        · exact (hZcLeLog_2 _ (hb v)).symm)
    have hrv : valueImpl O r' = valueImpl O (𝓑.s a₁) / valueImpl O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (valueEqAeval_3 hV O (hSMemO a₁) (hSMemO a₀) hValueNeInl).2
    have inlInr : (0 : ℝ) ≤ G g := by positivity
    have hLogIdentity_10 : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg inlInr (by
                linarith))
    have differentiableOnEqExp : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have hIsIntegralEqPolynomial : ht (valueImpl O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_10 inlInr]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast logBound_5 hAlgebraMapIdentity_8 hlift g
    have hEncard : (0 : ℝ) ≤ g₃ := by positivity
    have hPolynomialDistinct_10 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have hA0Impl : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (valueImpl O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [encardInProof_12]
      nlinarith [mul_nonneg hEncard memSpanPair, mul_nonneg hEncard hE, mul_nonneg (mul_nonneg hEncard hPolynomialDistinct_10) hE,
        mul_nonneg inlInr memSpanPair, mul_nonneg inlInr hE, mul_nonneg (pow_nonneg inlInr 3) hE]
    calc ht (valueImpl O 𝓑.t) + ht (valueImpl O y) ≤ 2 * G g₃ * (1 + H₃ + ht (valueImpl O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end Corollaries.Curves
