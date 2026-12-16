import P.SiegelModularVarieties.AnalyticZeroLoci.AlgebraicIndependentIffInjectiveInt
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialMonic
import P.SiegelModularVarieties.AnalyticZeroLoci.AnalyticAtBij

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H PureShimura.Z.subringInProof MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5 totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
theorem matrixMemMvPolynomial {κ ι : Type} [Fintype κ] {R : ℕ} (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    matrixInProof_9 (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := matrixInProof_151 (AckLeAckLtAckRightTheory.submoduleMemCard n c fun _ _ => AckLeAckLtAckRightTheory.matrixMvPolynomial_2 (K.P.starIdentity b) _) (AckLeAckLtAckRightTheory.powBoundUnfold b)
theorem genNeZero {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, totalDegreeEqAeval θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem oneLeCard_6 {D : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, totalDegreeEqAeval θ c p j ≠ 0) (h : ∀ j, ‖totalDegreeEqAeval θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, totalDegreeEqAeval θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * castSubsemiringDep D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have constantZeroImpl := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, totalDegreeEqAeval θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [totalDegreeEqAeval, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) constantZeroImpl
theorem algebraMapMemEval {h l r : ℝ} {a b c d : ℕ} (tendstoGtAtTop : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem matrixEqOne_4 {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨lIdentity (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), lIdentity (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    lIdentity (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem resultantLeLog {F : ℕ → ℕ} (g : submoduleCompletion F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ mvPolynomialPolynomial (casesZero F) R := by
  have : 2 ^ R ≤ casesZero F R := (finrankEqSubmodule (by omega) (by omega)).trans ((mulLePow_15 g (by omega) R).trans (matrixEqTrace (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [mvPolynomialPolynomial, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (matrixEqTrace g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem logHeightLeFinrank_2 (subMembership : SubringSubCondition) (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (f3Impl : ThetaFunctions.hscalarImpl) : YUConditionMatrixConditionCondition := by
  intro derivationEqTop subringAddBound aevalEqSpan mulEqPow_2 logHeightBound valuationBoundImage plus colOfRealNeZero ncardUniv D C c F R g polyInProof_5
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
  obtain ⟨hAckBound, sz, -⟩ := polyInProof_5.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, inlInProof, ind⟩ := derivationEqTop _ (totalDegreeEqAeval (C.θ 3) c₁ y) F^[60] (F^[9] R) (logLePow_3 hAckBound (matrixEqTrace g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (mulLePow_15 g (by omega) n).trans (matrixEqTrace (j := 1) g (by omega) n)
  have matrixInProof_11 : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := resultantLeLog g (hi'.trans (Nat.pow_le_pow_right two_pos matrixInProof_11))
  have hPowEqIdLeIterateOfIdLe : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (matrixEqTrace g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin hPowEqIdLeIterateOfIdLe
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact matrixEqTrace g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact monotoneSubmoduleCompletion g t j Y h) (up h')
  have ContainsSpecialLinearPtsCondition : Y = G 0 := hG 0
  have hMulLeMulOfNonnegRightIdentity : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [ContainsSpecialLinearPtsCondition] at pre hPowEqIdLeIterateOfIdLe
  have mvPolynomialInProof_154 : ∀ j, R ≤ G j := fun j => (matrixEqTrace g (Nat.zero_le 9) R).trans (hPowEqIdLeIterateOfIdLe.trans (up j.zero_le))
  have bG := fun j => logLePow_3 hAckBound (mvPolynomialInProof_154 j)
  have cr := fun j => matrixInProof_11.trans (mvPolynomialInProof_154 j)
  obtain ⟨_, _, _, l1, -⟩ := polyInProof_5.fin 1 one_pos
  have supportEqUpdate := wittVectorAddSubmonoid (colOfRealNeZero D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((matrixEqOne_4 le_rfl (Nat.zero_le R) le_rfl).1.trans (mulLePow_15 g (by omega) R))).trans
    ((matrixEqTrace (j := 2) g (by omega) R).trans hPowEqIdLeIterateOfIdLe))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := supportEqUpdate _ _ _ _ (mulEqPow_2 s _ η I _ (bG 1) (cr 1) pre _ inlInProof (indepInProof_15 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (b3Impl C).model.aevalIdentity_3 p₀ hp₀
  have gam_2 := T.card_le_univ.trans matrixInProof_11
  obtain ⟨τ, hOneBound_28, bsInProof⟩ := logHeightBound s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((matrixEqOne_4 (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.fderivIdentity subringAddBound (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨matrixInProof_151 (matrixMemMvPolynomial (bG 0) (cr 0) id (gam_2.trans (mvPolynomialInProof_154 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using genNeZero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.ForAllDataInProof.mvPolynomialEqT _ _ _ (bG 1) (cr 1) supportEqUpdate).2.2 τ (fun z a => hOneBound_28 z (zMemAlgebraicNumbers a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have specOfHom_2 : ∏ j ∈ T, totalDegreeEqAeval (C.θ 3) c₁ p' j = τ (∏ j ∈ T, totalDegreeEqAeval (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := oneLeCard_6 hT n' (specOfHom_2.trans_ne ((map_ne_zero τ).2 (genNeZero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact bsInProof (.inl j)) (by
    rw [specOfHom_2, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using bsInProof (.inr ()))
  obtain ⟨γ, hγ, smImpl⟩ := (polyInProof_5.con p' hp').2
  have pr := arithmeticActionInProof_2 (b3Impl C) hγ hp'
  have e1 : idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ (arithmeticAction γ p')) = idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ p₀) := by
    rw [show totalDegreeEqAeval (C.θ 3) c₁ (arithmeticAction γ p') = totalDegreeEqAeval (C.θ 3) c₁ p' from funext (mulDivMulLeftMulNeZeroIffLeftEq pr c₁), e', algebraicNumbersIdentity_6 τ hOneBound_28]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((matrixEqOne_4 (finrankEqSubmodule (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((gam_2.trans (mvPolynomialInProof_154 2)).trans (rBound_3 1 _))
    (by omega))) ((mvPolynomialInProof_154 2).trans ((rBound_3 1 _).trans (rBound_3 1 _))) le_rfl).2.1.trans_eq (by rw [addIdentity_20, addIdentity_20])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, addSubgroupInProof, p0, hAddSubgroupPlus⟩ := plus D C c F R g polyInProof_5 _ (addSubgroupMembership hγ hp') c₁ s (G 3) I ((parNeZero pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left smImpl (by positivity))))
    (pre.subringLinearMap e1).linearIndependentMemSubmodule
  replace addSubgroupInProof := addSubgroupInProof.mono hPowEqIdLeIterateOfIdLe
  replace pre := pre.subringLinearMap (e2.trans e1)
  obtain ⟨L, A0Impl⟩ := addSubgroupInProof.lv
  have hMapRingHomIdentity_2 := fun x => PureShimura.Z.valuationSubringInProof.subringMembershipIdentity_2 (c₀ := c₀) A0Impl c₁ x
  have equivRefl : (subringMembership C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = totalDegreeEqAeval (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (hMapRingHomIdentity_2 p)
  have pm : submoduleInProof_22 (G 2) (subringMembership C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [submoduleInProof_22, equivRefl]
    exact ⟨pre.1, fun j => (subringAddBound s _ _ I _ (bG 1) (cr 1) pre _ (nBound_3 ((colOfRealNeZero D C _ _ _ _ (bG 0) addSubgroupInProof c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := addSubgroupInProof.sz.1
  have countableMvPolynomial : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (matrixEqOne_4 (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (PureShimura.Z.valuationSubringInProof.baseInProof_5 L C).model.aevalIdentity_3 p hp
  obtain ⟨y', y1Impl, y2, hRLeY⟩ := pm.ext subringAddBound (bG 2) (countableMvPolynomial.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨matrixInProof_151 (matrixMemMvPolynomial (bG 1) countableMvPolynomial _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact genNeZero t1 p0⟩) aevalEqSpan (K.P.starIdentity (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := totalDegreeEqAeval (C.θ 3) c₁ y) (by rw [hMapRingHomIdentity_2, Yv, e2.trans e1]; exact inlInProof) (indepInProof_15 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (subMembership D C M _ 𝒜 c₀ L p hp p0).1 y' y1Impl ⟨T', hT', by simpa only [map_prod, eval_X] using hRLeY ()⟩
  have maxInProof := (hMapRingHomIdentity_2 x).symm.trans y2
  obtain ⟨k', _, k1Impl, k2Impl, k3⟩ := ncardUniv D C _ M a 𝒜 (bG 20) (addSubgroupInProof.mono (up (by omega))) y k r hi hr x hx (lamInProof_9 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun maxInProof c₁).symm.trans (by rw [totalDegreeEqAeval, u, div_zero])))) (congrFun maxInProof)) c₀
  have tendstoGtAtTop : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, hAddSubgroupPlus⟩ := hAddSubgroupPlus
  have key := valuationBoundImage s _ _ _ _ (bG 13) (countableMvPolynomial.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, k1Impl j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (hMapRingHomIdentity_2 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (matrixEqOne_4 (mvPolynomialInProof_154 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq hMulLeMulOfNonnegRightIdentity), hAddSubgroupPlus⟩ y1Impl (indepIff_2.2 (by
        rw [← y2] at ind; exact indepInProof_15 ind (st 8 13 (by omega) (by omega)))) fun z a => k2Impl z (impOfNatLe a (st 7 13 (by omega) le_rfl))
  exact PureShimura.Z.TotalDegreeCondition.existsMvPolynomialMonic h0 f3Impl hi n₁ (by positivity) (algebraMapMemEval tendstoGtAtTop ((congrArg sInfAlg y2).ge.trans key) k3
    (((matrixEqOne_4 (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end PureShimuraBounds.Z
