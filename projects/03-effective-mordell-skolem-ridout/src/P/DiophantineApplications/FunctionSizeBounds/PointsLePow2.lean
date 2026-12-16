module
public import P.DiophantineApplications.FunctionSizeBounds.PointsLePow
public import P.DiophantineApplications.FunctionSizeBounds.SumMonomial
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomialDistinct

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalCardAntidiagonalTheory
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma transcendentalInProof_39 {D : Derivation F K K} {a : K} (hDa : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 hDa) h2.symm

lemma powBoundInProof_1954 (hG : ValuationCondition G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (iterateSuccPos G hG).2.2.2.1 i j b b hij le_rfl

lemma addLePow_242 (hG : ValuationCondition G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (iterateSuccPos G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma smallLePow (hG : ValuationCondition G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((iterateSuccPos G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma evalEvalEqEvalRingHom (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma addBound_757 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := logBound_39 hc hx
  have hM0Impl : 0 ≤ M := (valueNonneg_18 _).trans (hM 0)
  have differentiableOnEqExp : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' hM0Impl]

lemma evalLePow_10 {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := natDegreeCZeroLe hq hh h0
  have h1 := evalEvalLeLog hS x 0
  rw [evalEval_C, leAntisymmValueNonnegEq.1] at h1
  have hx := valueNonneg_18 x
  have differentiableOnEqExp : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have e3Impl : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have e4 : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right e3Impl hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have a4Impl : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma inlConditionAlgebraMap_5 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    InlCondition F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [leAntisymmValueNonnegEq.1]; exact hH
    · rw [coeff_zero, leAntisymmValueNonnegEq.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [leAntisymmValueNonnegEq.2]; exact hH
    · rw [leAntisymmValueNonnegEq.1]; exact hH
  · simp

lemma valueIdentity_49 (hV : DerivationValuationCondition) {O : pointsImpl F K} {f : K} (hf : f ∈ O.1) (c : F) :
    valueImpl O (f + algebraMap F K c) = valueImpl O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hOneBound_27 : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, hOneBound_27⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma valueEqZero_1428 {O : pointsImpl F K} {f : K} (hf : f ∉ O.1) : valueImpl O f = 0 := by
  simp [valueImpl, hf]


lemma pointsLePow_2 (hV : DerivationValuationCondition) (hG : ValuationCondition G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : IsModel P t y) (hP : DegreeLe P g) (coeffInProof_61 : height P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : InlCondition F t y g H a) (hb : InlCondition F t y g H b) (hDa : D a ≠ 0) :
    {O : pointsImpl F K | G^[20] g * (1 + H + ht (valueImpl O a)) < ht (valueImpl O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (heightNonneg_3 P 0 0).1.trans coeffInProof_61
  have htrImpl := transcendentalInProof_39 hDa
  have ha0 : a ≠ 0 := fun h => htrImpl (h ▸ isAlgebraic_zero)
  have hDetDistinct : ∀ O : pointsImpl F K, valueImpl O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => powBoundInProof_1954 hG g h
  have hMatrixIdentity_2 : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have s3Impl : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => smallLePow hG g hx
  have continuousLinearMapInProof : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases hb0Impl : b = 0
  · subst hb0Impl
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, hDetDistinct, leAntisymmValueNonnegEq.1] at hO
    have := valueNonneg_18 (valueImpl O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (hMatrixIdentity_2 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := IdealMvPolynomialCutMoveData.adjoinIntegralClosure hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have hLeadingCoeffNeLeadingCoeffNeZero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, hXIdentity_4, hEncardUnionLe_3, hSubmoduleMatrixIdentity_7⟩ := mvPolynomialDistinct_16 hG hM hP coeffInProof_61 ha htrImpl
  obtain ⟨i0, hi0Impl⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact hXIdentity_4 (Polynomial.ext fun n => by simp [h n])
  set MatrixIntermediateFieldCondition_2 := G^[3] g with frameInProof_9
  set evalNeEvalEval := G^[6] g with toAffineInProof_5
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set MatrixMulApplyCondition : Set (pointsImpl F K) := {O | valueImpl O b = 0 ∨
    evalNeEvalEval * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O b)} with hEb
  set Za : Set (pointsImpl F K) := {O | valueImpl O a = 0 ∨
    evalNeEvalEval * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O a)} with hAlgebraMapEqBy
  set Ti : Set (pointsImpl F K) := {O | t ∉ O.1} with hTi
  set submoduleInProof_33 : Set (pointsImpl F K) := {O | P.leadingCoeff.eval (valueImpl O t) = 0} with locInProof_62
  set ZcImpl : F → Set (pointsImpl F K) := fun c => {O | valueImpl O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : pointsImpl F K | G^[20] g * (1 + H + ht (valueImpl O a)) < ht (valueImpl O b)} ⊆
      MatrixMulApplyCondition ∪ Za ∪ Ti ∪ submoduleInProof_33 ∪ ⋃ c ∈ S, ZcImpl c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨hEncardUnionLe_6, hEncardUnionLe_8⟩, hTO⟩, hEncardUnionLe_7⟩, hUO⟩ := hn
    simp only [hEb, hAlgebraMapEqBy, hTi, locInProof_62, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hEncardUnionLe_6 hEncardUnionLe_8 hTO hEncardUnionLe_7
    have hyO := yMembership_11 hV hM hTO hEncardUnionLe_7
    have haO : a ∈ O.1 := by
      by_contra h; exact hEncardUnionLe_8.1 (valueEqZero_1428 h)
    have hψ : (Ψ.coeff i0).eval (valueImpl O a) ≠ 0 := by
      intro h0; apply hUO; rw [Set.mem_iUnion₂]
      refine ⟨valueImpl O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots hi0Impl]; exact h0
      · show valueImpl O (a + algebraMap F K (-(valueImpl O a))) = 0
        rw [valueIdentity_49 hV haO]; ring
    have hrel := (mvPolynomialEqEvalEval hV haO hTO Ψ).2
    rw [hSubmoduleMatrixIdentity_7, hDetDistinct] at hrel
    have hc0 : Ψ.map (evalRingHom (valueImpl O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (valueImpl O a))).eval (valueImpl O t) = 0 := by
      rw [← evalEvalEqEvalRingHom]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (valueImpl O a))).natDegree ≤ MatrixIntermediateFieldCondition_2 := natDegree_map_le.trans hEncardUnionLe_3.1.1
    have hAddEqMulNonneg_11 : (0 : ℝ) ≤ MatrixIntermediateFieldCondition_2 * (1 + H) := mul_nonneg (hMatrixIdentity_2 3) (by linarith)
    have hvt := addBound_757 hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact evalLePow_10 (hEncardUnionLe_3.1.2 i) (fun j => hEncardUnionLe_3.2 i j) hAddEqMulNonneg_11 _)
    have primeInProof_32 : mvPolynomialInProof_21 t y P = 0 := hM.root
    have hEncardUnionLe := (mvPolynomialEqEvalEval hV hTO hyO P).2
    rw [primeInProof_32, hDetDistinct] at hEncardUnionLe
    have hEvalRingHomDistinct : P.map (evalRingHom (valueImpl O t)) ≠ 0 := fun h => hEncardUnionLe_7 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have hEvalRingHomIdentity : (P.map (evalRingHom (valueImpl O t))).eval (valueImpl O y) = 0 := by
      rw [← evalEvalEqEvalRingHom]; exact hEncardUnionLe.symm
    have hvy := addBound_757 hEvalRingHomDistinct hEvalRingHomIdentity (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact evalLePow_10 (hP.2 i) (fun j => (heightNonneg_3 P i j).2.trans coeffInProof_61) hH _)
    have hvb := hEncardUnionLe_6.2
    set X := 1 + H + ht (valueImpl O a) with hX
    have hva := valueNonneg_18 (valueImpl O a)
    have hValuationDistinct_18 := valueNonneg_18 (valueImpl O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (MatrixIntermediateFieldCondition_2 : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [hMatrixIdentity_2 3]
    have i1Impl : 1 + (MatrixIntermediateFieldCondition_2 : ℝ) * (1 + H) + ht (valueImpl O a) ≤ e * X := by
      have := mul_nonneg (hMatrixIdentity_2 3) hva; rw [he, hX]; nlinarith
    have i2Impl : 2 * e ^ 3 * (1 + (MatrixIntermediateFieldCondition_2 : ℝ) * (1 + H) + ht (valueImpl O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have i3Impl : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have hInlEqBy_5 : ht (valueImpl O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (MatrixIntermediateFieldCondition_2 : ℝ) * (1 + H) + ht (valueImpl O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have j1Impl : 1 + H + ht (valueImpl O t) ≤ U := by rw [hU]; nlinarith
    have e5 : 0 ≤ e ^ 5 := by positivity
    have extInProof : 1 ≤ U := by rw [hU]; nlinarith
    have j2Impl : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) extInProof
    have hValueEqBy_3 : ht (valueImpl O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (valueImpl O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (valueImpl O b) ≤ (evalNeEvalEval : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (evalNeEvalEval : ℝ) * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) := hvb
        _ ≤ (evalNeEvalEval : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : evalNeEvalEval * (1 + 3 * (MatrixIntermediateFieldCondition_2 + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (MatrixIntermediateFieldCondition_2 + 1) ^ 5)) ≤ G^[20] g := by
      have a4Impl := (addLePow_242 hG (le_refl MatrixIntermediateFieldCondition_2) (s3Impl (x := 1) (by norm_num))).1
      have ackBound_2 := (addLePow_242 hG a4Impl ((s3Impl (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have ackBound_3 := (addLePow_242 hG ((s3Impl (x := 3) (by norm_num)).trans (mono (by norm_num))) ackBound_2).2.1
      have a7 := (addLePow_242 hG ((s3Impl (x := 1) (by norm_num)).trans (mono (by norm_num))) ackBound_3).1
      have b4Impl := (addLePow_242 hG continuousLinearMapInProof (s3Impl (x := 1) (by norm_num))).1
      have pointSubmoduleLePow := (addLePow_242 hG b4Impl ((s3Impl (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have phiInProof := (addLePow_242 hG ((s3Impl (x := 3) (by norm_num)).trans (mono (by norm_num))) pointSubmoduleLePow).2.1
      have aclInProof := (addLePow_242 hG (phiInProof.trans (mono (by norm_num))) a7).2.1
      have mkHu := (addLePow_242 hG (a7.trans (mono (by norm_num))) aclInProof).1
      have hZModIdentity_16 := (addLePow_242 hG (mono (i := 6) (j := 9) (by norm_num)) mkHu).2.1
      exact hZModIdentity_16.trans (mono (by norm_num))
    have hPowEqBy_577 : ((evalNeEvalEval : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (valueImpl O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right hPowEqBy_577 (by linarith))
    linarith
  have hDerivativeIdentity_2 : g ≤ G g := ((iterateSuccPos G hG).1 g).le
  have cUImpl : ∀ c ∈ S, (ZcImpl c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with expInProof_149
    have hc1 : 0 ≤ ht (-c) := valueNonneg_18 _
    have hByIdentity_9 : 0 ≤ H1 := by linarith
    have hrep := repIdentity_2 hG hByIdentity_9 (inlCondition ha le_rfl (by linarith))
      (inlConditionAlgebraMap_5 (t := t) (y := y) (g := g) hByIdentity_9 (-c) (by linarith))
    have hNeInProof : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply htrImpl
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have hG1Impl : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((iterateSuccPos G hG).1 g))
    have hHeightIdentity_14 : height P ≤ G g * (1 + H1) := by nlinarith
    have := pointsLePow hV hG hM ⟨hP.1.trans hDerivativeIdentity_2, fun i => (hP.2 i).trans hDerivativeIdentity_2⟩ hHeightIdentity_14
      hrep hNeInProof
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have hLdNonneg : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hEncardIdentity : MatrixMulApplyCondition.encard ≤ evalNeEvalEval := pointsLePow hV hG hM hP coeffInProof_61 hb hb0Impl
  have hEncardIdentity_2 : Za.encard ≤ evalNeEvalEval := pointsLePow hV hG hM hP coeffInProof_61 ha ha0
  have hEncardEqTranscendental : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := pointsLeFinrank hV hM.transcendental hfin
  have hSubmoduleIdentity_145 : submoduleInProof_33.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    pointsLeNatDegree hV hM.transcendental hfin hLeadingCoeffNeLeadingCoeffNeZero
  have hEncardEqBy_6 : (⋃ c ∈ S, ZcImpl c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S ZcImpl).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ cUImpl).trans ?_
    simp [nsmul_eq_mul]
  have hRootsIdentity : S.card ≤ MatrixIntermediateFieldCondition_2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hEncardUnionLe_3.1.2 i0))
  have u1 := Set.encard_union_le MatrixMulApplyCondition Za
  have primrecGtUnpair := Set.encard_union_le (MatrixMulApplyCondition ∪ Za) Ti
  have wittVector := Set.encard_union_le (MatrixMulApplyCondition ∪ Za ∪ Ti) submoduleInProof_33
  have u4 := Set.encard_union_le (MatrixMulApplyCondition ∪ Za ∪ Ti ∪ submoduleInProof_33) (⋃ c ∈ S, ZcImpl c)
  have total : (MatrixMulApplyCondition ∪ Za ∪ Ti ∪ submoduleInProof_33 ∪ ⋃ c ∈ S, ZcImpl c).encard ≤ ((evalNeEvalEval + evalNeEvalEval + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (wittVector.trans (add_le_add (primrecGtUnpair.trans (add_le_add
      (u1.trans (add_le_add hEncardIdentity hEncardIdentity_2)) hEncardEqTranscendental)) hSubmoduleIdentity_145)) hEncardEqBy_6)
  have t1 := (addLePow_242 hG (le_refl evalNeEvalEval) (le_refl evalNeEvalEval)).1
  have t2 := (addLePow_242 hG (s3Impl (x := 2) (by norm_num)) (hn.trans continuousLinearMapInProof)).2.1
  have t3Impl := (addLePow_242 hG ((hLdNonneg.trans continuousLinearMapInProof).trans (mono (by norm_num))) t2).2.1
  have univPiFinset := (addLePow_242 hG (hRootsIdentity.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have ltOfLeOfNeSubAddCancel := (addLePow_242 hG t1 (t2.trans (mono (by norm_num)))).1
  have powBoundInProof_10 := (addLePow_242 hG ltOfLeOfNeSubAddCancel (t3Impl.trans (mono (by norm_num)))).1
  have submoduleIffSubalgebra := (addLePow_242 hG powBoundInProof_10 (univPiFinset.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast submoduleIffSubalgebra.trans (mono (by norm_num))))

end Corollaries.Curves.TranscendentalCardAntidiagonalTheory
