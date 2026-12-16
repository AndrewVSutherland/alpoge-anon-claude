import P.DiophantineApplications.FourTermFunctionFields.SubringAlgebraicNumbers

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def subringIdentity_34 (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if subringAlgebraicNumbers w v then (if w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * analyticAtIdentity D v 2 3 1
    else (analyticAtIdentity D v 1 3 3)⁻¹ * analyticAtIdentity D v 0 1 3 ^ 2) else analyticAtIdentity D v 2 3 1

theorem SubMatrixRelEqCases.subringIdentityIdentity_17 {v : Fin 4 → F} (s : SubMatrixRelEqCases D v) : subringIdentity D (v 0 / v 1) = subringIdentity D (v 0 / v 3) - subringIdentity D (v 1 / v 3) ∧
    v 0 * subringIdentity D (v 0 / v 3) + v 1 * subringIdentity D (v 1 / v 3) + v 2 * subringIdentity D (v 2 / v 3) = 0 := by
  have h := congrArg D s.castAddEqV
  simp only [map_add, map_zero] at h
  simp only [subringIdentityIdentity_6 (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.castAddEqV

theorem powLePowLeftSuccLeSuccLe {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b :=
  ((multiplicativeIff ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem detIdentity_6 {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem powIdentity_315 {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem hBLevelSeven : ArithmeticLevelSevenCondition_2 := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have mvPolynomialInProof_9 := s.cardLeFactorial σ
  have subIsSymm := fun x d => hL.2.1 K F D u s _ _ _ ((smallDualNumberLt (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have relIndexNeZero := fun x d k => iffMulLtOfLtOneLeftZeroLtIff hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have intermediateFieldAlgebraicNumbers_2 := fun x d => subringIdentityStrictBound hA hB' hC hD hL mvPolynomialInProof_9 ((smallDualNumberLt (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [iffArithmeticLevelSeven σ ((subIsSymm x d).2.1 σ), (relIndexNeZero x d k).2]; simp
  have subfieldInProof_4 := fun x => subringIdentityStrictBound hA hB' hC hD hL mvPolynomialInProof_9 (smallDualNumberLt (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x) fun k => by
    rw [iffArithmeticLevelSeven σ ((hL.2.1 K F D u s _ _ _ (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity (hq x)).2.1 σ),
      (relIndexNeZero x (C.differentiableOnGtFderiv s hB x).some k).1]; simp
  have valuationIdentity_7 := fun w => maxIdentityEq w u σ
  have zMod_11 := primrecSuccDistinct s.ne f hB C sub
  have mu := fun δ a => mMemUnivImage one_pos (levelSevenMembership D δ u (σ a))
  have finsuppAntidiagIffDegree := fun δ a b => mMemUnivImage one_pos (subringIdentityMembership (D := D) δ u (σ a) (σ b))
  have toSubmoduleInProof_2 := fun δ a b c => aMemSubring (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => notPrimrecSuccMultiplicativeIff s.ne (C.S x0) (i := σ i)
  have primeInProof := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨oneMemPow, powBoundInProof⟩ := mvPolynomialInProof_9.subringIdentityIdentity_17
  have v0 := mvPolynomialInProof_9.ne 0; have v1 := mvPolynomialInProof_9.ne 1; have v2 := mvPolynomialInProof_9.ne 2; have v3 := mvPolynomialInProof_9.ne 3
  have existsAnalyticAtQParam : ¬ subringAlgebraicNumbers (C.S x0).finsuppStrictBound v := fun o => nm 3 (fun d =>
    (subringAlgebraicNumbers.mvPolynomialIdentity mvPolynomialInProof_9 ⟨DualNumberInProof.eqOrNeZeroLtIffLt _ d o.1, DualNumberInProof.eqOrNeZeroLtIffLt _ d o.2⟩).2.trans (valuationIdentity_7 _)) m
  obtain ⟨d0, hPrimrecSuccEqZero⟩ : ∃ d, subringAlgebraicNumbers ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((intermediateFieldAlgebraicNumbers_2 x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (valuationIdentity_7 _)) m
  have ne : analyticAtIdentity D v 0 1 3 ≠ 0 ∧ analyticAtIdentity D v 1 3 3 ≠ 0 := by
    have := ((intermediateFieldAlgebraicNumbers_2 x0 d0).1 hPrimrecSuccEqZero).1
    rw [(subIsSymm x0 d0).2.1] at this
    constructor <;> intro z <;> exact (subIsSymm x0 d0).1 (by rw [← this, z]; simp)
  have hP0NeP1 : subringIdentity D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [analyticAtIdentity, z])
  have hP1Distinct : subringIdentity D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [analyticAtIdentity, z])
  have hP0Distinct : subringIdentity D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [analyticAtIdentity, z] using (((intermediateFieldAlgebraicNumbers_2 x0 d0).1 hPrimrecSuccEqZero).2).symm)
  have eeImpl : ∀ x d, subringAlgebraicNumbers ((C.S x).w d) v → (C.S x).w d (-(v 0 * subringIdentity D (v 0 / v 3) ^ 7) / (v 1 * subringIdentity D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * subringIdentity D (v 0 / v 3) ^ 7) / (v 1 * subringIdentity D (v 1 / v 3) ^ 7) = -(analyticAtIdentity D v 0 3 3 / analyticAtIdentity D v 1 3 3) by
        unfold analyticAtIdentity; field_simp, Valuation.map_neg, map_div₀, ((intermediateFieldAlgebraicNumbers_2 x d).1 o).2, div_self (by simpa using ne.2)]
  have hP2Distinct : analyticAtIdentity D v 2 3 1 ≠ 0 := by
    intro z
    have z : subringIdentity D (v 2 / v 3) = 0 := by simpa [analyticAtIdentity, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := primeInProof 0 1 fun c => hP0NeP1 (by rw [subringIdentity]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : subringAlgebraicNumbers ((C.S x).w d) v
    · have := eeImpl x d o
      rw [show subringIdentity D (v 0 / v 3) = -(v 1 * subringIdentity D (v 1 / v 3)) / v 0 by field_simp; linear_combination powBoundInProof - v 2 * z,
        show -(v 0 * (-(v 1 * subringIdentity D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * subringIdentity D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((intermediateFieldAlgebraicNumbers_2 x d).2 o).1.trans ((intermediateFieldAlgebraicNumbers_2 x d).2 o).2.1.symm)
  have z0 : ∀ w, subringIdentity_34 D w v ≠ 0 := fun w => by unfold subringIdentity_34; split_ifs <;> simp [*]
  have dom : ∀ x d, logLeNatAbs ((C.S x).w d (subringIdentity_34 D ((C.S x).w d) v)) = logLeNatAbs ((C.S x).w d (subringIdentity_34 D (C.S x).finsuppStrictBound v)) ∧
      (C.S x).w d (subringIdentity_34 D (C.S x).finsuppStrictBound v) ≤ (C.S x).w d (subringIdentity_34 D ((C.S x).w d) v) ∧ (¬ subringAlgebraicNumbers (C.S x).finsuppStrictBound v → subringAlgebraicNumbers ((C.S x).w d) v →
      (C.S x).w d (subringIdentity_34 D (C.S x).finsuppStrictBound v) < (C.S x).w d (subringIdentity_34 D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : subringAlgebraicNumbers (C.S x).finsuppStrictBound v
    · have primrecSucc : ∀ d, subringAlgebraicNumbers ((C.S x).w d) v := fun d => ⟨DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d o.1, DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d o.2⟩
      simp only [subringIdentity_34, o, primrecSucc d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r tendstoGtAtTop tendstoGtAtTop
      · exact ⟨rfl, le_rfl⟩
      · have natDegreeBound : ∀ w : Valuation F Γ, w (subringIdentity D (v 0 / v 1) / subringIdentity D (v 0 / v 3)) < 1 ↔ w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := ofRealEqZero (C.S x) d (fun d => eeImpl x d (primrecSucc d)) ((natDegreeBound _).2 r) fun c => tendstoGtAtTop ((natDegreeBound _).1 c)
        have e1 := eeImpl x d (primrecSucc d)
        generalize hη : subringIdentity D (v 0 / v 1) / subringIdentity D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * subringIdentity D (v 0 / v 3) ^ 7) / (v 1 * subringIdentity D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : subringIdentity D (v 2 / v 3) = -(v 1 * subringIdentity D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, oneMemPow]; exact detIdentity_6 v1 v2 hP0Distinct hP1Distinct powBoundInProof
        have id : (v 3 / v 1) ^ 2 * analyticAtIdentity D v 2 3 1 = -((analyticAtIdentity D v 1 3 3)⁻¹ * analyticAtIdentity D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold analyticAtIdentity; rw [h23, ← hη, ← he]; exact powIdentity_315 v0 v1 v2 v3 hP0Distinct hP1Distinct hP0NeP1
        have hValuePos_3 : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero hP0NeP1 hP0Distinct))
        have hPowEqMapPow_6 : logLeNatAbs ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, valueEqZero_15]
        have y1Impl : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 hValuePos_3)]; exact t1
        have y0Impl : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le y1Impl).ne'
        have ly : logLeNatAbs ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := mulBoundInProof_5 y0Impl hValuePos_3
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ hValuePos_3], hPowEqMapPow_6] at a
          have b := powLePowLeftSuccLeSuccLe hValuePos_3 t1
          have c := powLePowLeftSuccLeSuccLe ((zero_lt_iff.2 hValuePos_3).trans_le t1).ne' t2
          rw [valueEqZero_15] at c; linarith
        have k1Impl : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((primrecSucc d).mvPolynomialIdentity mvPolynomialInProof_9).1, div_self (by simpa)]; simp
        have k2Impl : (C.S x).w d ((v 3 / v 1) ^ 2 * analyticAtIdentity D v 2 3 1) =
            (C.S x).w d ((analyticAtIdentity D v 1 3 3)⁻¹ * analyticAtIdentity D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, k1Impl, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [k2Impl]
        exact ⟨by rw [mulBoundInProof_5 (by simp [ne]) (pow_ne_zero _ y0Impl), subEqCard_2 y0Impl, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ y1Impl)⟩
      · exact absurd (DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d tendstoGtAtTop) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases primrecSucc : subringAlgebraicNumbers ((C.S x).w d) v
      swap
      · simp [subringIdentity_34, o, primrecSucc]
      obtain ⟨primrecGtUnpair, wittVector⟩ := primrecSucc.mvPolynomialIdentity mvPolynomialInProof_9
      have submoduleExpSym : (C.S x).finsuppStrictBound (v 3) = maxCoordinateValuation (C.S x).finsuppStrictBound v := maxIdentity_3.2 fun j => DualNumberInProof.notLtAbsurdLe (C.S x) d (maxIdentity_3.1 wittVector j)
      have w2Impl : (C.S x).finsuppStrictBound (v 2) = maxCoordinateValuation (C.S x).finsuppStrictBound v := maxIdentity_3.2 fun j => DualNumberInProof.notLtAbsurdLe (C.S x) d (maxIdentity_3.1 (primrecGtUnpair.trans wittVector) j)
      obtain ⟨-, w1Impl, r⟩ := (subfieldInProof_4 x).2 o
      simp only [subringIdentity_34, o, primrecSucc, DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d (r w2Impl submoduleExpSym), if_true, if_false]
      have lt : (C.S x).w d (analyticAtIdentity D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * analyticAtIdentity D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 primrecSucc.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, submoduleExpSym.trans w1Impl.symm, div_self (by simpa), one_pow, one_mul]
  have integralIdentityGt_2 : ∀ x d, primrecSucc ((C.S x).w d (subringIdentity_34 D ((C.S x).w d) v)) ≤ primrecSucc ((C.S x).w d (subringIdentity_34 D (C.S x).finsuppStrictBound v)) := fun x d =>
    (((multiplicativeIff (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ primrecSucc ((C.S x).w d (subringIdentity_34 D ((C.S x).w d) v))) → ∀ d, primrecSucc ((C.S x).w d (subringIdentity_34 D (C.S x).finsuppStrictBound v)) = 0 :=
    fun x h => valueEqZero_106 ((C.S x).fin _) (fun a => (h a).trans (integralIdentityGt_2 x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, hRatFuncIdentity, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (subringIdentity_34 D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ integralIdentityGt_2 x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) → b ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, iffEqOrNeInvNeZero (fun g hg => (t g (sub _ _ hg)).2.2) (univImageInclusion (by norm_num) hb)
          (univImageInclusion (by norm_num) ha)]
      have z : subringIdentity_34 D ((C.S e'.1).w e'.2) v = subringIdentity_34 D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (finsuppAntidiagIffDegree _ 0 1) (finsuppAntidiagIffDegree _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.subLtOne_2 he (sub _ _ ?_) n
      unfold subringIdentity_34
      split_ifs
      · exact univImageInclusion (by norm_num) (mulMemUnivImage (pow_ne_zero 2 (div_ne_zero v3 v1)) (powMemUnivImage 2 (getMemUnivImage one_pos
          (levelSevenMembership D _ u (σ 3)) (levelSevenMembership D _ u (σ 1)) v1)) (toSubmoduleInProof_2 _ 2 3 1))
      · exact univImageInclusion (by norm_num) (mulMemUnivImage (inv_ne_zero ne.2) (univImageMembership_2 (toSubmoduleInProof_2 _ 1 3 3)) (powMemUnivImage 2 (toSubmoduleInProof_2 _ 0 1 3)))
      · exact univImageInclusion (by norm_num) (toSubmoduleInProof_2 _ 2 3 1))
    (fun ⟨x, d⟩ => (zMod_11 ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : subringAlgebraicNumbers ((C.S x).w d) v
      swap
      · rw [subringIdentity_34, if_neg o]; exact (h2 _ _ _ (((intermediateFieldAlgebraicNumbers_2 x d).2 o).2.1.trans (valuationIdentity_7 _)) hP2Distinct).1
      have toNNRealSubmodule := (o.mvPolynomialIdentity mvPolynomialInProof_9).2.trans (valuationIdentity_7 _)
      have a := congrArg primrecSucc ((intermediateFieldAlgebraicNumbers_2 x d).1 o).1
      rw [(subIsSymm x d).2.1, show primrecSucc (dEqAdd D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, primrecSuccIdentity_2 (by simp [ne]),
        primrecSuccIdentity (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ primrecSucc ((C.S x).w d (analyticAtIdentity D v 0 1 3)) ∧ _ ≤ primrecSucc ((C.S x).w d (analyticAtIdentity D v 0 1 3)) := h2 _ _ _ toNNRealSubmodule ne.1
      have c : 0 ≤ primrecSucc ((C.S x).w d (analyticAtIdentity D v 1 3 3)) := (h2 _ _ _ toNNRealSubmodule ne.2).1
      rw [subringIdentity_34, if_pos o]
      split_ifs with r
      · have e1 := eeImpl x d o
        have : (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← oneMemPow])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, hP1Distinct]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [hP0Distinct]) e1
        have n2Impl : analyticAtIdentity D v 2 3 3 ≠ 0 := by simpa [analyticAtIdentity, v1, v2, v3] using hP2Distinct
        have g : 0 ≤ primrecSucc ((C.S x).w d (analyticAtIdentity D v 2 3 3)) := (h2 _ _ _ toNNRealSubmodule n2Impl).1
        have k := h1 (σ 1)
        simp only [valuationIdentity, e2, ← toNNRealSubmodule] at b k
        rw [show (v 3 / v 1) ^ 2 * analyticAtIdentity D v 2 3 1 = (v 3 / v 1) ^ 4 * analyticAtIdentity D v 2 3 3 by unfold analyticAtIdentity; field_simp, map_mul,
          primrecSuccIdentity (by simp [v1, v3]) (by simpa), map_pow, primrecSuccIdentity_2 (by simp [v1, v3]), primrecSuccIdentity_5 v3 v1]
        change primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) at k
        change _ ∧ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) + (primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, primrecSuccIdentity_5 (pow_ne_zero _ ne.1) ne.2, map_pow, primrecSuccIdentity_2 (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg primrecSucc (hY ⟨x0, d⟩)).trans hRatFuncIdentity
  have := (((primrecSuccIff (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 existsAnalyticAtQParam hPrimrecSuccEqZero)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end Arithmetic.LevelSeven
