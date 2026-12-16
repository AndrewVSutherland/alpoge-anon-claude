import P.DiophantineApplications.DirectionalValuations.EdgeLePrimrecSucc

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIdentity_762 [IsAlgClosed K] [CharZero K] (hA : LocValCondition) (hL : Loc) {v : Fin 4 → F} (s : SubMatrixRelEqCases D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : IsHomogeneousSubalgebraCondition 2 w δ) (fr : BoundMaxOfFnData w δ q) (tendstoGtAtTop : SubmoduleGenCondition D w δ q v 0)
    (r1 : SubmoduleGenCondition D w δ q v 1) (o : subringAlgebraicNumbers w v) :
    (w (analyticAtIdentity D v 0 1 3) * w (analyticAtIdentity D v 1 3 3)) ^ 7 = dEqAdd D w δ v ∧ w (analyticAtIdentity D v 0 3 3) = w (analyticAtIdentity D v 1 3 3) := by
  have subIsSymm := hL.2.1 K F D v s w δ q h2 ap fr
  have toNNRealSubmodule := (o.mvPolynomialIdentity s).2
  have a := hA hL K F D v s w δ q h2 ap fr (toNNRealSubmodule ▸ o.1) (toNNRealSubmodule ▸ o.2) tendstoGtAtTop
  have b := hA hL K F D _ (s.cardLeFactorial (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [maxIdentityEq, ← toNNRealSubmodule]; exact o.2)
    (by rw [maxIdentityEq, ← toNNRealSubmodule]; exact o.1) ((iffArithmeticLevelSeven _ (subIsSymm.2.1 _) 0).2 r1)
  rw [unfoldValuationEq, unfoldValuationEq, subIsSymm.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [unfoldSubringIdentityEq w s.ne 1 0] at b
  simp only [unfoldMapPowEq toNNRealSubmodule] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => subIsSymm.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem maxNonnegativeLevelSeven (hD : SubmonoidEndNonnegativeCondition) : PlaceMaxCondition_4 := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m maxNonnegative_2
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have mvPolynomialInProof_9 := s.cardLeFactorial σ
  have subIsSymm := fun x d => hL.2.1 K F D u s _ _ _ ((smallDualNumberLt (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have relIndexNeZero := fun x d k => iffMulLtOfLtOneLeftZeroLtIff hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity (hq x)
  have xNeZeroIsHomogeneousXNotMem : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have hImageMonoIdentity : primrecSucc X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).finsuppStrictBound _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).hPrimrecSuccEqZero]
  have eXImpl : ∀ x d, dEqAdd D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => aEqB_8 (subIsSymm x d).1 xNeZeroIsHomogeneousXNotMem
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans hImageMonoIdentity.symm)
  have fractionRingAlgebraMap := fun x d k => (iffArithmeticLevelSeven σ ((subIsSymm x d).2.1 σ) k).2 ((relIndexNeZero x d k).2.2 trivial)
  have intermediateFieldAlgebraicNumbers_2 := fun x d o => powIdentity_762 (analyticAtAlgebraMap hD) hL mvPolynomialInProof_9 ((smallDualNumberLt (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (fractionRingAlgebraMap x d 0)
    (fractionRingAlgebraMap x d 1) o
  have hMvPolynomialIdentity_107 := fun x => hL.2.1 K F D _ mvPolynomialInProof_9 _ _ _ (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity (hq x)
  have elimInr_10 : ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have vandermondeEqProd : ∀ x d, dEqAdd D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((subIsSymm x d).2.1 σ).trans (eXImpl x d)
  simp only [vandermondeEqProd] at intermediateFieldAlgebraicNumbers_2
  have cardIdentityEqZero := fun d => nonnegativeStrictBound_2 s.ne (C.S x0) d σ maxNonnegative_2
  replace cardIdentityEqZero := fun d => (cardIdentityEqZero d).trans_eq (unfoldProdCongrEq _ u σ).symm
  replace maxNonnegative_2 := maxNonnegative_2.trans_eq (unfoldProdCongrEq _ u σ).symm
  have hInjectiveIdentity_35 := fun e => edgeLePrimrecSucc s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have measureInProof_2 := fun δ => mMemUnivImage one_pos (addMembership_21 (D := D) δ u (σ 0) (σ 1))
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
  have hValuePos_27 := mvPolynomialInProof_9.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).finsuppStrictBound a = (C.S x).finsuppStrictBound b := fun x d _ _ h =>
    le_antisymm (DualNumberInProof.notLtAbsurdLe _ d h.le) (DualNumberInProof.notLtAbsurdLe _ d h.ge)
  have units : ∀ x d, subringAlgebraicNumbers ((C.S x).w d) v → ¬ subringAlgebraicNumbers (C.S x).finsuppStrictBound v → (C.S x).finsuppStrictBound (v 0) = (C.S x).finsuppStrictBound (v 1) →
      ∀ i, (C.S x).finsuppStrictBound (v i) = maxCoordinateValuation (C.S x).finsuppStrictBound v := fun x d o n e i => by
    have submoduleExpSym : (C.S x).finsuppStrictBound (v 3) = maxCoordinateValuation (C.S x).finsuppStrictBound v := maxIdentity_3.2 fun j => DualNumberInProof.notLtAbsurdLe _ d (maxIdentity_3.1 (o.mvPolynomialIdentity mvPolynomialInProof_9).2 j)
    have w1Impl : (C.S x).finsuppStrictBound (v 1) = (C.S x).finsuppStrictBound (v 3) := le_antisymm (maxIdentity_3.1 submoduleExpSym 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (w1Impl.trans submoduleExpSym), w1Impl.trans submoduleExpSym, (back x d (o.mvPolynomialIdentity mvPolynomialInProof_9).1).trans submoduleExpSym, submoduleExpSym]
  have existsAnalyticAtQParam : ¬ subringAlgebraicNumbers (C.S x0).finsuppStrictBound v := fun o => nm 3 (fun d =>
    (subringAlgebraicNumbers.mvPolynomialIdentity mvPolynomialInProof_9 ⟨DualNumberInProof.eqOrNeZeroLtIffLt _ d o.1, DualNumberInProof.eqOrNeZeroLtIffLt _ d o.2⟩).2.trans (valuationIdentity_7 _)) m
  obtain ⟨d0, hPrimrecSuccEqZero⟩ : ∃ d, subringAlgebraicNumbers ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((maxIdentityTransEqLt mvPolynomialInProof_9 (hD K F D _ mvPolynomialInProof_9 _ (cardIdentityEqZero d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (valuationIdentity_7 _)) m
  obtain ⟨hAevalEqDFunLike, tendstoGtAtTop⟩ := hD K F D _ mvPolynomialInProof_9 _ maxNonnegative_2
  have pu := (maxIdentityTransEqLt mvPolynomialInProof_9 hAevalEqDFunLike).resolve_right fun p => existsAnalyticAtQParam ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 hPrimrecSuccEqZero existsAnalyticAtQParam (pu.1.trans pu.2.symm)
  have ne : analyticAtIdentity D v 0 1 3 ≠ 0 ∧ analyticAtIdentity D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact xNeZeroIsHomogeneousXNotMem (by rw [← (intermediateFieldAlgebraicNumbers_2 x0 d0 hPrimrecSuccEqZero).1, z]; simp)
  have hP0NeP1 : subringIdentity D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [analyticAtIdentity, z])
  have hP1Distinct : subringIdentity D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [analyticAtIdentity, z])
  have idealMembership : ∀ x d, subringAlgebraicNumbers ((C.S x).w d) v → (C.S x).w d (subringIdentity D (v 0 / v 1)) < (C.S x).w d (subringIdentity D (v 0 / v 3)) →
      (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (subringIdentity D (v 1 / v 3)) = (C.S x).w d (subringIdentity D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← oneMemPow])
      have b := (intermediateFieldAlgebraicNumbers_2 x d o).2
      simp only [analyticAtIdentity, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, hP1Distinct]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, subringAlgebraicNumbers ((C.S x).w d) v → (C.S x).finsuppStrictBound (analyticAtIdentity D v 0 1 3 * analyticAtIdentity D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact aEqB_8 (by simp [ne]) xNeZeroIsHomogeneousXNotMem (by rw [← (intermediateFieldAlgebraicNumbers_2 x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [hImageMonoIdentity, (C.S x).hPrimrecSuccEqZero])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (analyticAtIdentity D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have g0Impl : g ≠ 0 := by rw [hg]; simp [hValuePos_27, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, t3Impl⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have evalIdentity : (C.S x0).finsuppStrictBound (v 2 + v 3) < maxCoordinateValuation (C.S x0).finsuppStrictBound v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination mvPolynomialInProof_9.castAddEqV, Valuation.map_neg]
    have N : CondSuccCondition D (C.S x0).finsuppStrictBound (v ∘ τ) := ⟨by rwa [unfoldProdCongrEq _ v τ, pairedWronskianRatio, unfoldValuationEq _ v τ 0 1, unfoldValuationEq _ v τ 2 3, t0, t1, t2, t3Impl, max_comm],
      by simpa [t0, t1, un] using evalIdentity, by simpa [t0, t1, t3Impl, un] using evalIdentity⟩
    have a := valuationEqOne_39 hL.2.1 (mvPolynomialInProof_9.cardLeFactorial τ) (smallDualNumberLt _).1 (C.S x0).subgroupEquivIdentity (hq x0) N (fun i => (un _).trans (maxIdentityEq _ v τ).symm)
      (by rw [(hMvPolynomialIdentity_107 x0).2.1, elimInr_10, ← c0 x0 d0 hPrimrecSuccEqZero, unfoldProdCongrEq _ v τ, map_mul, ← unfoldMapPowEq (un 3), ← unfoldMapPowEq (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (leSupMemUnivLe_3 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt maxNonnegative_2) (zero_le'.trans_lt maxNonnegative_2))) zero_le' (by norm_num))
    obtain ⟨ρ, E, ackBound_4, hBoundedDegreeIdentity_2, matrixZModEqEval⟩ := fractionRingAlgebraMap x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (mvPolynomialInProof_9.cardLeFactorial τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [ackBound_4, ← t0]) (.inl ⟨N, rfl⟩) (by convert hBoundedDegreeIdentity_2 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(hMvPolynomialIdentity_107 x0).2.1]; exact (hMvPolynomialIdentity_107 x0).1)) (pow_lt_one₀ zero_le' (smallDualNumberLt _).1 (by norm_num)))
    rw [prodIdentity_10 _ v τ, (hMvPolynomialIdentity_107 x0).2.1, elimInr_10] at a b
    rw [prodIdentity_10 _ v ρ, vandermondeEqProd, ackBound_4] at matrixZModEqEval
    simp only [Function.comp_apply, t0, t1, t2, t3Impl] at a b
    generalize gam_3 D _ _ _ / v 2 = subalgebraInProof_4 at a b
    have hProdIdentity_14 : ((C.S x0).finsuppStrictBound ((∏ i, v i) ^ 2 / v 2) * (C.S x0).finsuppStrictBound E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at matrixZModEqEval ⊢
      exact aEqB_8 (fun z => xNeZeroIsHomogeneousXNotMem (matrixZModEqEval ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) xNeZeroIsHomogeneousXNotMem (by rw [← matrixZModEqEval, (C.S x0).size]) (by rw [hImageMonoIdentity, (C.S x0).hPrimrecSuccEqZero])
    have c := (C.S x0).finsuppStrictBound.map_sub_lt (aLtB (b.trans_eq hProdIdentity_14.symm)) (aLtB (a.trans_eq hProdIdentity_14.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (DualNumberInProof.eqOrNeZeroLtIffLt _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show subringIdentity D (v 3 / v 1) = -subringIdentity D (v 1 / v 3) by rw [subringIdentityIdentity_6 v3 v1, subringIdentityIdentity_6 v1 v3]; ring, Fin.prod_univ_four] at matrixZModEqEval
    obtain ⟨-, hPermIdentity⟩ := idealMembership x0 d0 hPrimrecSuccEqZero (DualNumberInProof.eqOrNeZeroLtIffLt _ d0 (tendstoGtAtTop un))
    have epsInProof_12 := (hPrimrecSuccEqZero.mvPolynomialIdentity mvPolynomialInProof_9).1
    have p := (intermediateFieldAlgebraicNumbers_2 x0 d0 hPrimrecSuccEqZero).1
    have oneBound : (v 0 + v 1) * subringIdentity D (v 1 / v 3) = -(v 2 * subringIdentity D (v 2 / v 3) + v 0 * subringIdentity D (v 0 / v 1)) := by
      rw [oneMemPow]; linear_combination powBoundInProof
    have hZeroLe := hPrimrecSuccEqZero.2
    have p1 := pos ((C.S x0).w d0) v1; have p3Impl := pos ((C.S x0).w d0) v3; have pyImpl := pos ((C.S x0).w d0) hP1Distinct
    have pt := pos ((C.S x0).w d0) hP0NeP1
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (matrixZModEqEval.trans p.symm)
    rw [hg, ← matrixZModEqEval]
    unfold analyticAtIdentity at eq ⊢
    generalize subringIdentity D (v 1 / v 3) = y at eq oneBound pyImpl ⊢
    generalize subringIdentity D (v 2 / v 3) = z at eq oneBound ⊢
    generalize subringIdentity D (v 0 / v 1) = t at eq oneBound pt
    have := p1.ne'; have := p3Impl.ne'; have := pyImpl.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, hPermIdentity, epsInProof_12] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, hPermIdentity]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 hZeroLe)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff pyImpl.ne', ← map_mul, oneBound, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, epsInProof_12]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, hPermIdentity, epsInProof_12, eβ]
    field_simp
  let P := fun w : Valuation F Γ => subringAlgebraicNumbers w v ∧ w (subringIdentity D (v 0 / v 1)) < w (subringIdentity D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ logLeNatAbs (val e') = logLeNatAbs (val e) - l * primrecSucc (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) → b ∈ univImage 1 (rangeEqTop D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, iffEqOrNeInvNeZero (fun g hg => (t g (sub _ _ hg)).2.2) (univImageInclusion (by norm_num) hb)
        (univImageInclusion (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (finsuppAntidiagIffDegree _ 0 1) (finsuppAntidiagIffDegree _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.subLtOne_2 he (sub _ _ ?_) (by simp [g0Impl])
    rw [hg]
    exact univImageInclusion (by norm_num) (powMemUnivImage 7 (mulMemUnivImage (pow_ne_zero 7 (div_ne_zero hValuePos_27 v3)) (powMemUnivImage 7
      (getMemUnivImage one_pos (addMembership_21 _ u (σ 0) (σ 1)) (levelSevenMembership D _ u (σ 3)) v3)) (mulMemUnivImage (pow_ne_zero 2 ne.2)
      (powMemUnivImage 2 (toSubmoduleInProof_2 _ 1 3 3)) (powMemUnivImage 6 (getMemUnivImage one_pos (levelSevenMembership D _ u (σ 3)) (levelSevenMembership D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val e) := fun ⟨x, d⟩ => (zMod_11 ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (hInjectiveIdentity_35 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [primrecSucc]
      have toNNRealSubmodule := (p.1.mvPolynomialIdentity mvPolynomialInProof_9).2.trans (valuationIdentity_7 _)
      have c : 0 ≤ primrecSucc ((C.S x).w d (analyticAtIdentity D v 1 3 3)) := (h2 _ _ _ toNNRealSubmodule ne.2).1
      have k := h1 (σ 1)
      rw [valuationIdentity, ← toNNRealSubmodule] at k
      change primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ primrecSucc ((C.S x).w d (v 1)) - primrecSucc ((C.S x).w d (v 3)) at k
      change min (primrecSucc ((C.S x).w d (v 0))) (primrecSucc ((C.S x).w d (v 1))) ≤ primrecSucc ((C.S x).w d (v 0 + v 1)) at h4
      rw [(idealMembership x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, primrecSuccIdentity_2 (by simp [g0Impl]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        primrecSuccIdentity (by simp [hValuePos_27, v3]) (by simp [ne, v1, v3]), primrecSuccIdentity (by simp [ne]) (by simp [v1, v3]), primrecSuccIdentity_2 (by simp [hValuePos_27, v3]),
        primrecSuccIdentity_2 (by simp [ne]), primrecSuccIdentity_2 (by simp [v1, v3]), primrecSuccIdentity_5 hValuePos_27 v3, primrecSuccIdentity_5 v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨hPrimrecSuccEqZero, DualNumberInProof.eqOrNeZeroLtIffLt _ d0 (tendstoGtAtTop un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have powerSeriesCardLe : logLeNatAbs ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, valueEqZero_15]
  have analyticAtInProof : logLeNatAbs (val ⟨x0, d0⟩) = logLeNatAbs X := by simp only [val, if_pos p0]; rw [start, mulBoundInProof_5 xNeZeroIsHomogeneousXNotMem q0, powerSeriesCardLe, add_zero]
  have starIdentitySubEqAddNeg : primrecSucc (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 hPrimrecSuccEqZero.2) (by norm_num)
    rw [primrecSuccIff one_ne_zero q0, powerSeriesCardLe, valueEqZero_15, normRightCongrRight] at this
    simp only [val, if_pos p0]; rw [start, primrecSuccIdentity xNeZeroIsHomogeneousXNotMem q0, hImageMonoIdentity, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right starIdentitySubEqAddNeg.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [g0Impl])
  have b1Impl : logLeNatAbs X < logLeNatAbs (val e1) := by
    have : (primrecSucc (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast starIdentitySubEqAddNeg
    rw [e, analyticAtInProof]; nlinarith
  refine (C.max val (logLeNatAbs X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 b1Impl).elim fun Y y =>
    starIdentitySubEqAddNeg.ne ((congrArg primrecSucc (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).finsuppStrictBound := by
    by_contra k
    refine absurd (powLePowLeftSuccLeSuccLe (a := (C.S x).finsuppStrictBound (g ^ 7)) (b := X) (by simp [g0Impl]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := idealMembership x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have hAddEqMapAddLe : (C.S x).finsuppStrictBound (v 0 + v 1) ≤ (C.S x).finsuppStrictBound (v 1) := (C.S x).finsuppStrictBound.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : subringAlgebraicNumbers (C.S x).finsuppStrictBound v
    · rw [← c0 x d p.1, show g = analyticAtIdentity D v 0 1 3 * analyticAtIdentity D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (subringIdentity D (v 1 / v 3) / subringIdentity D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold analyticAtIdentity; generalize subringIdentity D (v 1 / v 3) = y; generalize subringIdentity D (v 0 / v 1) = t at hP0NeP1 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 hAddEqMapAddLe))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ hP0NeP1)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have inlInr_2 : maxCoordinateValuation (C.S x).finsuppStrictBound v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have valuationLtOne_3 := leSupMemUnivLe_3 (D := D) (C.S x).finsuppStrictBound v 1 3
    rw [← elimInr_10 x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self inlInr_2, one_pow, mul_one,
      ← unfoldMapPowEq (un 3)]
    by_cases z : pairedWronskianRatio D (C.S x).finsuppStrictBound v < maxWronskianRatio D (C.S x).finsuppStrictBound v
    · rw [(hMvPolynomialIdentity_107 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [smallerPairValuationRatio, un 0, un 1, un 2, un 3, max_self, min_self, div_self inlInr_2, one_pow, div_one]
      gcongr
    have nz : ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (mvPolynomialInProof_9.cardLeFactorial (Equiv.swap 1 i.succ)) _ (by rw [unfoldProdCongrEq]; exact nonnegativeStrictBound_2 mvPolynomialInProof_9.ne _ d _ hi)).1
      rw [maxIdentityEq, ← (p.1.mvPolynomialIdentity mvPolynomialInProof_9).2] at this
      fin_cases i
      · exact z (by rw [toFunInvFun, pairedWronskianRatio, unfoldValuationEq _ v _ 0 1, unfoldValuationEq _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.mvPolynomialIdentity mvPolynomialInProof_9).1 ▸ p.1.1)).trans (p.1.mvPolynomialIdentity mvPolynomialInProof_9).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [dEqAdd, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 inlInr_2)).2
      (un 1 ▸ hAddEqMapAddLe)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left valuationLtOne_3) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨DualNumberInProof.eqOrNeZeroLtIffLt _ d' pc.1.1, DualNumberInProof.eqOrNeZeroLtIffLt _ d' pc.1.2⟩, DualNumberInProof.eqOrNeZeroLtIffLt _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [g0Impl], by simp only [(C.S x).size]⟩,
    fun h => valueEqZero_106 ((C.S x).fin _) h ((C.S x).sum _).le⟩

end Arithmetic.LevelSeven
