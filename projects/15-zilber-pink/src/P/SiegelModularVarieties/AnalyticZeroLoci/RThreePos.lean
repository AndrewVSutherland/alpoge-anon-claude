import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.Z.AndMaxSizeTheory
open PureShimura PureShimura.Z PureShimura.H PureShimuraBounds.K
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
section
variable {b r r' r'' : ℕ} (B : ContainsSpecialLinearImpl b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : ElimCardValuationSubringCondition b G)
include B h h' g
theorem inrLeCard (c : Fin r') : ElimCardValuationSubringCondition (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : mulIdentity (cardGt B) r 0 := ⟨h⟩
  have : mulIdentity (cardGt B) r' 0 := ⟨h'⟩
  have := (logDet.subringLinearMap (s := cardGt B) g).comp
  exact addSubmonoidImp B
theorem hasDerivAtGtEval (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : ElimCardValuationSubringCondition b G') (i j : Fin r'') :
    ElimCardValuationSubringCondition (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : mulIdentity (cardGt B) r 0 := ⟨h⟩
  have : mulIdentity (cardGt B) r' 0 := ⟨h'⟩
  have : mulIdentity (cardGt B) r'' 0 := ⟨h''⟩
  have := (logDet.subringLinearMap (s := cardGt B) g).comp
  have := (logDet.subringLinearMap (s := cardGt B) g').comp
  exact addSubmonoidImp B
theorem mulIdentityCardGtLe {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : ElimCardValuationSubringCondition b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    EqvAddSubmonoidCondition intermediateFieldInProof_21 (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : mulIdentity (cardGt B) r 0 := ⟨h⟩
  have : mulIdentity (cardGt B) r' 0 := ⟨h'⟩
  have := (logDet.subringLinearMap (s := cardGt B) g).comapIffValuation.comp
  have := (logDet.subringLinearMap (s := cardGt B) g').comapIffValuation.comp
  exact addSubmonoidImp B
end
variable {κ : Type} {x y z : κ → ℂ} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {b M a : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ}
theorem mvPolynomialEqAeval : IdealIndRenameBindData x z → IdealIndRenameBindData y z → IdealIndRenameBindData x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem degreeOfEqMinpoly (x : κ → ℂ) : IdealIndRenameBindData x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem pderivEqTotalDegree (h : IdealIndRenameBindData x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem existsIsUnitFactorial_2 {c : κ} (n : x c ≠ 0) : IdealIndRenameBindData x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem valuationEqOne_3 (h : IdealIndRenameBindData x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← pderivEqTotalDegree h, e, div_one]⟩
theorem existsMatrixPts (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D 1 y = y := by simp [valuationStrictBound]
theorem arithmeticActionIdentity_186 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D (algebraMapIffMul γ) y = arithmeticAction γ y := congrFun (TorCondition.matrixEqArithmeticAction γ) y
variable (l : ZMembershipSubMembershipAnalyticAt C b M 𝒜)
include l
theorem expLeNorm : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem g0Impl : ElimCardValuationSubringCondition b (zMembership_4 C M 3 1) := l.lv.2 ▸ l.differentiableOnGtEval.1 0
theorem up {v u} (h : zMembership_4 C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : IdealIndRenameBindData (C.θ M p) v) : IdealIndRenameBindData (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [existsMatrixPts] at t
  exact mvPolynomialEqAeval (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (expLeNorm l)).1.sep _ m _ n).1 (mvPolynomialEqAeval e s)).imp fun _ =>
    And.imp_left fun k => AdelicGaloisAction.subMembershipLePow (expLeNorm l) k)) (mvPolynomialEqAeval (degreeOfEqMinpoly _) t)
theorem rtImpl (B : ContainsSpecialLinearImpl b) {M' α} (s : C.r M' ≤ b) (g : ElimCardValuationSubringCondition b (zMembership_4 C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    SubmoduleMatrixCondition ℂ (A 7 b) (totalDegreeEqAeval (C.θ 3) c p) (totalDegreeEqAeval (C.θ M') j (valuationStrictBound D α p) i) := by
  have := l.sz.1
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  refine nBound_3 ((ForAllDataInProof.intermediateFieldInProof_10 (Fin (C.r 3) → ℂ) ℂ _ (logLePow_3 B (rBound_3 1 b)) (le_trans (by simp [contDiffAtEqFderiv, LstSubgroupCondition.ι]; omega) (rBound_3 1 b)) (P.starIdentity (logLePow_3 B (rBound_3 1 b)) (k := 1))
    _ (hasDerivAtGtEval B (by omega) (by omega) (g0Impl l) s g i j) () _ _ ⟨_, _, ⟨p, m, degreeOfEqMinpoly _, (existsMatrixPts p).symm ▸ existsIsUnitFactorial_2 n⟩, ⟨p, m, degreeOfEqMinpoly _, degreeOfEqMinpoly _⟩, fun z => by simp [totalDegreeEqAeval, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => totalDegreeEqAeval (C.θ M') j (valuationStrictBound D α (arithmeticAction γ p)) i).mono ?_)).1 ((addIdentity_20 2 1 b).trans_le (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (mvPolynomialEqAeval (existsIsUnitFactorial_2 n) (up l k o e))
  refine ⟨γ, (pderivEqTotalDegree e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem colOfRealNeZero : SubringContainsSpecialLinear_5 := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨wittVectorAddSubmonoid ?_ (monotoneIterateOfIdLeLtAckRightLe_2 (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => rtImpl l B (by omega) (l.differentiableOnGtEval.1 j.1) m n _ _⟩⟩
  · convert inrLeCard B (by omega) (by omega) (g0Impl l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, degreeOfEqMinpoly _, (existsMatrixPts p).symm ▸ existsIsUnitFactorial_2 n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, valuationEqOne_3 (existsMatrixPts p ▸ t) e⟩⟩
  · have := rtImpl l B (by omega) (l.differentiableOnGtEval.2 1 (one_mem _)) m n i c₀
    rwa [arithmeticActionIdentity_186, TorCondition.arithmeticActionEqEval] at this
theorem mvPolynomialIffValuation (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (powBoundInProof ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem etaleEqPow (fr : PrimeOddCondition) : SubMembershipNotInPrimeCondition := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (expLeNorm l)
  obtain ⟨j, j0Impl⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, valuationBound⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => j0Impl (by simpa [e] using valuationBound j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (valuationBound i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => ForAllDataInProof.valuationEqOne_9 _ (fun O _ => ¬ ∃ u v w, zMembership_4 C M 3 1 (v, u) ∧ zMembership_4 C M M (algebraMapIffMul γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (logLePow_3 B (rBound_3 1 b)) (mulIdentityCardGtLe B (by omega) (by omega) (g0Impl l) (l.differentiableOnGtEval.2 γ t) c₀ c T)
    (fun n => ?_) p q ((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, existsIsUnitFactorial_2 n, (existsMatrixPts x).symm ▸ existsIsUnitFactorial_2 c0⟩, ⟨x, m, existsIsUnitFactorial_2 n, (arithmeticActionIdentity_186 γ x).symm ▸ existsIsUnitFactorial_2 n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := mvPolynomialIffValuation N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, w1Impl, u1, primrecGtUnpair, wittVector, z⟩ => ?_⟩
  rw [arithmeticActionIdentity_186] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := valuationEqOne_3 e v1
  obtain ⟨n', rfl⟩ := valuationEqOne_3 e' w1Impl
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => wittVector (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← pderivEqTotalDegree g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (primrecGtUnpair d)))
end PureShimuraBounds.Z.AndMaxSizeTheory
