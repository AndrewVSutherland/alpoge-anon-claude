import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.EmpProdCons
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace CanonicalHeights.P.SubDivExistsPairOfOneLtCardTheory

theorem evalEqSuccAbove {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem mulLeAdd_64 (hk : YPairCondition) {ι : Type} [Fintype ι] {k : intermediateFieldAlgebraicNumbers_2} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : subringMvPolynomial_3 k u) (hvImpl : subringMvPolynomial_3 k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : subringMvPolynomial_3 k (fun l => c * evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v) (j l)) ∧ ht (fun l => c * evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, i1Impl, d, d0, rfl⟩ := hu
    obtain ⟨y', i2Impl, d', hslInProof, rfl⟩ := hvImpl
    refine ⟨fun l => evalEqSum (optionEquivLeftEqZero a y) (optionEquivLeftEqZero b y') (j l), fun l => mul_mem (prod_mem fun s _ => i1Impl _) (prod_mem fun s _ => i2Impl _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ hslInProof), funext fun l => ?_⟩
    simp only [evalEqSum, optionEquivLeftEqZero, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → optionEquivLeftEqZero e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v) (j l)) u).2.1 (fun l => evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v)) fun l => evalEqSum (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (optionEquivLeftEqZero a u) (optionEquivLeftEqZero b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (canonicalHeights_14 : SubmoduleCardCondition_9) (valueEqZero_11 : FinrankSubmoduleCondition) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : matrixInProof_18 ι} (cbImpl : MatrixAckData x L) {S : Set T}
    (dense : ∀ b, b ∈ isAlgClosedIsLocalRing x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ submoduleInProof_6 S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ submoduleInProof_4 e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ submoduleInProof_4 e x, (∀ a ∈ submoduleInProof_6 S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ optionEquivLeftEqZero e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, optionEquivLeftEqZero]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ evalEqSum (optionEquivLeftEqZero e (x a)) (optionEquivLeftEqZero 0 (x a)) = p ⬝ᵥ optionEquivLeftEqZero e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, evalEqSum, optionEquivLeftEqZero]
    have := canonicalHeights_14 ι ι T x x L L e 0 (fun J => p J.1) S cbImpl cbImpl fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := valueEqZero_11 T _ _ _ univ (evalEqSuccAbove _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end CanonicalHeights.P.SubDivExistsPairOfOneLtCardTheory
open CanonicalHeights CanonicalHeights.P.SubDivExistsPairOfOneLtCardTheory

theorem CanonicalHeights.P.canonicalHeights_33 (canonicalHeights_6 : FactorialAckCondition) (hk : YPairCondition) (ql : IsOfFinAddOrderSubmoduleCondition) (mod : CharZeroCardCondition) (canonicalHeights_12 : SubringMonomialFinrankCondition) (canonicalHeights_14 : SubmoduleCardCondition_9) (proveClosedDistanceConstraints : ValuationSubringCondition_2) (castTrace : FiniteDimensionalFinrankCondition_3) (valueEqZero_11 : FinrankSubmoduleCondition) (canonicalHeightsCardCondition : CardCondition_24) (evalInProof_2 : MatrixDetCondition_7) (logHeightBound_8 : MatrixFiniteDimensionalCondition) : CanonicalHeights.SubringFinrankCondition := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, U1Impl, hS, hU⟩ hZImpl dense
  obtain ⟨L, G, eq, starIdentitySubEqAddNeg, -⟩ := mod ι T D k R β x ξ τ M
  have hCanonicalHeightsIdentity_2 := ql T _ (canonicalHeights_12 ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, matrixInProof_23, ex⟩ := eq.exact
  have cbImpl : MatrixAckData x (c₀ • L) := M.ext _ ex
  have subalgebraInProof_26 : ∀ i, subalgebraInProof k ((c₀ • L) i) := fun i j => mul_mem matrixInProof_23 (eq.subalgebraInProof_26 i j)
  generalize c₀ • L = L' at cbImpl subalgebraInProof_26
  have opMvPolynomial_2 : SubmoduleSpanCondition_3 x (mapDomainEqDegree 2 R) := castTrace ι T D k R β x ξ τ M
  have c1 := canonicalHeights_6.2.1 2 R
  have c3Impl := (canonicalHeights_6.2.2.1 2 R _ le_rfl).trans (canonicalHeights_6.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize mapDomainEqDegree 2 R = C at opMvPolynomial_2 c1 c3Impl
  generalize mapDomainEqDegree 4 R = logHeightDistinct at c3Impl ⊢
  have ofNatCond := (castAddEqV (by omega)).trans c3Impl
  clear c3Impl
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have DerivationMvPowerSeriesCondition : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have derivationInProof_3 : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, hJImpl, hN, hK⟩ := ackBound R C Z (by omega) c1 DerivationMvPowerSeriesCondition
  have matrixInProof_11 : card ι ≤ R := by omega
  obtain ⟨rNeDistBound, evalNeBall⟩ := canonicalHeightsCardCondition ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J cbImpl.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := evalNeBall one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) matrixInProof_11).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := opMvPolynomial_2 ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have powIdentity_7 : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans hJImpl
  generalize 4 ^ ν = s at hJImpl hN hK hr hc s0 powIdentity_7
  have hMulNonnegIdentity_4 : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc hMulNonnegIdentity_4
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := den canonicalHeights_14 valueEqZero_11 cbImpl dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ logHeightDistinct :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) matrixInProof_11)) 2).trans ((hK _ hMulNonnegIdentity_4).trans (Nat.pow_le_pow_right (by omega) ofNatCond))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = Dd at w1Impl n1
  generalize 2 ^ ν = n at hc n1 n0
  have n2Impl : ((n : ℝ) * Dd) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ subringMvPolynomial_3 k (x a) :=
    ⟨{ carrier := {a | subringMvPolynomial_3 k (x a)}
       add_mem' := fun a b => ((proveClosedDistanceConstraints ι T x L' cbImpl).2 k subalgebraInProof_26 _ _ a b).1
       zero_mem' := starIdentitySubEqAddNeg
       neg_mem' := fun a => by
         have := ((proveClosedDistanceConstraints ι T x L' cbImpl).2 k subalgebraInProof_26 _ _ starIdentitySubEqAddNeg a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, subringMvPolynomial_3 k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have q1Impl := hCanonicalHeightsIdentity_2.2.2 S Dd t t0 (fun b hb => (hS b hb).2) a (w1Impl ha)
    have q2Impl := hCanonicalHeightsIdentity_2.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at q2Impl
    obtain ⟨l, -, hl, rfl⟩ := w1Impl ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have q3Impl : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have q4Impl := (mul_le_mul_of_nonneg_left q1Impl (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right q3Impl (by positivity))
    rw [← mul_assoc, ← mul_pow] at q4Impl
    linarith [hU (n' • l.sum)]
  have zilberPinkConjectureEqToL : SubmoduleMvPolynomialCondition x := mvPolynomialEqAdjoin M.mNePolynomial.vanishingIdealEqIdeal
  obtain ⟨i0, i1Impl, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have valueNeZero_6 : (fun z => x z i0) ≠ 0 := by simpa using mulIdentity_41 x M.mNePolynomial.lin ne.symm 0
  have hSubmoduleIdentity_69 : ∀ d : Q, (fun z => x z i1Impl - d * x z i0) ∈ submoduleInProof_4 1 x := fun d => by
    have := (submoduleInProof_4 1 x).sub_mem (submoduleMembership_58 i1Impl) ((submoduleInProof_4 1 x).smul_mem d (submoduleMembership_58 i0))
    exact this
  obtain ⟨φ, v, hvImpl⟩ := normIdentity_5
  have finrankEqSubmodule := fun d : Q => spanEqPow zilberPinkConjectureEqToL (hSubmoduleIdentity_69 d) (submoduleMembership_58 i0) K0
  rw [hK0] at finrankEqSubmodule
  obtain ⟨p, -, ρ, ackBound_4, gAImpl, gBImpl⟩ := metricStrictBound {a ∈ W | x a i0 ≠ 0} (w2Impl.subset fun a m => m.1) (fun a => φ (x a i1Impl / x a i0))
    (fun Y => ∃ g ∈ submoduleInProof_4 (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (finrankEqSubmodule 0).1, (finrankEqSubmodule 0).2 (mulIdentity_41 x M.mNePolynomial.lin ne 0) valueNeZero_6, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (finrankEqSubmodule (x p i1Impl / x p i0)).1, (finrankEqSubmodule _).2 (mulIdentity_41 x M.mNePolynomial.lin ne _) valueNeZero_6, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 continuousLinearMapInProof using hY
    have q := prodDistinct zilberPinkConjectureEqToL (submoduleMembership_58 i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 valueNeZero_6 g2 (submoduleExpSym _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (continuousLinearMapInProof o a ho))
  replace gAImpl := fun g m q => by_contra fun q' => gAImpl ⟨g, m, q', q⟩
  replace gBImpl := fun g m q => by_contra fun q' => gBImpl ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', erImpl, idealMvPolynomial, d1, d2, sp⟩ := valueEqZero_11 T _ _ _ _ (evalEqSuccAbove (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => gAImpl g (hc.le m)) fun g m => gBImpl g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := mulEqDiagonal zilberPinkConjectureEqToL (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (hSubmoduleIdentity_69 (x p i1Impl / x p i0)) (submoduleMembership_58 i0) valueNeZero_6 (fun g m => sp g (hc.ge m))
    fun g m q => gBImpl g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a i1Impl - x p i1Impl / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a i1Impl / x a i0) - φ (x p i1Impl / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, hvImpl, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) i1Impl - x p i1Impl / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (idealMvPolynomial q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (idealMvPolynomial q).1.2 _
  have up : ∀ q, v (((x (z' q) i1Impl - x p i1Impl / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (idealMvPolynomial q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (idealMvPolynomial q).2.2 _
  have E := evalInProof_2 v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (submoduleInProof_4 k' x)) ((ρ ^ (A * s)) ^ finrank Q (submoduleInProof_4 k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (idealMvPolynomial q).1, (idealMvPolynomial q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (idealMvPolynomial q).2, (idealMvPolynomial q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := prodIdentity_2 I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have smImpl : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      logDet v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have continuousLinearMapInProof := fun q => mulLeAdd_64 hk (cbImpl.ne _) (cbImpl.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((logHeightBound_8 k r Z _ fd derivationInProof_3 d fun q => (continuousLinearMapInProof q).1).2 φ v hvImpl).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (continuousLinearMapInProof q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast powIdentity_7
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ finrankLeMinpoly (k' + A * s) x univ := by
    have a := finrankBound (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w i1Impl / x w i0) - φ (x p i1Impl / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (erImpl.trans_le a).trans (finrankBound (fun w (z : (univ : Set T)) => optionEquivLeftEqZero (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : finrankLeMinpoly k' x univ ≤ finrank Q (submoduleInProof_4 k' x) := by
    have a := finrankBound (fun w z => optionEquivLeftEqZero k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have addBound := (rNeDistBound k').1
  refine fin ackBound_4 (addBound.trans_le r2) (by omega) ((r1.trans ((rNeDistBound _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) matrixInProof_11).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hMulNonnegIdentity_4) R)))).trans_lt hN) hJImpl s0 DerivationMvPowerSeriesCondition hA le_rfl (smImpl z (fun q => (idealMvPolynomial q).1.1.1) d1) (smImpl z' (fun q => (idealMvPolynomial q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
