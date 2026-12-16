import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.SiegelThetaBounds.MonodromyBounds.MatrixRadicalDecreasingBy
import P.MixedShimuraVarieties.LieAlgebraLifts.LieDefCommute
import P.SiegelThetaBounds.MonodromyBounds.AckMembership
import P.SiegelThetaBounds.MonodromyBounds.FinrankCard
import P.SiegelThetaBounds.MonodromyBounds.OfNatLeNatCastNatAbs
import P.MumfordTateHeights.ThetaFunctions.CardMatrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.DvdNatAbsTraceTransposeTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.MonodromyBounds PureShimura.MonodromyBounds.Ab PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 normSubLeAddLeAdd normOneClassMatrix powBoundInProof_26 tracePos fromBlocksIdentity)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {n : ℕ}
theorem sumMemSubmodule_7 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 2 submoduleInProof_30, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := PureShimuraBounds.H.starRingEndEqPadicAlgCl (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, toOverBaseChange, mvPolynomialAeval_74⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact toOverBaseChange (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (mvPolynomialAeval_74 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert f3Impl.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem wEqCast {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (W K : FlipCondition n ℤ) (q : n ≤ submoduleInProof_30) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30,
    ∀ (τ : Type) (x : τ → FlipCondition n ℤ) (B : ℝ), 2 ≤ B → (∀ i, Bd B (x i)) →
    (∀ u : FlipCondition n ℚ, (∀ i, Commute (isAlgebraicIff (x i)) u) → (∀ z, (∀ i, Commute (isAlgebraicIff (x i)) z) → (u * (isAlgebraicIff W * zᵀ * isAlgebraicIff K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : FlipCondition n ℤ), (∀ z, (∀ i, Commute (isAlgebraicIff (x i)) (isAlgebraicIff z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, Dv l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, q1Impl, hc⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 3) (sumMemSubmodule_7 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))
  obtain ⟨c₁, q2Impl, H⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin n) submoduleInProof_30 factorialBoundIdentity q)
  obtain ⟨a, q3Impl, ha⟩ : ∃ a ≤ PureShimuraBounds.A 2 submoduleInProof_30, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    PureShimuraBounds.H.starRingEndEqPadicAlgCl (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, q4Impl, hk⟩ : ∃ k ≤ PureShimuraBounds.A 5 submoduleInProof_30, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * submoduleInProof_30 * submoduleInProof_30 * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * submoduleInProof_30 * submoduleInProof_30 + (a + 2) * c₁, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    PureShimuraBounds.H.starRingEndEqPadicAlgCl (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun τ x B hB hx nd => ?_⟩
  have b1Impl := one_le_two.trans hB
  let S : Set (FlipCondition n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, Bd (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : Bd 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact xLePow (normSubLeAddLeAdd (cardInProof_3 this (hx i)) (cardInProof_3 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : FlipCondition n ℚ, (∀ s ∈ S, (u * isAlgebraicIff s).trace = 0) ↔ ∀ i, Commute (isAlgebraicIff (x i)) u := fun u => by
    have e : ∀ i a b, (u * isAlgebraicIff (single a b 1 * x i - x i * single a b 1)).trace = (isAlgebraicIff (x i) * u - u * isAlgebraicIff (x i)) b a := fun i a b => by
      rw [← singleEqMul_5, isAlgebraicIff, Matrix.map_sub _ Int.cast_sub, ← isAlgebraicIff, ← isAlgebraicIff, mulIdentity_7, mulIdentity_7, show isAlgebraicIff (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have smImpl := (H (Submodule.span ℚ (isAlgebraicIff '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, prodEqMul⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (isAlgebraicIff (x i)) (isAlgebraicIff z)) ∧ Bd ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ b1Impl (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ b1Impl (by omega))
    · exact (cardInProof_3 (cardInProof_3 (fun i j => (le_max_left _ _).trans (hC (i, j))) (normOneClassMatrix (xLePow h (ThetaFunctions.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ b1Impl (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * isAlgebraicIff s).trace = 0 := fun s m => (traceIdentity_52 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : FlipCondition n ℚ, (of (Function.curry u) * (isAlgebraicIff W * zᵀ * isAlgebraicIff K)).trace = ((isAlgebraicIff K * of (Function.curry u) * isAlgebraicIff W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (ThetaFunctions.Z.traceEqZero_3 ?_ (smImpl fun y hy => ThetaFunctions.Z.traceEqZero_3 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [mulIdentity_7, mulIdentity_7]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => prodEqMul l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← traceIdentity_52]
  · exact singleEqMul_5 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem existsFilterFactorialBound (addBound_3 : F.LieSubmoduleCondition) {D : Dt} {R : ℕ} (z : PureShimuraBounds.H.SizedSubringUnivDescPochhammerClass D R) : ∃ c ≤ PureShimuraBounds.A 15 R, MixedShimuraBounds.R.canonicalHeightsCanonicalHeights_19 D c := by
  obtain ⟨c, q, hc⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 15) (wEqCast (PureShimuraBounds.ValInvImpTheory.factorialBound z.factorialBound (j := 6)) (isKillingDistinct D.L ℤ).adjugate (isKillingDistinct D.L ℤ) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 z.sz.1) fun p =>
    max_le (le_trans (show |(((isKillingDistinct D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((isKillingDistinct D.L ℤ).det * (isKillingDistinct D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (detNeZero (R := ℝ) D.mem))))) ((PureShimuraBounds.H.G.zzImpl z).w _ _))
      ((PureShimuraBounds.H.G.zzImpl z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := commuteZeroRight o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 V ∧ ∀ U', D.Sub U' → submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ submoduleInProof_2 (aaImpl x) ⊓ D.pp y ≤ submoduleInProof_2 U'}, subSInf fun _ => And.left, fun x a => submoduleIff_9.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.valuationPrimes V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ submoduleInProof_2 V, a ∈ finiteDimensionalNeIsIntegral x := fun a m => submoduleIff_58.1 (submoduleIff_2.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨submoduleIff_58.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (addBound_3 D V y t.1).1
  obtain ⟨p, hp⟩ := existsSingleMatrixIff d
  have δ0 : ((isKillingDistinct D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (detNeZero (R := ℝ) D.mem)
  have eW : ∀ u z : FlipCondition D.n ℝ, (u * (spanInsert (isKillingDistinct D.L ℤ).adjugate * zᵀ * spanInsert (isKillingDistinct D.L ℤ))).trace =
      (isKillingDistinct D.L ℤ).det * fromBlocksIdentity (isKillingDistinct D.L ℝ)⁻¹ (isKillingDistinct D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (spanInsert (isKillingDistinct D.L ℤ).adjugate) isUnitDet_3, show spanInsert _ * isKillingDistinct D.L ℝ = _ from (spanInsertIdentity _ (isKillingDistinct D.L ℤ)).symm,
      adjugate_mul, show spanInsert (_ • 1) = _ • spanInsert 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, spanInsertEqOne, SiegelModularVarieties.GaloisOrbitLemmas.G.traceIdentity_14]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have eCImpl : matrixInProof_4 (isNilpotentMemSubmodule D (isAlgebraicIff p * (isKillingDistinct D.L ℚ)⁻¹) (isAlgebraicIff v)) = isNilpotentMemSubmodule D (spanInsert p * (isKillingDistinct D.L ℝ)⁻¹) (spanInsert v) := by
    rw [inv_eq_left_inv (show matrixInProof_4 (isKillingDistinct D.L ℚ)⁻¹ * isKillingDistinct D.L ℝ = 1 by
      rw [show isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) from (matrixEqCast_2 (isKillingDistinct D.L ℤ)).symm, ← mulIdentity_4, matrixInProof_58, matrixEqOne]), ← matrixEqCast_2, ← matrixEqCast_2, ← mulIdentity_4]
    exact singleCastEq (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, prodEqMul⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := matrixEqOne_6 (TorCondition.xMemPts o.1).1
    have f := natDegreeIdentity (δ := 1) ((nonsing_inv_mul _ isUnitDet_3).trans (one_smul _ _).symm) o.1 (matrixInProof_4 u) (matrixInProof_4 u)
    have q := commuteSpanInsert_2 k (fun i => matrixMemSubmodule_3 o.1 st (spanInsertMemSubmodule ⟨i, rfl⟩)) (commuteSpanInsert a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (tracePos (TorCondition.posDefInProof o.1).inv (TorCondition.posDefInProof o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((eW _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commuteInProof_18 q ψ))))
    rw [← transpose_map, ← mvPolynomialEqMul_3, ← mvPolynomialEqMul_4, ← mvPolynomialEqMul_3, matrixEqCast_2, matrixEqCast_2]
    exact map_sum ψ _ _
  generalize hC : isNilpotentMemSubmodule D (isAlgebraicIff p * (isKillingDistinct D.L ℚ)⁻¹) (isAlgebraicIff v) = C at eCImpl
  obtain ⟨r, w, e⟩ := arithmeticActionSubring.monicEqAlgebraMap fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (aIdentity hp t.1 (eCImpl.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have vAddRingChar : isAlgebraicIff (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, vAddRingChar.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((prodEqMul l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => zModIntCastZmodEqZeroIffDvd (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← matrixEqTrace_2, show SiegelModularVarieties.matrixInProof_33 _ = _ from spanInsertIdentity _ _, spanInsertIdentity, spanInsertIdentity, show spanInsert zᵀ = (spanInsert z)ᵀ from rfl, eW, ← matrixEqCast_2 (of _), vAddRingChar,
    show matrixInProof_4 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • matrixInProof_4 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, eCImpl,
    supportIdentity hp fun a m => h5 a m _ (matrixEqCast_2 z ▸ commuteSpanInsert q), smul_zero, mul_zero, Int.cast_zero]
end MixedShimura.DvdNatAbsTraceTransposeTheory
namespace PureShimura.MonodromyBounds.CommuteFourTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.H PureShimura.MonodromyBounds.Ab
open PureShimura.TorCondition (castInProof submoduleBound)
open PureShimura.AdelicGaloisAction (matrixInProof_96)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (submoduleIffMul matrixSumApplyEq)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow matrixInProof_122)
open MixedShimura (ValuationPrimesCastCondition)
def subgroupSubalgebraSubmonoid_2 (D : Dt) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubmoduleAddSubgroupCondition => h D
def canonicalHeightsSubgroupSubalgebra_2 (D : Dt) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : F.CanonicalHeightsImpl ∧ SubmonoidCondition ∧ MixedShimura.SubgroupSubalgebraStabCondition => submonoidClosureMembership h.1 h.2.1 h.2.2 D
def canonicalHeightsSubgroupSubalgebra (D : Dt) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : F.LieSubmoduleSubmoduleCondition ∧ F.LieValuationPrimesCondition ∧ ContainsSpecialLinearCardCondition => existsAddSubgroup_3 h.1 h.2.1 h.2.2 D
variable {D : Dt} {c c₁ c₂ : ℕ}
theorem subgroupSubalgebra_31 (lv : F.CanonicalHeightsImpl) (aevalEqSpan : PureShimuraBounds.H.subgroupSubalgebra_3 D c₁) (cg : MixedShimuraBounds.R.canonicalHeightsCanonicalHeights_19 D c₂) : canonicalHeightsSubgroupSubalgebra_2 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh hSubmoduleEqSubmoduleMatrix hn hp st lieLeNorm toAffinePoint ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := aevalEqSpan H σ σ' A y B hB hy sh hSubmoduleEqSubmoduleMatrix
  obtain ⟨sub, e⟩ := linearIndependentMemSubmodule hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (bLePow_2 hB _)) (fun i => xLePow (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (fderivEqZero lv F hs lieLeNorm st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => diagonalIdentity_2 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩))⟩)) toAffinePoint ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem genMulMembership_2 (lv : F.CanonicalHeightsImpl) (eq : AevalIdentityArithmeticAction) (un : MatrixIsNilpotentCondition) (rr : canonicalHeightsSubgroupSubalgebra_2 D c) : subgroupSubalgebraSubmonoid_2 D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh notBallCountable => ⟨fun hSubmoduleEqSubmoduleMatrix ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := mulMembership_9 (ρ := ρ) gen
    have constantCoeffEqAdd : Stab (Dd b b) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
      (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => proveClosedDistanceConstraints_2 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, prodEqMul, maxLeMaxRightMap⟩ := (rr G _ ρ 𝒯 F s hs _ _ (aevalIdentity_36 ρ A) 1 B U N v (s true - s false) hB (xLePow matrixInProof_122 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hSubmoduleEqSubmoduleMatrix a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => subIdentity_12 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
        rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, valueEqZero_5, sub_zero] at k)).symm).resolve_left notBallCountable
    exact ⟨w, m, m0, m1, prodEqMul, fun l q hl => maxLeMaxRightMap l q (commuteInProof_13 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mulMemSubmonoidClosure (top γ)
    have cjImpl : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have ssImpl : Stab (Dd (s false) (s false)) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := uMembership_2 _ _ fun z hz => by
      obtain ⟨Z, z1Impl, z2Impl⟩ := F.split
      rw [← subIdentity_12 _ _ Z Z]
      refine add_mem (z2Impl _ st s hs _ (spanInsertMemSubmodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := arithmeticActionEqSpanInsert lv (ρ false (γ * T * γ⁻¹)) Z
      rw [z1Impl] at this
      simp only [cjImpl]
      rw [mulIdentity_55, congrArg (· * spanInsert _) this, mul_assoc, integrableGtNorm, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction (ρ false T).1 (s false)) hB hT sh sh hn hp ssImpl st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left notBallCountable).imp fun w ⟨m, m0, m1, prodEqMul, maxLeMaxRightMap⟩ =>
        ⟨m, m0, m1, prodEqMul, fun l q hl => maxLeMaxRightMap l q ?_⟩
    · have m' : Commute (spanInsert (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ subgroupInProof_35 z from h _ (spanInsertMemSubmodule yMemSubmonoidClosure))
      have := (h _ (ssImpl _ (spanInsertMemSubmodule yMemSubmonoidClosure))).mul_left m'
      rw [mulIdentity_55, sub_mul, mul_assoc (ad D.L ℝ _), auxTerm, mul_one, ← arithmeticActionEqSpanInsert lv, ← subIdentity] at this
      exact this
    · rw [mulVec_sub, valueEqZero_5, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (TorCondition.aevalMemO (subgroupEquiv_2 lv _) hn.1)).1 k
      have finrankEqSubmodule : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (TorCondition.arithmeticActionEqEval _).symm
        | succ k ih => rw [pow_succ, TorCondition.arithmeticActionIdentity, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (finrankEqSubmodule k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [cjImpl] using hl γ
theorem haMatrix_2 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (colLeSpan : PureShimuraBounds.H.G.mulIdentity_331 D c) : canonicalHeightsSubgroupSubalgebra D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, k2Impl, ne, k1Impl, k4, inlEqMvPolynomial, z⟩ ha' hd hN hn => ?_
  have analyticAtGtPolynomial : ∀ {U y}, D.SubSubmoduleCondition U y → D.IntegralIdentityLogCondition (matrixInProof_96 D U U) y := fun o => ⟨o.1, subMatrix_2, submoduleIff_32.2 o.2.2⟩
  have pf := ((dimInProof_2 D V _).2 k2Impl).2.1
  have m1 : V ≤ D.subDep (s false) := k2Impl.2 _ (subDep_2 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    submoduleIff_32.2 ((spanInsertIffSubmodule p (submoduleSpanInduction ha.1) _).1 (z a m))).trans (valuationBound_6 ha.1 ha.2))
  have o' := submoduleSpanInduction ha'.1
  have m0 := (((dimInProof_3 D U' _ o').2.1 _ (submoduleSpanInduction (analyticAtGtPolynomial o')) fun _ m => ⟨m.1, submoduleBound (fun a q => submoduleIffMul.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (valuationBound_6 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analyticAtGtPolynomial hn).2.2 (analyticAtGtPolynomial o').2.2⟩
  have prodEqMul : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have maxLeMaxRightMap : D.subDep (τ false) ≤ matrixInProof_96 D W W := sInf_le (analyticAtGtPolynomial (inlEqMvPolynomial τ hτ)).2
  obtain ⟨M, n1, n2Impl⟩ := colLeSpan U' V _ N' hn k2Impl.1 prodEqMul (fun z q => wMembership_9 pf le_rfl fun a h => wLeMatrix k2Impl (inlEqMvPolynomial s hs) k1Impl k4
    (wMembership_9 pf k1Impl (fun a h => maxLeMaxRightMap (ha'.2 z q a (prodEqMul h))) a h)) pf hd
  refine ⟨V, M, ne, k2Impl, m1, n2Impl, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.MonodromyBounds.CommuteFourTheory
namespace PureShimura.MonodromyBounds.CommuteFourTheory
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric PureShimura.MonodromyBounds.PbImpl
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv existsMulIdentityExp)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.G (ncardLeNcardToFiniteMap expBound_27)
open MixedShimura (ValuationPrimesCastCondition)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
def ackMembership_5 (D : Dt) (c₀ : ℕ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : F.LieSubmoduleSubmoduleCondition ∧ F.LieValuationPrimesCondition ∧ ContainsSpecialLinearCardCondition ∧ AevalIdentityArithmeticAction ∧ MvPolynomialSubgroupCondition_3 ∧ IsHomogeneousAevalCondition ∧ SubmonoidCondition ∧ SubmoduleAddSubgroupCondition ∧ ExpLieCondition =>
  ackMembership h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : Dt} {c₀ c₁ c₂ c₃ c₄ diagonalInProof_6 c1 c2 : ℕ}
theorem existsFullValuationSubring (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (valuationEqOne_5 : PureShimuraBounds.H.subgroupSubalgebra_4 D c₁) (genMulMembership : subgroupSubalgebraSubmonoid_2 D c₂) (fin : finAckMembership D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : canonicalHeightsSubgroupSubalgebra D c₄) (genIdentity : PureShimuraBounds.H.submonoidSubgroupSubalgebra D c₀ diagonalInProof_6) : ackMembership_5 D c₀ (c₃ + (diagonalInProof_6 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp smImpl => ?_
  have G := P.valuationLtOne evalEqZero_3
  have hY := P.two
  have ms := subsetClosureMemMem (R := R) P.evalEqFderiv.1 hs
  have notBallCountable : ¬ addSubgroupInProof_2 (asIdealLeFinrank R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := genIdentity g R Γ _ A a Y G hb
    refine smImpl (sizeInProof_2 ?_ (en _ _ (hY.trans (bLePow_2 hY diagonalInProof_6)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) diagonalInProof_6.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := expBound_27 hY
  have l1 := bLePow_2 e0 c₁
  have l2Impl := l1.trans (bLePow_2 (e0.trans l1) c₁)
  have expLeNorm := l2Impl.trans (bLePow_2 (e0.trans l2Impl) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((valuationEqOne_5 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have valuationLePow := fun j (γ : D.subMembership 3) q n => ((sz _ (m0 j) _ (arithmeticActionMembership γ (m0 j)) q _ l2Impl n).2 _ γ.2 rfl).imp (expBound_10 · (up l2Impl))
    (expBound_10 · (up l2Impl))
  have s0 : submoduleInProof_7 (rangeInclusion R Γ false) A _ := fun γ m => valuationLePow false _ (P.eq γ m false) (hb.trans l2Impl)
  obtain ⟨r1, r2⟩ := genMulMembership Γ _ _ A _ G.evalEqZero_3 G.gen (e0.trans expLeNorm) _ ms U N v (L.submoduleSpanInduction ha.1) hp s0 notBallCountable
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (diagonalInProof_6 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b submoduleInProof_8 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : submoduleInProof_7 (rangeInclusion R Γ true) A _ := fun γ m => valuationLePow true _ (P.eq γ m true) ((sz _ (submoduleInProof_8.2 true) _ (m0 true) (singleSubalgebra (q true)) _ l1
      ((sz _ (m0 false) _ (submoduleInProof_8.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := r1 s1 ⟨b, submoduleInProof_8⟩ ne
    refine expLeExpFactorialMap w (fun l p k => injectiveRingHom_2 (G := Γ) mvPolynomialInProof _ (k3 l p) fun u z v' => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four true) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans expLeNorm)) s1 s0 k1Impl k2Impl)
    obtain rfl : fractionRingAlgebraMap l u = v' := by simpa using a 1
    exact a
  · have traceEnd := (valuationLePow false _ q (hb.trans l2Impl)).1
    obtain ⟨u, m, mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := r2 T traceEnd ne
    exact expLeExpFactorialMap w (fun l p k => injectiveRingHom_2 (G := Γ) mvPolynomialInProof _ (k3 l p) fun u z => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four false) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) traceEnd s0 s0 k1Impl k2Impl)
theorem submoduleConditionWittVectorMap (lv : F.CanonicalHeightsImpl) (h1 : subgroupSubalgebra_9 D c₀ c1) (h2 : ackMembership_5 D c₀ c2) (d : Type) [Fintype d] : MixedShimuraBounds.R.submonoidSubgroupSubalgebra_2 D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 => ?_
  obtain ⟨r, y, n, β, mapsToIdentity, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7
  refine ⟨r, y, n, β, mapsToIdentity, T, hP, fun s hs U N v K κ b1Impl b2Impl => or_iff_not_imp_left.2 fun hsmImpl => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1Impl : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1Impl (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1Impl (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.valuationStrictBound fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (mulVecLinIff α b1Impl)
    (Ab.mulVecLinInProof_4 (subgroupEquiv_2 α) b2Impl) fun k => hsmImpl (sizeInProof_2 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmeticActionIdentity_2 α.1 (R.pt false s.2.1) ▸ arithmeticActionInProof_5 α⁻¹ k))
  have evalIdentity : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (arithmeticActionIdentity _ _ _).trans (congrArg _ (arithmeticActionIdentity_2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => (∃ b, subfieldInProof_3 D (fun u => R.pt false (β i u).1) b ∧
      subfieldInProof_3 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ true := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ⟨b, l1, l2Impl⟩ => subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l => impComap α fun w k v' => ?_)
      ((H i).1 (arithmeticAction α.1 b) ?_ ?_ fun z => ne ?_)
    · refine ncardLeNcardToFiniteMap (fun γ q => ?_) cc (k (fractionRingAlgebraMap l (α * (κ i)⁻¹).1.1 * v' * fractionRingAlgebraMap l (α * (κ i)⁻¹).1⁻¹.1))
      have := mulIdentity_270 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have addBound_2 : ∀ γ : D.subMembership 3, Continuous (arithmeticAction γ.1) := fun γ => (L.idealIdentity ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.colIdentity i).2 (t * I) (by simpa [HsInProof] using ht), rfl⟩), fun _ => arithmeticActionMembership α l1.1⟩
      cases j
      · exact ((addBound_2 α).tendsto _).comp l1.2
      · have := ((addBound_2 (α * (κ i)⁻¹)).tendsto _).comp l2Impl.2
        rw [evalIdentity] at this
        exact this
    · rintro (_ | _)
      · exact eqvArithmeticAction α ((hE i false).2 b l1)
      · have := eqvArithmeticAction (α * (κ i)⁻¹) ((hE i true).2 _ l2Impl)
        rw [evalIdentity] at this
        exact this
    · exact (arithmeticActionIdentity_2 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (evalIdentity i _).symm)).trans (arithmeticActionIdentity_2 _ _))
  have A2 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ false := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l => impComap α fun w k _ => ncardLeNcardToFiniteMap (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (arithmeticActionIdentity_53 α _ _)).mpr (eqvArithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := mulIdentity_270 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← mulIdentity_25 l α.1.1, ← mulIdentity_25 l (α.1.1 * w)] at this
    exact this
  refine expLeExpFactorialMap ?_ (fun l p k => ?_) (addGt_78 (n + n) (existsMulIdentityExp _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ hW1Impl three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have e3Impl := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) hW1Impl))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := equivLeCard (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => exactsImpGt fun a => exactsImpGt ((k.2 i).1 a), fun i => exactsImpGt (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem analyticAtFactorialBound (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (powBoundLeTrans : MonodromyFramework.MatrixIntermediateFieldCondition_3) (bp : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearMvPolynomial) (two : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearNcardCondition_2) (ind : SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition)
    (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (g1 : PureShimuraBounds.H.submonoidInProof) : MixedShimuraBounds.R.IdealMvPolynomialCondition_13 := fun D R c₀ d _ z analyticAtInProof => by
  have factorialBoundIdentity := z.factorialBound
  obtain ⟨⟨_, l1, eq⟩, ⟨_, l2Impl, aevalEqSpan⟩, ⟨_, expLeNorm, gp⟩, -, -, ⟨_, addLePow_2, ch⟩, _, powerSeriesCardLe, genIdentity⟩ := g1 D R c₀ z analyticAtInProof
  obtain ⟨_, logLeMul, cg⟩ := MixedShimura.DvdNatAbsTraceTransposeTheory.existsFilterFactorialBound addBound_3 z
  obtain ⟨_, argumentInProof_5, bp⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (bp R factorialBoundIdentity)
  obtain ⟨_, dimInProof_5, two⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (two R factorialBoundIdentity)
  obtain ⟨_, mulVecLinArithmeticAction, us⟩ := z.us
  have hLogIdentity_59 := PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity z.sz
  have hLogEqBy_40 := z.sz.1
  refine ⟨_, ?_, submoduleConditionWittVectorMap lv (submoduleInProof_182 powBoundLeTrans ind bp (ackBoundTwo two) ch (mapsToBall us) (eqvBall us) (expPos _ _ _))
    (existsFullValuationSubring evalEqZero_3 eq (genMulMembership_2 lv valuationEqOne_5 subIdentityEval (subgroupSubalgebra_31 lv aevalEqSpan cg)) (existsSubmonoidClosure aevalEqSpan gp) (haMatrix_2 dimInProof_3 dimInProof_2 (OfRealHomEqCoeDiagonalMulVecSingleTheory.mulIdentityDet D)) genIdentity) d⟩
  clear eq aevalEqSpan gp cg ch genIdentity bp two us
  exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
end PureShimura.MonodromyBounds.CommuteFourTheory
