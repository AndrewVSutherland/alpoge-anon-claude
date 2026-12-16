import P.SiegelThetaBounds.MonodromyBounds.Nonnegative
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition SubGenBotBotMemCases boundConditionIff boundConditionIff_2 boundConditionIff_3)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open PureShimura.N (IsUnitCondition)
open PureShimura.L (idealIdentity)
variable {s : Sc} {D : Dt}
theorem subalgebraSubringClosedBall {c : ℕ} (h : factorialBoundContainsSpecial D c) : ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (a : AnalyticOnNhdBallMapsToKroneckerData g), a.subalgebraSubring → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqvInProof_4 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.analyticAtGtPolynomial j).comp ha.2.1 ha.2.2) t b)
theorem zeroAddMulOne {c : ℕ} (u : factorialBoundContainsSpecial D c) : subgroupSubalgebraSubmonoid D c := fun g R k a ha => by
  have h := subalgebraSubringClosedBall u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, locInProof_63, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => boundConditionIff.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := boundConditionIff_2.1 hb
      have r := h1.1
      have h6Impl : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ h6Impl j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) h6Impl, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact eqvY (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : BoundCondition InrInlCondition_2 (L.length * (k + 1) + 1) a (a.valuationStrictBound L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact boundConditionIff_3.2 (monoInterSubsetLeft ha rfl rfl fun t _ => (submoduleEqV_2 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (locInProof_63 δ List.mem_cons_self)).trans (boundCondition_4 (ih fun x hx => locInProof_63 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (boundConditionIff_3.2 (monoInterSubsetLeft (b := a.valuationStrictBound (δ.1 * L.prod.1)) (subalgebraSubring_4 (subalgebraSubring_4 ha _) _) rfl rfl fun t ht =>
          (submoduleIdentity_82 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.mvPolynomialIdentity_6 (by gcongr) (monoInterSubsetLeft (subalgebraSubring_4 ha _) rfl rfl fun _ _ => rfl)
end PureShimura.MonodromyBounds.PbImpl

namespace PureShimura.MonodromyBounds.Ab
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory Filter PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
open PureShimura.TorCondition (castInProof)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 powBoundInProof_75 matrixNormOneClass normOneClassMatrix iffCast powBoundInProof_26 traceLeCard_2 hIdentity_3 tracePos traceIdentity_15 fromBlocksIdentity traceCard matrixMulApply_2
  matrixMulApply)
variable {s : Sc} {D : Dt}
theorem idealIdentityCardMap (zzImpl : Z s D) : matrixInProof_7 s 15 (mulIdentity_491 D) := by
  have := zzImpl.nonnegativeInProof
  let W := (isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).adjugate
  have he := ((((MvPolynomialSubmatrixIdentity.existsArithmeticAbelianHeights (s := s) (w := fun (p : FlipCondition D.n ℝ × FlipCondition D.n ℝ) B => Bd B p.1 ∧ Bd B p.2) fun _ _ => And.left).submatrixIdentity
    (.const (C := spanInsert W) zzImpl.w)).submatrixIdentity (MvPolynomialSubmatrixIdentity.existsArithmeticAbelianHeights fun _ _ => And.right).algebraicIndependentEqZero).submatrixIdentity (.const zzImpl.kroneckerMapEqTrace.1)).up 3
  unfold MvPolynomialSubmatrixIdentity PureShimuraBounds.H.ExpLieCondition at he
  have := mulIdentity.mvPolynomialInProof_3 (s := s) (j := 3)
  generalize s.mvPolynomialInProof_3 3 = e at *
  obtain ⟨c, _, hc⟩ := existsIsUnitFactorial_2 s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((isKillingDistinct D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (detNeZero (R := ℝ) D.mem))
  have eW : spanInsert W * isKillingDistinct D.L ℝ = ((isKillingDistinct D.L ℤ).det : ℝ) ^ 2 • 1 := (spanInsertIdentity W (isKillingDistinct D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← spanInsertEqOne]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have toAffinePoint : ∀ a b, ((a * W * bᵀ * isKillingDistinct D.L ℤ).trace : ℤ) = fromBlocksIdentity (spanInsert W) (isKillingDistinct D.L ℝ) (spanInsert a) (spanInsert b) := fun a b => by
    rw [← matrixEqTrace_2]
    change (spanInsert _).trace = _
    rw [spanInsertIdentity, spanInsertIdentity, spanInsertIdentity]
    rfl
  refine ⟨c, ⟨subgroupEquivEval s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := TorCondition.posDefInProof o.1
  have q1Impl := natDegreeIdentity eW o.1
  have c0 : Commute (ad D.L ℝ y) (spanInsert v) := sub_eq_zero.1 ((spanInsertIffSubmodule p o y).2 o.2.2)
  have c1 : matrixInProof_21 D.L y * spanInsert v = spanInsert v * matrixInProof_21 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (FlipCondition D.n ℝ) := LinearMap.mulRight ℝ (spanInsert v) - LinearMap.mulLeft ℝ (spanInsert v)
  have hφ : ∀ z, φ (spanInsert z) = spanInsert (z * v - v * z) := fun z => by rw [spanInsertIdentity_3, spanInsertIdentity, spanInsertIdentity]; rfl
  let ContainsSpecialLinearPrimeCondition : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * isKillingDistinct D.L ℤ).trace
  let matrixInProof_960 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * isKillingDistinct D.L ℤ).trace
  have := SiegelModularVarieties.GaloisOrbitLemmas.idealIdentity_2 _ (fromBlocksIdentity (spanInsert W) (isKillingDistinct D.L ℝ)) (LinearMap.mulRight ℝ (matrixInProof_21 D.L y) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_21 D.L y)) φ n
    (fun i => spanInsert (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition) ((Int.castRingHom ℝ).mapMatrix matrixInProof_960)
    (fun u w => (q1Impl u w).trans ((congrArg _ (traceIdentity_15 (hIdentity_3 hH.inv.posSemidef) (subIsSymm o.1) _ _)).trans (q1Impl w u).symm))
    (fun u hu => (mul_pos δ0 (tracePos hH.inv hH hu)).trans_eq (q1Impl u u).symm)
    (LinearMap.ext fun z => by
      change matrixInProof_21 D.L y * (z * spanInsert v - spanInsert v * z) * matrixInProof_21 D.L y =
        matrixInProof_21 D.L y * z * matrixInProof_21 D.L y * spanInsert v - spanInsert v * (matrixInProof_21 D.L y * z * matrixInProof_21 D.L y)
      linear_combination (norm := noncomm_ring) -(matrixInProof_21 D.L y * z * c1) - c1 * z * matrixInProof_21 D.L y)
    (fun u => (q1Impl _ _).trans_le ((mul_le_mul_of_nonneg_left ((traceCard hH (valuationBound_7 p) (primrecGtPair p o) (natDegreeEqEval p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (q1Impl u u).symm)))) li
    (fun i => submoduleIdentity_59 x ▸ matrixMemSubmodule_3 o.1 st (spanInsertMemSubmodule ⟨i, rfl⟩)) (fun i j => ⟨toAffinePoint _ _, by rw [hφ, hφ]; exact toAffinePoint _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (uMembership_2 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition).adjugate * (Int.castRingHom ℝ).mapMatrix matrixInProof_960).trace =
      ((ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have b1Impl : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := traceLeCard_2 (he (spanInsert (x i), spanInsert (x j)) B hB ⟨iffCast.2 (hx i), iffCast.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (toAffinePoint (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) b1Impl
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : FlipCondition m ℤ}, Dv l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (matrixMulApply_2 _ fun i j =>
      t (matrixMulApply (matrixMulApply (matrixMulApply (zModIntCastZmodEqZeroIffDvd (hl i)) W) (x j * v - v * x j)ᵀ) (isKillingDistinct D.L ℤ))))
end PureShimura.MonodromyBounds.Ab
