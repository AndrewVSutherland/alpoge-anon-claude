import Mathlib
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates
open Matrix MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition ValuationSubringOverCondition_4 MvPolynomialAevalCondition_7 AlgebraicIndependentUnivCondition_2 MvPolynomialIdealCondition_4 AlgebraicIndependentUnivCondition

section
variable (D : Dt)

theorem differentiableOnConstGt_2 (c : ℂ) : D.OpensDifferentiableAtToMulData (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem addGt_57 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem subGt_21 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem mulGt_63 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem subringGt_28 (M k : ℕ) : D.subringInProof_4 M k (fun _ => 0) :=
  ⟨⟨differentiableOnConstGt_2 D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem subringGtAdd {M k : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.subringInProof_4 M k f) (hg : D.subringInProof_4 M k g) :
    D.subringInProof_4 M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨addGt_57 D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have hRightNeZeroOfMulDistinct : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') hRightNeZeroOfMulDistinct).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem subringGtMul_5 {M k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (c : ℂ) (hf : D.subringInProof_4 M k f) :
    D.subringInProof_4 M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨mulGt_63 D (differentiableOnConstGt_2 D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem subringGtMul_3 {M k k' : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.subringInProof_4 M k f) (hg : D.subringInProof_4 M k' g) :
    D.subringInProof_4 M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨mulGt_63 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem subringGtSub_3 {M k : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.subringInProof_4 M k f) (hg : D.subringInProof_4 M k g) :
    D.subringInProof_4 M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact subringGtAdd hf (subringGtMul_5 (-1) hg)

theorem subringGtSum {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (hf : ∀ i, D.subringInProof_4 M k (f i)) :
    D.subringInProof_4 M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subringGt_28 (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact subringGtAdd (hf i) ih

theorem subringGt_19 {M k r : ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.subringInProof_4 M k (u · l)) (x : Fin r → ℂ) :
    D.subringInProof_4 M k (fun y => x ⬝ᵥ u y) := by
  show D.subringInProof_4 M k (fun y => ∑ l, x l * u y l)
  exact subringGtSum Finset.univ (fun l y => x l * u y l) (fun l => subringGtMul_5 (x l) (hu l))
end

theorem starRingEndIdentity_28 {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem mulIdentity_851 (D : Dt) {n : ℕ} (H V : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.OpensDifferentiableAtToMulData (H · j))
    (hV : ∀ j, D.OpensDifferentiableAtToMulData (V · j)) (hNeInProof : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ, D.OpensDifferentiableAtToMulData ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ piTensorProductInProof using hH
  choose χ hχ specOfHom_2 using hV
  replace piTensorProductInProof : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := piTensorProductInProof
  replace specOfHom_2 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := specOfHom_2
  let Φ : MatrixMvPolynomialCondition D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← piTensorProductInProof _ y hy, ← specOfHom_2 _ y hy]
    exact starRingEndIdentity_28 (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact hNeInProof y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← piTensorProductInProof j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z hZImpl hZs
      obtain ⟨y', hy', rfl⟩ := hZs
      have hHyDistinct : H y' j₀ ≠ 0 := by rw [piTensorProductInProof j₀ y' hy']; exact hZImpl
      rw [key y' hy' j₀ hHyDistinct, div_eq_mul_inv, piTensorProductInProof j₀ y' hy', specOfHom_2 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, piTensorProductInProof j₀ y hy, specOfHom_2 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem addLePow_87 (n₀ N starRingEndInProof_11 Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : starRingEndInProof_11 ≤ n₀)
    (hMBound_16 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ starRingEndInProof_11) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have c3Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT2Impl : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast hMBound_16) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have hMulLeT_2 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ starRingEndInProof_11 := by exact_mod_cast hr'
  have hAddEqReal : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ starRingEndInProof_11 := h1
      _ ≤ T * T ^ N ^ 2 * T ^ starRingEndInProof_11 := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (Nat.pow_le_pow_left hN 2)) hT0Impl)
            (pow_le_pow_right₀ coefficientNormInProof hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn hAddEqReal (by positivity) hT0Impl
      _ = T ^ e := by rw [he]; ring
  have hTe : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ coefficientNormInProof (by rw [he]; omega)
  have kInProof : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have hcoordEach_2 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have hMulEqMulNonneg_39 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) hMulEqMulNonneg_39
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem posFintypeCardLeFinrank : YUConditionCondition := by
  intro leAddOfNonnegLeft n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ hDn hMBound_16 hE k r' n u h g k' S B hB0 hS hu hli hg hMulEqOne_3 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : existsFderivContDiff D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (leAddOfNonnegLeft D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ existsFderivContDiff D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantHImpl : ∀ j, D.subringInProof_4 M k' (g · j) := fun j => (hg j).1
  choose aaImpl haaImpl using fun j => (hg j).2
  let H : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ := fun y j => aaImpl j ⬝ᵥ u y
  have hunitInProof_7 : ∀ j, D.subringInProof_4 M k (H · j) := fun j => subringGt_19 hu (aaImpl j)
  have logDiscr_6 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => haaImpl j y hy
  have hAlgebraMapDistinct : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => logDiscr_6 y hy ▸ (hMulEqOne_3 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (hMulEqOne_3 y hy).2
    exact ⟨t, fun i => by rw [ht, logDiscr_6 y hy]; rfl⟩
  have hsuImpl : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, PowLePowRightOneLeTwoCondition B (t * u y l) := fun y => (hH y y.2).1.2
  have eqnCutSubIff : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, PowLePowRightOneLeTwoCondition B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (ConsInjectiveIffLinearIndependentTheory.aevalIff : PowLePowRightOneLeTwoCondition B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose injectiveIdentity hInjectiveIdentityEqISupNonneg hsuImpl using hsuImpl
  choose tg starRingEndInProof_10 eqnCutSubIff using eqnCutSubIff
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (injectiveIdentity p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (injectiveIdentity p.1 * u p.1 q.2)
  have toExtInProof_20 : ∀ p q, PowLePowRightOneLeTwoCondition (B + B) (R p q) := by
    intro p q
    show PowLePowRightOneLeTwoCondition (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (injectiveIdentity p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (injectiveIdentity p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact ConsInjectiveIffLinearIndependentTheory.mul (eqnCutSubIff _ _) (hsuImpl _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using ConsInjectiveIffLinearIndependentTheory.mulEqSubmonoid (ConsInjectiveIffLinearIndependentTheory.mul (eqnCutSubIff p.1 p.2.2) (hsuImpl p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff
  let V : ((Fin n × Fin r') → ℂ) → MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have hStarRingEnd_5 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * injectiveIdentity p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => aaImpl q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [hStarRingEnd_5]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * injectiveIdentity p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hspanImpl := ConsInjectiveIffLinearIndependentTheory.hzkImpl (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) toExtInProof_20 hrank x₀ hx₀
  obtain ⟨v, ⟨aevalPderiv_4, hValuationEqOne_3⟩, y₂, hy₂, j₂, hvne⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, PowLePowRightOneLeTwoCondition (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v hvImpl => show v ∈ Z from hc v hvImpl) hspanImpl
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact hAlgebraMapDistinct y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have hSeq : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := aevalPderiv_4 (⟨y, hy⟩, i, j)
      rw [hStarRingEnd_5] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (starRingEndInProof_10 ⟨y, hy⟩ hg0) (hInjectiveIdentityEqISupNonneg ⟨y, hy⟩))
      · exact h4
  have coreInProof_97 : ∀ j, D.subringInProof_4 M k (V v · j) := fun j => subringGt_19 hu (fun l => v (j, l))
  have hXEqCore : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.subringInProof_4 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      subringGtSub_3 (subringGtMul_3 (constantHImpl i) (coreInProof_97 j)) (subringGtMul_3 (constantHImpl j) (coreInProof_97 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => hSeq y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : MatrixMvPolynomialCondition D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have mulRightInProof : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have ht0Impl : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := hXEqCore y hy i j
      rw [ht i, ht j] at h5
      have h6Impl : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 h6Impl).resolve_left ht0Impl
    have hmgImpl : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [mulRightInProof y hy hgy]; ring
    have hCastRingHomNeMapZero : D.OpensDifferentiableAtToMulData (fun y => 1 + m y) := addGt_57 D (differentiableOnConstGt_2 D 1)
      (subGt_21 D (mulGt_63 D (hunitInProof_7 i).1.1 (coreInProof_97 j).1.1) (mulGt_63 D (hunitInProof_7 j).1.1 (coreInProof_97 i).1.1))
    rcases hE.addBoundCanonicalHeights k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantHImpl l₁) (constantHImpl l₁) hCastRingHomNeMapZero hmgImpl with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have e3Impl : m y₁ = 0 := mulRightInProof y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + e3Impl
  obtain ⟨ψ, hψ, hLamMembership_2⟩ := mulIdentity_851 D H (V v) (fun j => (hunitInProof_7 j).1.1) (fun j => (coreInProof_97 j).1.1) hAlgebraMapDistinct
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => hvne (by rw [hLamMembership_2 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.addBoundCanonicalHeights k (V v · j₂) (H · j₂) ψ (coreInProof_97 j₂) (hunitInProof_7 j₂) hψ (fun y hy => hLamMembership_2 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply hvne
      rw [hLamMembership_2 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact ConsInjectiveIffLinearIndependentTheory.mono (hValuationEqOne_3 (j, l)) (addLePow_87 n₀ D.n (existsFderivContDiff D) Δ M k n r' B hB0 hDn (hde.trans hDn) hMBound_16 hr')
    · intro y hy j
      rw [haaImpl j y hy, ← hc y hy]
      exact (hLamMembership_2 y hy j).symm

end PureShimura.AlgebraicCoordinates
