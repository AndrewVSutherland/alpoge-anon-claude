import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HbmaxHcons

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XZeroHbmaxTheory

open Arithmetic.Hyperbolic.XZeroHbmaxTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} [Algebra k ℂ]

section SmoothHypersurfacesSubmoduleChart

variable {M : ℕ} {Z : UniformlyEncardCondition n} {num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)}
  {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) k)}

theorem evalIdentity_501 (hnum : ∀ i, num i = polynomialMvPolynomial_8 (S i)) {p : Space n × ℂ} (hp : p ∈ Z.pts)
    (i : Fin (M + 1)) : toAffinePoint_14 p (S i) = eval p.1 Z.metricStrictBound * Z.matrixIdentity_3 num 1 p i := by
  have h : Z.matrixIdentity_3 num 1 p i = toAffinePoint_14 p (S i) / eval p.1 Z.metricStrictBound := by
    simp only [UniformlyEncardCondition.matrixIdentity_3, pow_one, hnum, derivationIdentity_3]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem aevalEqEval_49 (hnum : ∀ i, num i = polynomialMvPolynomial_8 (S i)) {p : Space n × ℂ} (hp : p ∈ Z.pts)
    {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    toAffinePoint_14 p (aeval S P) =
      eval p.1 Z.metricStrictBound ^ e * eval (Z.matrixIdentity_3 num 1 p) (map (algebraMap k ℂ) P) := by
  rw [← arithmeticHyperbolicEq_3, mvPolynomialIdentity_78]
  simp only [arithmeticHyperbolicEq_3, evalIdentity_501 hnum hp, mvPolynomialEqAeval_11]
  exact aevalEqAlgebraMap_3 hP _ _

end SmoothHypersurfacesSubmoduleChart

theorem polynomialMvPolynomial_91 (Y : Model k K) {V : Set (Space (Y.M + 1))} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hC : MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x V)
    (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = polynomialMvPolynomial_8 (S i)) (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k}
    {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1)) k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (hordle : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i)))
    (ht : t * aeval Y.x B = aeval Y.x (F (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : Space (Y.M + 1)) (hy : y ∈ V)
    (hBy : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) :
    ∃ p ∈ Z.pts, y = y 0 • Z.matrixIdentity_3 num 1 p := by
  rw [mvPolynomialEqAeval_11] at hBy
  have hy0 : y 0 ≠ 0 := fun h => hBy (by simp [h])
  have hAevalDistinct_12 : aeval y B ≠ 0 := fun h => hBy (by simp [h])
  have hAevalIdentity_71 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k :=
    Sum.elim F fun i => X i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := spaceHordle (Q₁ - Q₂) hG hB1 hC hy (by rw [hAevalIdentity_71]; exact hordle) hBy
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : Space n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [hAevalIdentity_71, ← hξ i, mul_div_cancel_right₀ _ hordle]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [hAevalIdentity_71, ← ht, mul_div_cancel_right₀ _ hordle]
  have hWLeD : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [hAevalIdentity_71, ← hd, mul_div_cancel_right₀ _ hordle]
  have hvalImpl : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = subalgebraMetric ξ t P :=
      fun P => by
    rw [aevalEqEval_17, hwa, hwb]; rfl
  have hptImpl : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = toAffinePoint_14 p P :=
      fun P => by
    rw [aevalEqEval_17]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := hZImpl.2.1
  have hD := aevalNeZero_3 hZImpl
  have ha : toAffinePoint_14 p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [hvalImpl, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, hptImpl] at h
  have hb' : toAffinePoint_14 p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, hvalImpl, aeval_X, hWLeD, polynomialEqMvPolynomial_2, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, hptImpl, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.metricStrictBound ≠ 0 := by
    rw [← hZImpl.polynomialEqEval_4]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, toAffinePoint_14 p (S i) = toAffinePoint_14 p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [hAevalIdentity_71, map_mul, aeval_X, mul_div_cancel_right₀ _ hordle]
    have hInrIdentity_34 : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ hAevalDistinct_12
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [hvalImpl, map_mul, hvalImpl, aeval_X, hwx, polynomialEqMvPolynomial_2, hS i])
    rwa [hptImpl, map_mul, hptImpl, aeval_X, hInrIdentity_34] at h
  refine ⟨p, ?_, ?_⟩
  · change derivationInProof_2 Z.eqn p = 0 ∧ eval p.1 Z.metricStrictBound ≠ 0
    exact ⟨by rw [hP, ← derivationIdentity_3]; exact ha, hdisc⟩
  · funext i
    have hu : Z.matrixIdentity_3 num 1 p i = y i / y 0 := by
      simp only [UniformlyEncardCondition.matrixIdentity_3, pow_one, hnum, ← derivationIdentity_3, ← hZImpl.polynomialEqEval_4]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [hZImpl.polynomialEqEval_4])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem ptsLeEval_2 (hBD : MvPolynomialPolynomialCondition_2) (Y : Model k K) {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z)
    (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = polynomialMvPolynomial_8 (S i)) (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (hsecImpl : WittVectorMvPolynomialCondition k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.pts,
      ‖eval (Z.matrixIdentity_3 num 1 p) (map (algebraMap k ℂ) A)‖ ^ 2 * detIdentity (Z.matrixIdentity_3 num 1 p) ^ E ≤
      c * ‖eval (Z.matrixIdentity_3 num 1 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + detIdentity p.1) ^ j := by
  classical
  let mvPolynomialCons : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let repEqZero : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * mvPolynomialCons i ^ j)
  have hcons : ∀ i, aeval ξ (mvPolynomialCons i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [mvPolynomialCons]
  have hByIdentity_310 : ∀ (z : Space n) i, aeval z (mvPolynomialCons i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [mvPolynomialCons]
  have hdom : ∀ b, DominatesImpl k (fun i => polynomialMvPolynomial_11 ξ t (G i)) (polynomialMvPolynomial_11 ξ t (repEqZero b)) := by
    intro b
    have h := (hsecImpl b).pivotInProof (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, aevalIdentity_375 hS hB, polynomialEqAeval_5, map_pow, hcons]
      ring
    · simp only [repEqZero, map_mul, map_pow, aevalIdentity_375 hS hA, aevalIdentity_312 hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (repEqZero b) G hZImpl (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hMvPolynomialIdentity_20 : aeval p.1 Δ = eval p.1 Z.metricStrictBound := by rw [hZImpl.1, mvPolynomialEqAeval_11]
  set v := Z.matrixIdentity_3 num 1 p
  have hFNotMemP : ∀ b, toAffinePoint_14 p (repEqZero b) = eval p.1 Z.metricStrictBound ^ e * eval v (map (algebraMap k ℂ) A) *
      (eval p.1 Z.metricStrictBound * v b) ^ E := by
    intro b
    simp only [repEqZero, map_mul, map_pow, aevalEqEval_49 hnum hp hA, evalIdentity_501 hnum hp, v]
  have inlInProof_58 : ∀ i, toAffinePoint_14 p (G i) = eval p.1 Z.metricStrictBound ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.metricStrictBound ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, aevalEqEval_49 hnum hp hB, polynomialEqAeval_6, map_pow, hByIdentity_310, hMvPolynomialIdentity_20, v]
  obtain ⟨b, -, hbmax⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖v b‖ ^ 2) Finset.univ_nonempty
  have hDetIdentityEqSumNonneg : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hContDiffEqContDiffId : detIdentity v ≤ (Y.M + 1 : ℝ) * ‖v b‖ ^ 2 := by
    calc detIdentity v ≤ ∑ _i : Fin (Y.M + 1), ‖v b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval v (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval v (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← derivationIdentity_3, hFNotMemP, inlInProof_58, detIdentity] at h1
  have hX :
      ‖eval p.1 Z.metricStrictBound ^ e * eval v (map (algebraMap k ℂ) A) * (eval p.1 Z.metricStrictBound * v b) ^ E‖ ^ 2
      = (‖eval p.1 Z.metricStrictBound‖ ^ 2) ^ (e + E) * (a * (‖v b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.metricStrictBound ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.metricStrictBound ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.metricStrictBound‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.metricStrictBound‖ ^ 2) ^ (e + E) := by
    have := hp.2
    positivity
  have h2 : a * (‖v b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.metricStrictBound‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + detIdentity p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + detIdentity p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (normLeDetIdentity_7 p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have hPolynomialGtAlgebraMap : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| :=
    Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + detIdentity p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ hPolynomialGtAlgebraMap)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have hDetIdentityEqSumNonneg_2 : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + detIdentity p.1) ^ j := pow_nonneg (by linarith) _
  calc a * detIdentity v ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖v b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDetIdentityEqSumNonneg hContDiffEqContDiffId E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖v b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + detIdentity p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + detIdentity p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + detIdentity p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end Arithmetic.Hyperbolic.Log.XZeroHbmaxTheory

namespace Arithmetic.Hyperbolic.Log

open Arithmetic.Hyperbolic.Log.XZeroHbmaxTheory Arithmetic.Hyperbolic.XZeroHbmaxTheory in
theorem hordleElim : ArithmeticHyperbolicCondition_16 := by
  intro hBD hBallMembership k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC zetaInProof_5 hm hj hs hsecImpl
  classical
  obtain ⟨hZImpl, hnum⟩ := zetaInProof_5
  choose S hbmaxInProof_3 hS using hnum
  obtain ⟨e, B, F, hB, hF, hordle, hz⟩ := mvPolynomialNeAeval_3 Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have hAevalIdentity_71 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [hAevalIdentity_71]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := ptsLeEval_2 hBD Y hZImpl S hbmaxInProof_3 hS hsecImpl (hF (.inr 2)) hB1 hsA
  have hptImpl := polynomialMvPolynomial_91 Y hC hZImpl S hbmaxInProof_3 hS hB hF hordle (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, hAevalIdentity_71]
    exact mul_ne_zero (mul_ne_zero hs hordle) hordle
  obtain ⟨S₀, h₀, hh₀, hCardIdentity_4⟩ := hZImpl.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have hInrIdentity_35 : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀,
    fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by simpa using h)),
    fun p hp hph => hBallMembership Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj hptImpl hc p hp
      ?_⟩
  have hvalImpl : polynomialMvPolynomial_11 ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      polynomialMvPolynomial_11 ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, aevalIdentity_375 hS hInrIdentity_35, subalgebraMetricIdentity ξ t S₀, ← hCardIdentity_4, polynomialEqAeval_5, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have hpt' := hZImpl.hdiffMapSubEq hvalImpl hp
  rw [map_mul (toAffinePoint_14 p), aevalEqEval_49 hbmaxInProof_3 hp hInrIdentity_35, polynomialEqAeval_6, map_mul (aeval p.1),
      map_pow (aeval p.1), show aeval p.1 Δ = eval p.1 Z.metricStrictBound by rw [hZImpl.1, mvPolynomialEqAeval_11],
    ← mvPolynomialEqAeval_11 p.1 h₀, map_mul (map (algebraMap k ℂ))] at hpt'
  intro h0
  rw [h0, mul_zero, zero_mul] at hpt'
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph hpt'.symm

end Arithmetic.Hyperbolic.Log
