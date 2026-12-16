module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.Count
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, he⟩

private theorem valueNonneg_166 (q : ℚ) : 0 ≤ ht q := by
  rw [logIdentity_23]; exact Real.log_natCast_nonneg _

private theorem sizeDim {X : EtaleCoordinates} {g g' e e' : ℕ} {J : ℝ} (h : X.IntermediateFieldValMaskMaskData g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.IntermediateFieldValMaskMaskData g' e' J := by
  unfold EtaleCoordinates.IntermediateFieldValMaskMaskData EtaleCoordinates.CardNatAbsCondition EtaleCoordinates.EtaleCoordinatesCondition_2 EtaleCoordinates.CharZeroCondition at h ⊢
  obtain ⟨hs, hT, hslImpl, hgen⟩ := h
  have hJImpl : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans hslImpl.1
  have hMulBound_24 : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => algOfSize (hs.size.1 j) hg,
    fun l => algOfSize (hs.size.2.1 l) hg, fun i => algOfSize (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hMulBound_24 hJImpl),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hMulBound_24 hJImpl)⟩,
    ⟨heR.trans hslImpl.1, fun k => (mul_le_mul_of_nonneg_right heR (valueNonneg_166 _)).trans (hslImpl.2 k)⟩,
    fun f hf => hgen f (algOfSize hf he)⟩

private theorem mvPolynomialIdentity_3 {K : Type} [Field K] (z : PointImpl K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.padicValIntIdentity z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.addNePadicValRat z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapInProof_2 z hp.1 (hu n), hp.2]⟩

private theorem denMemSupport {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    ArithmeticCondition_416 ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine ArithmeticCondition_416.mprInProof P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have hMvPolynomialIdentity_22 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hMvPolynomialIdentity_22 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have hexpImpl : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hMvPolynomialIdentity_22 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, hexpImpl]
  refine ArithmeticCondition_416.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (ArithmeticCondition_416.inlMemInr _ _ _ fun n _ => ?_)
  exact (((ArithmeticCondition_416.natCast _).mono ((denLeExp _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((denExp _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem subgroupIffMatrix {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.valuationStrictBound_2 g
  have e1' : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.bLePow 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.mulLeMax e1' g1
  have c3Impl : g + 1 + G g * g ≤ G^[3] g := h.add_memInProof (h.up (j := 2) e1 (by norm_num)) e2
  have modelInProof : G g * (g + 1 + G g * g) ≤ G^[4] g := h.mulLeMax (h.up (j := 3) e1' (by norm_num)) c3Impl
  have sizeInProof : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.mulLeMax modelInProof (h.up (j := 4) c1 (by norm_num))
  have hPowIdentity_435 : 2 ≤ G^[5] g := by have := h.addLeMax 5 g; omega
  have modelInProof_3 : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.add_memInProof sizeInProof hPowIdentity_435
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.derivIdealSheafIterate_pow_le e1 g1
  have frameInProof_6 : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.mulLeMax modelInProof_3 (h.up (j := 6) p2 (by norm_num))
  have hPowIdentity_528 : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.mulLeMax (h.up (j := 7) g1 (by norm_num)) frameInProof_6
  have s2 : g + (g + 1) ≤ G^[2] g := h.add_memInProof g1 e1
  have hLamIdentity_5 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.add_memInProof (h.up (j := 7) s2 (by norm_num)) frameInProof_6
  have hMulLeMulOfNonnegRightIdentity := h.add_memInProof hLamIdentity_5 hPowIdentity_528
  have hMulEqMulLeMul_2 := h.powBoundInProof_4 hMulLeMulOfNonnegRightIdentity
  have artinLSeriesFilter_4 := h.add_memInProof (h.up (j := 10) e1 (by norm_num)) hMulEqMulLeMul_2
  exact ⟨hL.le frameInProof_6 (by norm_num), hL.le artinLSeriesFilter_4 (by norm_num), hL.le c1 (by norm_num)⟩

theorem liftCondition_108 : LiftCondition_19 := by
  intro G G' hL values foldrInProof_3 degree g
  classical
  obtain ⟨hKMembership_2, hbG, rangeConst⟩ := subgroupIffMatrix hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set c3Impl : ℕ := g + 1 + G g * g with hc3
  set aInProof_2 : ℕ := G g * c3Impl * c1 with monicInProof_38
  set k : ℕ := (aInProof_2 + 2) * (g + 1) ^ g with hk
  set MatrixAevalIffCondition : ℕ := G (g + (g + 1) + k + g * k) with hBaseMembership
  have hk0Impl : 0 < k := by positivity
  refine ⟨k, hKMembership_2, hk0Impl, fun X r v i J pNat_3 transcendentalAlgebraMap_9 hcomm => ?_⟩
  have hr : X.CardNatAbsCondition g ∧ X.EtaleCoordinatesCondition_2 g J ∧ X.CharZeroCondition (G' g) J ∧ AlgOfSizeCondition (G' g) X.y X.z := pNat_3
  have heightLeFinrank : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hr.1
  have hJImpl : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have hJ0Impl : 0 ≤ J := (Nat.cast_nonneg _).trans hJImpl
  have hrgImpl : r ≤ g := by
    have h1 := (foldrInProof_3 X g (Fin r) v hr.1 transcendentalAlgebraMap_9).1
    have h2 := heightLeFinrank.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 transcendentalAlgebraMap_9
  have hSizeDimIdentity_4 : X.IntermediateFieldValMaskMaskData (G g) (G (G g)) J := sizeDim pNat_3 (hL.1.valuationStrictBound_2 g).le rangeConst
  have hgen1 : AlgOfSizeCondition (G (G g)) X.y X.z := hSizeDimIdentity_4.2.2.2
  have hvalImpl : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨hgen1 (u l) (algOfSize (hu l) (hL.1.valuationStrictBound_2 _).le),
      ((values X (G g) J).2 hSizeDimIdentity_4 (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j then
      matrixNeNatAbs (v ∘ h.choose.2) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨countImpl a j, (finsuppLeCard a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = matrixNeNatAbs (v ∘ h.choose.2) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, ofFnPermEq v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ c3Impl * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ MatrixAevalIffCondition ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j
    · obtain ⟨P, hNatDegreeLeN, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, hNatDegreeLeN.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = c3Impl * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P hNatDegreeLeN hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (c3Impl * k) with hΔ
  have hValueNonneg_26 : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (mvPolynomialIdentity_3 X.z u (fun l => (hvalImpl l).1) (P e b)).2
  set B : ℝ := MatrixAevalIffCondition + aInProof_2 * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, ArithmeticCondition_416 (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (denMemSupport (P e b) _ (c3Impl * k) (c1 * J) (hNatDegreeLeN e b) fun l => (hvalImpl l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp MatrixAevalIffCondition := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ MatrixAevalIffCondition := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ MatrixAevalIffCondition ≤ Real.exp 1 ^ MatrixAevalIffCondition :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp MatrixAevalIffCondition := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (c3Impl * k)) ≤ Real.exp (aInProof_2 * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have realInProof_33 : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (c3Impl : ℝ) * k * (c1 * J) := by positivity
      rw [monicInProof_38]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right realInProof_33 h0]
    calc _ ≤ Real.exp MatrixAevalIffCondition * Real.exp (aInProof_2 * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have hENNRealIdentity : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have hnatImpl : (aInProof_2 + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) hrgImpl)
    calc (aInProof_2 + 2) * (g * k) ^ r = (aInProof_2 + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (aInProof_2 + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have hMultisetIdentity_2 : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have hCardIdentity_24 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos hk0Impl _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (aInProof_2 * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have injectiveAlgebraMap_27 : ((aInProof_2 : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnatImpl
    have hR0Impl : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk0Impl
    have differentiableOnEqExp : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ hrgImpl
      have h3 : 0 ≤ Real.log k := Real.log_nonneg hk1Impl
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have hAddEqBy_206 : (g : ℝ) + 1 + MatrixAevalIffCondition ≤ J := by
      have : ((g + 1 + MatrixAevalIffCondition : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have hKLeJ : 0 ≤ (k : ℝ) * J := by positivity
    have hCastNonnegIdentity_15 : (0 : ℝ) ≤ MatrixAevalIffCondition := Nat.cast_nonneg _
    have hOneBound_24 : ((g : ℝ) + 1) * k + MatrixAevalIffCondition ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left hAddEqBy_206 (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right hk1Impl hCastNonnegIdentity_15]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((aInProof_2 : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((aInProof_2 : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' hR0Impl
      _ = ((aInProof_2 : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) hKLeJ
  obtain ⟨t, ht0Impl, flipCondition_12, htbImpl⟩ := mulVecDistinct_2 M B (k * J) hB0 hMb
    (by rw [hMultisetIdentity_2, hCardIdentity_24]; exact hlt) (by rw [hMultisetIdentity_2, hCardIdentity_24]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => ht0Impl (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [elimPadicNorm, bound] using htbImpl b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [elimPadicNorm, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun flipCondition_12 e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [hENNRealIdentity]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left hValueNonneg_26

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
