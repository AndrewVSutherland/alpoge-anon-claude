module
public import P.DiophantineApplications.CurveDerivativeSizes.CoeffCondition
import P.DiophantineApplications.CurveDerivativeSizes.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Finset

namespace GCongrArgTheory
variable {F : Type} [Field F]
lemma sqrtLeAdd (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G G' : ℕ → ℕ} (liftInProof_39 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let lamIdentity := G g''
    2 ^ lamIdentity * (4 * D₁).factorial ^ lamIdentity ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      corollariesCurves_2^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' lamIdentity
  obtain ⟨hlt, -, -, hmono, hstepImpl, h9Impl, -⟩ := hAlgebraMapIdentity_8 G liftInProof_39.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (hstepImpl _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (hstepImpl _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (hstepImpl _ b _ _ hx hy).2.2.1
  have vIdentity_2 : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (hstepImpl _ b _ _ hx hx).2.2.2.1
  have hFactorialEqHstep : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (hstepImpl _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (hstepImpl _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (liftInProof_39.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have finsuppSingle_53 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h9Impl b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have hk1Impl : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (vIdentity_2 hc0) hk1Impl)
  have hLeAddRightIdentity : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have hFactorialIdentity : D₀ ≤ G^[4] b := app' hLeAddRightIdentity
  have hPowEqAdd_6 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) hFactorialIdentity
  have hPowBound_73 : D₁ ≤ G^[6] b := app' hPowEqAdd_6
  have hSumUnivSixIdentity : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (finsuppSingle_53 n hn) (by norm_num)
  have hGcdEqLeOfDvd : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (hSumUnivSixIdentity 4 (by norm_num)) hPowBound_73
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (hSumUnivSixIdentity 2 (by norm_num)) (by norm_num))
  have hL1Impl : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (hSumUnivSixIdentity 1 (by norm_num)) (by norm_num))
  have frInProof_2 : (4 * D₁).factorial ≤ G^[8] b := hFactorialEqHstep hL
  have hFactorialIdentity_26 : D₁.factorial ≤ G^[7] b := hFactorialEqHstep hPowBound_73
  have hFactorialEqPow : D₁.factorial ^ 2 ≤ G^[8] b := pow' hFactorialIdentity_26 (up (hSumUnivSixIdentity 2 (by norm_num)) (by norm_num))
  have hPowEqApp : G (g + D₁) ≤ G^[8] b := app' (add' hGcdEqLeOfDvd hPowBound_73)
  have hPowIdentity_412 : D₁ ^ 2 ≤ G^[7] b := pow' hPowBound_73 (hSumUnivSixIdentity 2 (by norm_num))
  have hPowEqAdd_7 : D₁ ^ 2 + 1 ≤ G^[8] b := add' hPowIdentity_412 (up (hSumUnivSixIdentity 1 (by norm_num)) (by norm_num))
  have hlmaxImpl : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up hFactorialEqPow (by norm_num)) (add' (up hPowEqApp (by norm_num)) (mul' hPowEqAdd_7 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' hGcdEqLeOfDvd (hSumUnivSixIdentity 1 (by norm_num))) (add' hPowBound_73 (hSumUnivSixIdentity 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (finsuppSingle_53 2 (by norm_num)) hg3
  have hAlgebraicIndependentEqBy : g'' ≤ G^[14] b :=
    add' (add' (add' (up hFactorialEqPow (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up hlmaxImpl (by norm_num))
  have hGLeLamIdentity : lamIdentity ≤ G^[15] b := app' hAlgebraicIndependentEqBy
  have hN : 2 ^ lamIdentity * (4 * D₁).factorial ^ lamIdentity ≤ G^[17] b := mul' (up (vIdentity_2 hGLeLamIdentity) le_rfl) (pow' (up frInProof_2 (by norm_num)) hGLeLamIdentity)
  have hFInProof : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (finsuppSingle_53 3 (by norm_num)) hg3) (up (finsuppSingle_53 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up hFInProof (by norm_num)) h2g) (up (finsuppSingle_53 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' hPowEqAdd_7 (up hg (by norm_num))
    have hPowEqZeroLe_2 : g ^ 2 ≤ G^[4] b := pow' hg3 (finsuppSingle_53 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up hPowEqZeroLe_2 (by norm_num)))
      (up (finsuppSingle_53 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → corollariesCurves_2 x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold corollariesCurves_2
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (finsuppSingle_53 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (finsuppSingle_53 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (finsuppSingle_53 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up hFInProof (by norm_num)) (finsuppSingle_53 1 (by norm_num))
    have r1 : corollariesCurves_2 (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : corollariesCurves_2 (corollariesCurves_2 (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have addBound : corollariesCurves_2 (corollariesCurves_2 (corollariesCurves_2 (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have zMod_4 : corollariesCurves_2 (corollariesCurves_2 (corollariesCurves_2 (corollariesCurves_2 (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) addBound
    have hR : corollariesCurves_2^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact zMod_4
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up hFInProof (by norm_num)) (up hL (by norm_num))) (up (finsuppSingle_53 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have hLogEqLogNonneg_39 : 4 * D₁ + 1 ≤ G^[16] b := up hL1Impl (by norm_num)
    have hP1 : corollariesCurves_2^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR hLogEqLogNonneg_39
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up hPowEqApp (by norm_num)) (up h2g (by norm_num))) (up (finsuppSingle_53 1 (by norm_num)) (by norm_num))
  · have hDiscrEqOne : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) hPowIdentity_412
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' hPowEqAdd_7 (up hg (by norm_num))
    have hinImpl : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (finsuppSingle_53 1 (by norm_num)) (by norm_num)) hDiscrEqOne) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (finsuppSingle_53 1 (by norm_num)))
    exact add' (add' (mul' (up hFactorialEqPow (by norm_num)) hinImpl) (up hgg (by norm_num)))
      (up (finsuppSingle_53 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (liftInProof_39.2 g)

lemma subNeZero_10 {k K ι : Type} [Field k] [Field K] [Algebra k K] (mDifferentiableAt : DerivationLinearIndependentCondition) (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D ι) {i l : ι} (hilImpl : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have hdetImpl := mDifferentiableAt k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at hdetImpl
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at hdetImpl
  rw [map_one, map_one, one_mul, mul_one] at hdetImpl
  intro h
  apply hdetImpl
  linear_combination -h

lemma matrixNeZero_25 {k K M : Type} [Field k] [Field K] [Algebra k K] (mDifferentiableAt : DerivationLinearIndependentCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition)
    [CharZero k] (𝓑 : MatrixIsSymmHermiteHermiteData k K) [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := mDifferentiableAt k K 𝓑.D (𝓑.CardCarrier ⊕ M) 𝓑.CardCarrier P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (flatAlgebraMap k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma instMaxLeAdd {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}
    (PullBindCondition : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (instMaxInProof_2 : PointImpl PullBindCondition.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.CardCarrier ≤ g) :
    (mvPolynomialCardCarrier_3 PullBindCondition instMaxInProof_2 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold mvPolynomialCardCarrier_3
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma supportLeCard_5 {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have hdegImpl : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← hdegImpl]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma quotOfSizeCard_7 (addInProof : MvPolynomialBoundedDegreeCondition) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (rangeInProof_4 : MvPolynomial A F) {d : ℕ} (hH : rangeInProof_4.IsHomogeneous d)
    (W : τ → L) (detIdentity_29 : A → τ) (xIdentity_15 : (A →₀ ℕ) → τ) (hs : ∀ a, W (detIdentity_29 a) = x (s a))
    (hc : ∀ β ∈ rangeInProof_4.support, W (xIdentity_15 β) = x (algebraMap F K (rangeInProof_4.coeff β))) (p : ℕ) :
    QuotOfSize (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s rangeInProof_4) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (xIdentity_15 β) * ∏ a ∈ β.support, MvPolynomial.X (detIdentity_29 a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ rangeInProof_4.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → Bounded g Q → Bounded g' Q :=
    fun hg hQ => (addInProof τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, Bounded 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (addInProof τ τ 0 0 0 0).2.2.1
  have htermImpl : ∀ β ∈ rangeInProof_4.support, Bounded (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have hSqrtBound_3 : ∀ a, β a ≤ d := by
      intro a
      have hdegImpl : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← hdegImpl]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have hpowImpl : ∀ a ∈ β.support, Bounded d (MvPolynomial.X (detIdentity_29 a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (addInProof τ τ 1 0 (MvPolynomial.X (detIdentity_29 a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using hSqrtBound_3 a) this
    have hprodImpl := ((addInProof τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (detIdentity_29 a) ^ β a) hpowImpl).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (addInProof τ τ 1 (Fintype.card A * d) (MvPolynomial.X (xIdentity_15 β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard hprodImpl)
  have hP0 : Bounded g₀ P0 := by
    have h := ((addInProof τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 rangeInProof_4.support term
      htermImpl).1
    exact hmono (by have := supportLeCard_5 hH; omega) h
  refine ⟨P0 ^ p, 1, (addInProof τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (addInProof τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma regAtEqMvPolynomial (hV : DerivationValuationCondition) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : pointsImpl F K)
    {A : Type} (v : A → K) (hvImpl : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      valueImpl O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => valueImpl O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, hvImpl a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (hvImpl a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma valuationEqUnder {L : Type} [Field L] (z : PointImpl L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [PointImpl.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma filterEqMvPolynomial_2 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    filterInProof_3 (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold filterInProof_3
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma filterEqMvPolynomial_3 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (filterInProof_3 (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [filterEqMvPolynomial_2 v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma inrEqMvPolynomial (hV : DerivationValuationCondition) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}
    {q : 𝓑.CardCarrier → pointsImpl F K} {M : Type} [DecidableEq M] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)} {z : PointImpl P.L F}
    {x : M → pointsImpl F K} (hz : DerivationPointPointsErrData P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (rangeInProof_4 : MvPolynomial 𝓑.CardCarrier F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s rangeInProof_4) ^ p) =
      MvPolynomial.aeval (fun a => z.val (inlIdentity P (.inr i) a)) rangeInProof_4 ^ p := by
  obtain ⟨hmem, hvalImpl⟩ := regAtEqMvPolynomial hV (x i) 𝓑.s hs rangeInProof_4
  have h1 := hz.mem (.inr i) _ hmem
  have hvImpl : ∀ a, z.val (inlIdentity P (.inr i) a) = valueImpl (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [valuationEqUnder z h1.1, h1.2]
  simp only [Sum.elim_inr] at hvalImpl ⊢
  rw [hvalImpl]
  simp_rw [hvImpl]

lemma inrLePow (hV : DerivationValuationCondition) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {q : 𝓑.CardCarrier → pointsImpl F K} {M : Type} [DecidableEq M] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)}
    {z : PointImpl P.L F} {x : M → pointsImpl F K} (hz : DerivationPointPointsErrData P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {rangeInProof_4 : MvPolynomial 𝓑.CardCarrier F} {d : ℕ} (hH : rangeInProof_4.IsHomogeneous d) (hc : ∀ β, w (rangeInProof_4.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hvImpl : ∀ a, w (z.val (inlIdentity P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s rangeInProof_4) ^ p)) ≤ μ ^ (d * p) := by
  rw [inrEqMvPolynomial hV hz i hs rangeInProof_4 p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (mvPolynomialLePow_12 w hna hH hc hμ hvImpl) p

lemma mvPolynomialLePow_11 [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : ProjectiveVarietiesCondition_2 F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {rangeInProof_4 : MvPolynomial A F} {d p : ℕ} (hH : rangeInProof_4.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (absoluteValueInProof_14 : ∀ β : Unit →₀ ℕ, (filterInProof_3 (fun _ : Unit => v) (rangeInProof_4 ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v rangeInProof_4 ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (rangeInProof_4 ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (absoluteValueInProof_14 (Finsupp.single () (d * p)))
  rw [filterEqMvPolynomial_3 v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma abcStatementNonneg_2 [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma abcStatementEqZero [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma inlConditionPolynomial {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    InlCondition F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [abcStatementEqZero] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [abcStatementEqZero] using hH
  · simp

lemma inlCondition_14 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : InlCondition F t y g H f) (j : ℕ) : InlCondition F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, hBd.trans (Nat.le_add_right _ _),
    fun i n => ?_, coeffInProof_57, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact coeffInProof_56 i _
    · simpa [abcStatementEqZero] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma quotOfSizeMvPolynomial {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : Bounded g Q) : QuotOfSize g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma detEqMatrix {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : PointImpl L F) (PrimrecConstCondition : Matrix ι ι L)
    (h : ∀ b c, PrimrecConstCondition b c ∈ z.A) : PrimrecConstCondition.det ∈ z.A ∧ z.val PrimrecConstCondition.det = (PrimrecConstCondition.map z.val).det := by
  set CardSubringCondition : Matrix ι ι z.A := fun b c => ⟨PrimrecConstCondition b c, h b c⟩ with cardInProof_128
  have h1 : PrimrecConstCondition = CardSubringCondition.map z.A.subtype := by ext b c; rfl
  have h2 : PrimrecConstCondition.map z.val = CardSubringCondition.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, PointImpl.val, h b c, ↓reduceDIte, cardInProof_128]
    rfl
  have hdetImpl : PrimrecConstCondition.det = z.A.subtype CardSubringCondition.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [hdetImpl]; exact (CardSubringCondition.det).2, ?_⟩
  rw [h2, ← (show z.φ CardSubringCondition.det = (CardSubringCondition.map z.φ).det from RingHom.map_det z.φ CardSubringCondition), hdetImpl]
  have hm : z.A.subtype CardSubringCondition.det ∈ z.A := (CardSubringCondition.det).2
  simp only [PointImpl.val, hm, ↓reduceDIte]
  rfl

lemma valuationBound_11 {L : Type} [Field L] (z : PointImpl L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [PointImpl.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma abcStatementLeLog_3 [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma abcStatementLeN [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := abcStatementLeLog_3 (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma heightLogHeightEq [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma inlConditionAlgebraMap_2 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : InlCondition F t y 1 Hc (t - algebraMap F K c) := by
  have hHc : 0 ≤ Hc := (abcStatementNonneg_2 c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine inlConditionPolynomial t y hHc _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using hHc
  · simpa [heightLogHeightEq] using hc
  · simpa [abcStatementEqZero] using hHc

lemma repEqC {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : InlCondition F t y 0 Hc (algebraMap F K c) := by
  have hHc : 0 ≤ Hc := (abcStatementNonneg_2 c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine inlConditionPolynomial t y hHc _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [abcStatementEqZero] using hHc

lemma xLeAdd_3 {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma aLeAdd_5 {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma logLeG {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (hB2 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have differentiableOnEqExp : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have hMultiplicityEqBy : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have hGIdentity_2 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast hB2
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hG0Impl : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left hMultiplicityEqBy hR0Impl) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hGIdentity_2 (by linarith)

lemma explicitInequalities_4 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : QuotOfSize g W u)
    (hg : g ≤ g') : QuotOfSize g' W u := by
  obtain ⟨a, b, ha, hb, hb0Impl, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hb0Impl, he⟩

lemma inrEqValue {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}
    {q : 𝓑.CardCarrier → pointsImpl F K} {M : Type} [DecidableEq M] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)} {z : PointImpl P.L F}
    {x : M → pointsImpl F K} (hz : DerivationPointPointsErrData P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (hNeInProof : valueImpl (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = valueImpl (x i) (𝓑.D f) / valueImpl (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.hEqInProof, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact hNeInProof)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [PointImpl.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have honeImpl : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply hNeInProof; rw [← h1.2, h0]; simp only [PointImpl.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [PointImpl.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [PointImpl.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right honeImpl, h1.2]

lemma inlMemRange {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : PadicAlgClCondition D ι) (i : ι) (f : K) : P.x i f ∈ P.intermediateFieldGt {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end GCongrArgTheory
end Corollaries.Curves
