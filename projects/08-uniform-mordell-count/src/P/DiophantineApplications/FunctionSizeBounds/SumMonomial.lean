module
public import P.DiophantineApplications.FunctionSizeBounds.MatrixIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalCardAntidiagonalTheory
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma inlCondition {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

lemma valueNonpos_31 : ht (0 : F) ≤ 0 := by
  simpa using abcStatementLeLog_2 (∅ : Finset ℕ) (fun _ => (0 : F))

lemma sumLeLog_25 {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (abcStatementLeLog_2 s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma powBoundInProof_1746 (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have expInProof_148 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma logNonneg_95 (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma coeffLeLog_4 {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (coeffInProof_59 : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (mvPolynomialInProof : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨hL0Impl, -⟩ := logNonneg_95 d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (sumLeLog_25 _ _ (M := h + k) fun x _ =>
      (mulLeAdd_5 _ _).trans (add_le_add (hph _) (coeffInProof_59 _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact valueNonpos_31.trans hR

lemma repIdentity_2 (hG : ValuationCondition G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : InlCondition F t y g H a) (hb : InlCondition F t y g H b) : InlCondition F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hNatDegreeMulLe_4, coeffInProof_67, hNatDegreeMulLe_2, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hNatDegreeMulLe, coeffInProof_66, hNatDegreeMulLe_3, he₂⟩ := hb
  obtain ⟨hL0Impl, hL⟩ := logNonneg_95 g
  obtain ⟨s1, s2⟩ := powBoundInProof_1746 g
  have hFInProof := hG.2 g
  have hdegImpl : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans hFInProof
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (addLeLog_5 _ _).trans ?_
    have h1 := coeffLeLog_4 (hA₁.2 i) hNatDegreeMulLe (coeffInProof_67 i) hNatDegreeMulLe_3 hH hH j
    have h2 := coeffLeLog_4 (hA₂.2 i) hNatDegreeMulLe_4 (coeffInProof_66 i) hNatDegreeMulLe_2 hH hH j
    nlinarith
  · have h1 := coeffLeLog_4 hNatDegreeMulLe_4 hNatDegreeMulLe hNatDegreeMulLe_2 hNatDegreeMulLe_3 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma coeffLeLog_3 {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : DegreeLe A₁ g)
    (hA₂ : DegreeLe A₂ g) (coeffInProof_67 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (coeffInProof_66 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨hL0Impl, -⟩ := logNonneg_95 g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have htermImpl : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      coeffLeLog_4 (hA₁.2 x.1) (hA₂.2 x.2) (coeffInProof_67 x.1) (coeffInProof_66 x.2) hH hH j
    have hs := sumLeLog_25 _ _ htermImpl
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine valueNonpos_31.trans ?_
    positivity

lemma repIdentity (hG : ValuationCondition G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : InlCondition F t y g H a) (hb : InlCondition F t y g H b) : InlCondition F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hNatDegreeMulLe_4, coeffInProof_67, hNatDegreeMulLe_2, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hNatDegreeMulLe, coeffInProof_66, hNatDegreeMulLe_3, he₂⟩ := hb
  obtain ⟨hL0Impl, hL⟩ := logNonneg_95 g
  obtain ⟨s1, s2⟩ := powBoundInProof_1746 g
  have hFInProof := hG.2 g
  have hdegImpl : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans hFInProof
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (coeffLeLog_3 hA₁ hA₂ coeffInProof_67 coeffInProof_66 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := coeffLeLog_4 hNatDegreeMulLe_4 hNatDegreeMulLe hNatDegreeMulLe_2 hNatDegreeMulLe_3 hH hH j
    have q1Impl : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have q2Impl : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma leTransPowLePowRight {G : ℕ → ℕ} (hG : ValuationCondition G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hgcImpl : g ≤ c) (hBd : B.natDegree ≤ g)
    (coeffInProof_57 : ∀ j, ht (B.coeff j) ≤ H) (hV : SizePolyCentreClassesData V c (c * (1 + H))) :
    SizePolyCentreClassesData (C B * V) (G c) (G c * (1 + H)) := by
  have hpowImpl : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have rangeConst : 2 * c ≤ G c := le_trans (by nlinarith) hpowImpl
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have hG0Impl : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := logBound_77 (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (abcStatementLeLog_2 _ _).trans ?_
      have htermImpl : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (mulLeAdd_5 _ _).trans (add_le_add (coeffInProof_57 _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => htermImpl x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have differentiableOnEqExp : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have hClogEqBy : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast hpowImpl
      push_cast at hClogEqBy hj1 differentiableOnEqExp ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have hMemFilterIdentity : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this hMemFilterIdentity) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have e3Impl : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right hClogEqBy (by linarith)
      linarith

lemma repIdentity_6 (hG : ValuationCondition G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IsModel P t y)
    (hP : DegreeLe P g) (coeffInProof_61 : height P ≤ H) {a : K} (ha : InlCondition F t y g H a) :
    InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (heightNonneg_3 P 0 0).1.trans coeffInProof_61
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := logBound_77 (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := logBound_77 (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (iterateSuccPos G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have hA0Impl : mvPolynomialInProof_21 t y A ≠ 0 := by
      rw [mvPolynomialInProof_21, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : SizePolyCentreClassesData P g H := ⟨hP, fun i j => (heightNonneg_3 P i j).2.trans coeffInProof_61⟩
    have hAs : SizePolyCentreClassesData A g H := ⟨hA, coeffInProof_56⟩
    obtain ⟨V, R, hR, hV, subfieldInvFun, hAlgebraMapMemA⟩ := matrixIdentity_53 hG hM hPs hAs hH hA0Impl
    have ltTransPolynomialIdentityLt : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := leTransPowLePowRight hG hH (mono 0 3 (by norm_num)) hBd coeffInProof_57 hV
    rw [← ltTransPolynomialIdentityLt] at key
    have hInsertNotMem : R.natDegree ≤ G^[3] g := by simpa using subfieldInvFun.1.2 0
    have hPowIdentity_147 : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, hInsertNotMem.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := subfieldInvFun.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans hPowIdentity_147
    · have hMvPolynomialEqAeval_2 : mvPolynomialInProof_21 t y V * (aeval t B * a) = aeval t R := by rw [he]; exact hAlgebraMapMemA
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * mvPolynomialInProof_21 t y V
      rw [← hMvPolynomialEqAeval_2]
      field_simp

def sumMonomial_5 (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma sumMonomialIdentity_3 (A B : F[X][X]) :
    sumMonomial_5 (A + B) = sumMonomial_5 A + sumMonomial_5 B := by
  unfold sumMonomial_5
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma sumMonomialEqMonomial_3 (n : ℕ) (c : F[X]) :
    sumMonomial_5 (monomial n c) = monomial n (derivative c) := by
  unfold sumMonomial_5
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma sumMonomialEqDerivative_4 (A : F[X][X]) (i : ℕ) :
    (sumMonomial_5 A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [sumMonomialIdentity_3, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [sumMonomialEqMonomial_3, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma mvPolynomialIdentity_611 {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (mvPolynomialInProof_21 t y A) =
      mvPolynomialInProof_21 t y (sumMonomial_5 A) + mvPolynomialInProof_21 t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mvPolynomialInProof_21, eval₂_add, map_add, sumMonomialIdentity_3] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [mvPolynomialInProof_21, sumMonomialEqMonomial_3, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma mvPolynomialIdentity_628 {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : IsModel P t y) (hD : D t = 1) :
    D y * mvPolynomialInProof_21 t y (derivative P) = -mvPolynomialInProof_21 t y (sumMonomial_5 P) := by
  have h0 : mvPolynomialInProof_21 t y P = 0 := hM.root
  have := mvPolynomialIdentity_611 (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma valueEqZero_930 : ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

lemma addLeLog_28 {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := logBound_77 (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [mulLeAdd_5 c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, valueEqZero_930]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma derivativeLog_3 {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : SizePolyCentreClassesData X d h) (h0 : 0 ≤ h) :
    SizePolyCentreClassesData (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine addLeLog_28 (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma sumMonomialLog {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : SizePolyCentreClassesData X d h)
    (h0 : 0 ≤ h) : SizePolyCentreClassesData (sumMonomial_5 X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [sumMonomialEqDerivative_4,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [sumMonomialEqDerivative_4]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [sumMonomialEqDerivative_4, coeff_derivative]
    refine addLeLog_28 (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma derivativeLog_2 {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    SizePolyCentreClassesData (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine natDegreeCZeroLe ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact addLeLog_28 (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma monoLog (hG : ValuationCondition G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : SizePolyCentreClassesData X g (Real.log (g + 1) + H)) : SizePolyCentreClassesData X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (iterateSuccPos G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma leRflMono_2 (hG : ValuationCondition G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : SizePolyCentreClassesData X (G^[k] g) (G^[k] g * (1 + H))) :
    SizePolyCentreClassesData X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (iterateSuccPos G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma leRflIterateSuccApply (hG : ValuationCondition G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : SizePolyCentreClassesData X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    SizePolyCentreClassesData X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have fromBlocksIdentity := iterateSuccPos G hG
  have hj : G^[j] g ≤ G^[j + 1] g := fromBlocksIdentity.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := fromBlocksIdentity.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact fromBlocksIdentity.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (fromBlocksIdentity.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have hValueEqZero_15 : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have hPowIdentity_327 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have hL0Impl : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have hBInProof_3 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma iterateSuccApplyLtSuccSelf (hG : ValuationCondition G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : SizePolyCentreClassesData X (G^[k] g) (G^[k] g * (1 + H))) (hY : SizePolyCentreClassesData Y (G^[k] g) (G^[k] g * (1 + H))) :
    SizePolyCentreClassesData (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := powBoundDegreeLe hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact leRflIterateSuccApply hG hH (Nat.lt_succ_self k) this

lemma iterateSuccApplyLtSuccSelf_2 (hG : ValuationCondition G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : SizePolyCentreClassesData X (G^[k] g) (G^[k] g * (1 + H))) (hY : SizePolyCentreClassesData Y (G^[k] g) (G^[k] g * (1 + H))) :
    SizePolyCentreClassesData (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := powBoundNatDegreeAddLe hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact leRflIterateSuccApply hG hH (Nat.lt_succ_self k) this

lemma inlCondition_13 (hG : ValuationCondition G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IsModel P t y)
    (hP : DegreeLe P g) (coeffInProof_61 : height P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : InlCondition F t y g H a) : InlCondition F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, gam_3, hBd, coeffInProof_56, coeffInProof_57, he⟩ := ha
  have hH : 0 ≤ H := (heightNonneg_3 P 0 0).1.trans coeffInProof_61
  have hPs : SizePolyCentreClassesData P g H := ⟨hP, fun i j => (heightNonneg_3 P i j).2.trans coeffInProof_61⟩
  have hAs : SizePolyCentreClassesData A g H := ⟨gam_3, coeffInProof_56⟩
  have hBs : SizePolyCentreClassesData (C B) g H := natDegreeCZeroLe hBd coeffInProof_57 hH
  have differentiableOnEqExp : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, SizePolyCentreClassesData X g H → SizePolyCentreClassesData X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => monoLog hG hH (hX.mono le_rfl (by linarith))
  have detLaw : ∀ {X : F[X][X]}, SizePolyCentreClassesData X g H →
      SizePolyCentreClassesData (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => monoLog hG hH (derivativeLog_3 hX hH)
  have natDegreeLeIffCoeffEqZeroCoeffEq : ∀ {X : F[X][X]}, SizePolyCentreClassesData X g H →
      SizePolyCentreClassesData (sumMonomial_5 X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => monoLog hG hH (sumMonomialLog hX hH)
  have hB' : SizePolyCentreClassesData (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    monoLog hG hH (derivativeLog_2 hBd coeffInProof_57 hH)
  have injectiveNeSubmatrix : SizePolyCentreClassesData (derivative P * sumMonomial_5 A) (G^[3] g) (G^[3] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH (detLaw hPs) (natDegreeLeIffCoeffEqZeroCoeffEq hAs)
  have logLeSubmodule : SizePolyCentreClassesData (derivative A * sumMonomial_5 P) (G^[3] g) (G^[3] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH (detLaw hAs) (natDegreeLeIffCoeffEqZeroCoeffEq hPs)
  have finitePlaceLeHeight : SizePolyCentreClassesData (derivative P * sumMonomial_5 A + -(derivative A * sumMonomial_5 P))
      (G^[5] g) (G^[5] g * (1 + H)) := iterateSuccApplyLtSuccSelf_2 hG hH injectiveNeSubmatrix (natDegreeNegCoeffNeg logLeSubmodule)
  have aLeCard : SizePolyCentreClassesData (C B * (derivative P * sumMonomial_5 A +
      -(derivative A * sumMonomial_5 P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH (leRflMono_2 hG hH (by norm_num) (base hBs)) finitePlaceLeHeight
  have NumberFieldValuationCondition_3 : SizePolyCentreClassesData (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH (detLaw hPs) (base hAs)
  have submoduleZMod_5 : SizePolyCentreClassesData (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH (leRflMono_2 hG hH (by norm_num) hB') NumberFieldValuationCondition_3
  have hN : SizePolyCentreClassesData (C B * (derivative P * sumMonomial_5 A +
      -(derivative A * sumMonomial_5 P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf_2 hG hH aLeCard (natDegreeNegCoeffNeg (leRflMono_2 hG hH (by norm_num) submoduleZMod_5))
  have M0 : SizePolyCentreClassesData (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using powBoundDegreeLe hG hBs hBs hH
  have hMs : SizePolyCentreClassesData (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    iterateSuccApplyLtSuccSelf hG hH M0 (detLaw hPs)
  have hdimLe : SizePolyCentreClassesData P (G^[3] g) (G^[3] g * (1 + H)) :=
    leRflMono_2 hG hH (by norm_num) (base hPs)
  have mulBoundInProof_3 : ∀ X Y : F[X][X], mvPolynomialInProof_21 t y (X * Y) = mvPolynomialInProof_21 t y X * mvPolynomialInProof_21 t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], mvPolynomialInProof_21 t y (X + Y) = mvPolynomialInProof_21 t y X + mvPolynomialInProof_21 t y Y :=
    fun X Y => eval₂_add _ _
  have matrixInProof_52 : ∀ X : F[X][X], mvPolynomialInProof_21 t y (-X) = -mvPolynomialInProof_21 t y X := fun X => by simp only [mvPolynomialInProof_21, eval₂_neg]
  have eCImpl : ∀ Z : F[X], mvPolynomialInProof_21 t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have hb0Impl : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have hSubLeMul : mvPolynomialInProof_21 t y (derivative P) ≠ 0 := mvPolynomialNeZero_19 hM
  have hM0Impl : mvPolynomialInProof_21 t y (C B * C B * derivative P) ≠ 0 := by
    rw [mulBoundInProof_3, mulBoundInProof_3, eCImpl]; exact mul_ne_zero (mul_ne_zero hb0Impl hb0Impl) hSubLeMul
  obtain ⟨V, R, hR, hVs, hRs, hVEqNatDegree⟩ := matrixIdentity_53 hG hM hdimLe hMs (by positivity) hM0Impl
  rw [← Function.iterate_add_apply] at hVs hRs
  have hHinfty := leRflIterateSuccApply hG hH (by norm_num : 3 < 3 + 3) hVs
  have nonnegativeInProof_9 := leRflIterateSuccApply hG hH (by norm_num : 3 < 3 + 3) hRs
  have hFactorialIdentity_10 : SizePolyCentreClassesData V (G^[9] g) (G^[9] g * (1 + H)) := leRflMono_2 hG hH (by norm_num) hHinfty
  have ratFunc_85 := iterateSuccApplyLtSuccSelf hG hH hFactorialIdentity_10 hN
  have hAddIdentity_443 := leRflMono_2 hG hH (by norm_num : 9 + 2 ≤ 12) ratFunc_85
  have hPowEqPowMul_14 : SizePolyCentreClassesData (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    leRflMono_2 hG hH (by norm_num) nonnegativeInProof_9
  refine ⟨_, R, hR, hAddIdentity_443.1, by simpa using hPowEqPowMul_14.1.2 0, hAddIdentity_443.2, fun j => by simpa using hPowEqPowMul_14.2 0 j, ?_⟩
  change aeval t B * a = mvPolynomialInProof_21 t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, mvPolynomialIdentity_611 hD] at h2
  have h3 := mvPolynomialIdentity_628 (D := D) hM hD
  change aeval t R * D a = mvPolynomialInProof_21 t y _
  rw [← hVEqNatDegree]
  simp only [mulBoundInProof_3, eA, matrixInProof_52, eCImpl, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (mvPolynomialInProof_21 t y V * aeval t B * mvPolynomialInProof_21 t y (derivative P)) * h2
    - (mvPolynomialInProof_21 t y V * aeval t (derivative B) * mvPolynomialInProof_21 t y (derivative P)) * he
    + (mvPolynomialInProof_21 t y V * aeval t B * mvPolynomialInProof_21 t y (derivative A)) * h3

end Corollaries.Curves.TranscendentalCardAntidiagonalTheory
