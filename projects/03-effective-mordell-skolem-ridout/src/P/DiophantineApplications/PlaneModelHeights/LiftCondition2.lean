module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.HeightBoundEvalEval

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

namespace LiftCondition_69

private theorem encardLeB_3 {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, hXc⟩ := Set.exists_subset_encard_eq hk
  have hFDivisibility : X.Finite := Set.finite_of_encard_eq_coe hXc
  obtain ⟨P, errInProof_14, hPf, hdimLe_2⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, hFDivisibility, rfl⟩
  have := h P errInProof_14 hPf
  rw [← hdimLe_2, hXc] at this
  norm_cast at this
  omega

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : x ≤ G x := by
  have := powBoundInProof_49 hG x
  nlinarith

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => mulLePow_3 hG x) m _

private theorem xLePow_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG hij le_rfl)

private theorem addLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := powBoundInProof_49 hG (G^[i] b)
  nlinarith

private theorem mulLeMax_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := powBoundInProof_49 hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem powBoundInProof_131 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem smallLePow {G : ℕ → ℕ} (hG : ValuationCondition G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := powBoundInProof_49 hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem addBound_696 {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (hptImpl : σ ≤ a * h + E₁) (hmodImpl : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have hValueNonneg_22 : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hValueNonneg_22
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have hAddIdentity_288 : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have hEImpl : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have h6Impl : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def logBoundLtOfLtOfLe (G : ℕ → ℕ) (g : ℕ) : ℕ := G (hspanFinrank g)

private def liftCondition_191 (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (logBoundLtOfLtOfLe G g + 2) ^ 2

private def hspanFinrank_3 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (hspanFinrank g + liftCondition_191 G g + k) + 4 * (logBoundLtOfLtOfLe G g + 2) * logBoundLtOfLtOfLe G g * G k

private def hspanFinrank_2 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (logBoundLtOfLtOfLe G g * G (hspanFinrank_3 G g k) +
    (logBoundLtOfLtOfLe G g + 2) * (logBoundLtOfLtOfLe G g * G (hspanFinrank_3 G g k) + G (hspanFinrank g + liftCondition_191 G
        g)) +
      logBoundLtOfLtOfLe G g + 1)

private def factorialInProof_13 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  logBoundLtOfLtOfLe G g * (1 + G k) * (1 + hspanFinrank_2 G g k) + logBoundLtOfLtOfLe G g * G (hspanFinrank_3 G g k)

private def hspanFinrankFactorial (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (hspanFinrank g) + (G (hspanFinrank g + G (hspanFinrank_3 G g k)) +
    (G (hspanFinrank g + liftCondition_191 G g + G (hspanFinrank_3 G g k)) + G (k + factorialInProof_13 G g k)))

private theorem addLeX_4 {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem maxLeAdd_10 {L c X γ e : ℝ} (hγ : 0 < γ) (hcXImpl : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem addBound_706 {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem addGtCard_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hW : NumberFieldIntermediateField G) (hK : ErrNumberFieldCondition G)
    (hB : CorollariesCondition_5 G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : IsCurveFunctionField E K₀) (hg₀ : functionFieldGenus E K₀ = g)
    (hm₀ : IsModel G₁ t₀ y₀) (hdegImpl : DegreeLe G₁ (hspanFinrank g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (logDiscr_23 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height G₁ + σ))
    (hminImpl : ∀ (P : E[X][X]) (t' y' : K₀), IsModel P t' y' → DegreeLe P (hspanFinrank g) →
      height G₁ ≤ height P + 1) :
    ((fun O => valueImpl O t₀) '' {O : pointsImpl E K₀ | σ ≤ ht (valueImpl O t₀) + ht (valueImpl O y₀) ∧
      ht (valueImpl O t₀) + ht (valueImpl O y₀) ≤ G (hspanFinrank g) * (1 + height G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((hspanFinrank_3 G g (finrank ℚ E) : ℝ) + 1) +
          G (hspanFinrank_3 G g (finrank ℚ E))))}).encard ≤
      ((G (hspanFinrank g + liftCondition_191 G g + G (hspanFinrank_3 G g (finrank ℚ E))) +
        G (finrank ℚ E + factorialInProof_13 G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := hspanFinrank g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := liftCondition_191 G g with hk'
  set g' := hspanFinrank_3 G g k with hg'
  set e := G g' with he
  set CutOutInWeightContainsSpecial := G (n + k') with smallInProof_8
  set h := height G₁ with isLocalInProof
  have h0 : 0 ≤ h := CenterInvariantCondition.heightNonneg G₁
  have hbig : n + k' + k ≤ g' := (mulLePow_3 hG _).trans (Nat.le_add_right _ _)
  have hKLeG : k ≤ g' := by omega
  have hLeAddRightIdentity_5 : CutOutInWeightContainsSpecial ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with hLdef
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with hMEqAdd
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with hRestrictScalarsEqBy
  set Small := {O : pointsImpl E K₀ | σ ≤ ht (valueImpl O t₀) + ht (valueImpl O y₀) ∧
    ht (valueImpl O t₀) + ht (valueImpl O y₀) ≤ Λ₀} with argumentInProof_2
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have hValueNonneg_23 : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (CutOutInWeightContainsSpecial : ℝ) with hCoeffMemExpBound
    obtain ⟨⟨P', t', y', hMonicIdentity, hCoeffEqInvMulCancel, hHPP⟩, O, hOT, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ hdegImpl
      (by linarith) (fun O hO => by linarith [hO.2, CenterInvariantCondition.valueNonneg_2 (valueImpl O y₀)]) hLeAddRightIdentity_5
          hKLeG hN le_rfl
    rw [hg₀] at hCoeffEqInvMulCancel
    have hminImpl_2 := hminImpl P' t' y' hMonicIdentity hCoeffEqInvMulCancel
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have hcXImpl : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := addLeX_4 hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      maxLeAdd_10 hγ hcXImpl (Nat.cast_nonneg _) logDiscr_23
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', liftCondition_191, logBoundLtOfLtOfLe, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := addBound_696 (e := (e : ℝ)) (c := (CutOutInWeightContainsSpecial : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [hOT.1]) hminImpl_2 hHPP
    have hM : h + σ ≤ hspanFinrank_2 G g k := by
      have : (hspanFinrank_2 G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + CutOutInWeightContainsSpecial) + a + 1) := by
        simp [hspanFinrank_2, logBoundLtOfLtOfLe, ha, he, smallInProof_8, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self hcXImpl (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ factorialInProof_13 G g k := by
      have hvImpl : (factorialInProof_13 G g k : ℝ) = a * (1 + c) * (1 + hspanFinrank_2 G g k) + a * e := by
        simp [factorialInProof_13, logBoundLtOfLtOfLe, ha, hc, he, hg', hn]
      rw [hvImpl]
      exact addBound_706 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => valueImpl O t₀) '' Small ⊆ {x : E | ht x ≤ (factorialInProof_13 G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (valueImpl O t₀) ≤ _
      linarith [hO.2, CenterInvariantCondition.valueNonneg_2 (valueImpl O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem valueLeFinrank_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hF : NumberFieldFinrankCondition_20) (hW :
    NumberFieldIntermediateField G)
    (hSub : NumberFieldDegreeLeCondition_3 G) (hL : ErrNumberFieldCondition_2 G) (hK : ErrNumberFieldCondition G) (hB : CorollariesCondition_5 G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (pointsImpl F K)) (hKc : IsCurveFunctionField F K) (hGenusEqG : functionFieldGenus F K = g) (hm : IsModel G₀ t y)
    (hd : DegreeLe G₀ (hspanFinrank g))
    (hminImpl : ∀ (P : F[X][X]) (t' y' : K), IsModel P t' y' → DegreeLe P (hspanFinrank g) →
      height G₀ ≤ height P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ height G₀ + σ) (hcoefImpl : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, valueImpl O t ∈ adjoin ℚ T ∧ valueImpl O y ∈ adjoin ℚ T ∧ σ ≤ ht (valueImpl O t) + ht (valueImpl
        O y)) :
    ((fun O => valueImpl O t) '' Q).encard ≤ hspanFinrankFactorial G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := CenterInvariantCondition.existsBaseChangeToAffine E G₀ hcoefImpl
  have hmodImpl : IsModel (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have hdegImpl : DegreeLe G₁ (hspanFinrank g) := 
    (CenterInvariantCondition.degreeLeIff f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height G₁ = height G₀ := by rw [← hG₁, CenterInvariantCondition.heightIdentity_12 f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, hCellIdentity_4, hpts⟩ :=
    hSub E F K G₁ t y (hspanFinrank g) hKc hdegImpl hmodImpl
  have hg₀ : functionFieldGenus E K₀ = g := hgen.trans hGenusEqG
  have h2 : 2 ≤ functionFieldGenus E K₀ := by rw [hg₀]; exact hg
  have logDiscr_23 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (height G₀ + σ) (CenterInvariantCondition.intermediateFieldEqTop_7
        T)
      (by linarith [CenterInvariantCondition.heightNonneg G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have hDegreeLeHspanFinrank : ∀ (P : E[X][X]) (t' y' : K₀), IsModel P t' y' → DegreeLe P (hspanFinrank g) →
      height G₁ ≤ height P + 1 := by
    intro P t' y' hP hNatDegreeLeN
    obtain ⟨t'', y'', hHmIdentity⟩ := hCellIdentity_4 P t' y' hP
    have := hminImpl _ t'' y'' hHmIdentity ((CenterInvariantCondition.degreeLeIff f P _).2 hNatDegreeLeN)
    rwa [CenterInvariantCondition.heightIdentity_12 f h3, ← hh₁] at this
  have hbig : hspanFinrank g + liftCondition_191 G g + finrank ℚ E ≤ hspanFinrank_3 G g (finrank ℚ E) :=
    (mulLePow_3 hG _).trans (Nat.le_add_right _ _)
  have hPolynomialDvdG : G (hspanFinrank g) ≤ hspanFinrank_3 G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have finsuppSingle_53 := addGtCard_2 hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ hdegImpl hσ logDiscr_23 hDegreeLeHspanFinrank
  have expInProof_151 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (hspanFinrank g)
    (hspanFinrank_3 G g (finrank ℚ E)) hK₀ h2 hm₀ hdegImpl hPolynomialDvdG (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (hspanFinrank g) * (1 + height G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((hspanFinrank_3 G g (finrank ℚ E) : ℝ) + 1) +
      G (hspanFinrank_3 G g (finrank ℚ E)))) with hRestrictScalarsEqBy
  set s : pointsImpl E K₀ → ℝ := fun O => ht (valueImpl O t₀) + ht (valueImpl O y₀) with hs
  have hsub : (fun O => valueImpl O t) '' Q ⊆ (fun O => valueImpl O t) '' B ∪
      f '' ((fun O => valueImpl O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => valueImpl O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, hIsDiscreteValuationRing_2, rfl⟩
    by_cases hOB : O ∈ B
    · exact Or.inl ⟨O, hOB, rfl⟩
    · right
      obtain ⟨ht', hy', hValuationLeOneIffIdentity⟩ := hQ O hIsDiscreteValuationRing_2
      obtain ⟨valuationSubringRatFunc_4, e1, e2⟩ := hpts O hOB ⟨valueImpl O t, ht'⟩ ⟨valueImpl O y, hy'⟩ rfl rfl
      refine ⟨valueImpl valuationSubringRatFunc_4 t₀, ?_, by rw [e1]; rfl⟩
      have hSMemO : σ ≤ s valuationSubringRatFunc_4 := by
        have e3Impl : ht (valueImpl valuationSubringRatFunc_4 t₀) = ht (valueImpl O t) := by rw [e1, ← h3]; rfl
        have e4 : ht (valueImpl valuationSubringRatFunc_4 y₀) = ht (valueImpl O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (valueImpl valuationSubringRatFunc_4 t₀) + ht (valueImpl valuationSubringRatFunc_4 y₀)
        rw [e3Impl, e4]
        exact hValuationLeOneIffIdentity
      by_cases hΛ : s valuationSubringRatFunc_4 ≤ Λ₀
      · exact Or.inr ⟨valuationSubringRatFunc_4, ⟨hSMemO, hΛ⟩, rfl⟩
      · exact Or.inl ⟨valuationSubringRatFunc_4, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans expInProof_151) finsuppSingle_53)))).trans ?_
  simp only [hspanFinrankFactorial]
  push_cast
  exact le_rfl

private theorem valueLeRange {G : ℕ → ℕ} (hG : ValuationCondition G) (hF : NumberFieldFinrankCondition_20) (hW : NumberFieldIntermediateField G)
    (hSub : NumberFieldDegreeLeCondition_3 G) (hL : ErrNumberFieldCondition_2 G) (hK : ErrNumberFieldCondition G) (hB : CorollariesCondition_5 G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (finiteDimensionalInProof_43 : finrank ℚ F = d) (hKc : IsCurveFunctionField F K) (hGenusEqG : functionFieldGenus F K = g) (hm : IsModel G₀ t y)
    (hd : DegreeLe G₀ (hspanFinrank g))
    (hminImpl : ∀ (P : F[X][X]) (t' y' : K), IsModel P t' y' → DegreeLe P (hspanFinrank g) →
      height G₀ ≤ height P + 1)
    (S : Set (pointsImpl F K)) (hS : S.Finite) :
    ((fun O => valueImpl O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), hspanFinrankFactorial G g k := by
  set s : pointsImpl F K → ℝ := fun O => ht (valueImpl O t) + ht (valueImpl O y) with hsdef
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (CenterInvariantCondition.valueNonneg_2 _)
      (CenterInvariantCondition.valueNonneg_2 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : pointsImpl F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = valueImpl O' t ∨ x = valueImpl O' y)}
  set Φ : pointsImpl F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' hHO =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        hHO, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans finiteDimensionalInProof_43)
  have hcov : (fun O => valueImpl O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => valueImpl O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((CenterInvariantCondition.encardLeCard_2 _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨valuationSubringRatFunc_4, hSubalgebraEqSubmodule, hToFinsetExistsMinImage⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ valuationSubringRatFunc_4 := fun O hO => by
    rcases le_total (s O) (s valuationSubringRatFunc_4) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans hSubalgebraEqSubmodule.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hSubalgebraEqSubmodule.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T valuationSubringRatFunc_4, ht x ≤ height G₀ + s valuationSubringRatFunc_4 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, smallInProof_9, rfl | rfl⟩)
    · linarith [CenterInvariantCondition.coeffLeNatDegree G₀ hx, hs0 valuationSubringRatFunc_4]
    · linarith [CenterInvariantCondition.valueNonneg_2 (valueImpl O y), CenterInvariantCondition.heightNonneg G₀]
    · linarith [CenterInvariantCondition.valueNonneg_2 (valueImpl O t), CenterInvariantCondition.heightNonneg G₀]
  have hcoefImpl : ∀ i j, (G₀.coeff i).coeff j ∈ Φ valuationSubringRatFunc_4 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, valueImpl O t ∈ Φ valuationSubringRatFunc_4 ∧ valueImpl O y ∈ Φ valuationSubringRatFunc_4 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := valueLeFinrank_2 hG hF hW hSub hL hK hB hg G₀ t y (T valuationSubringRatFunc_4) (s valuationSubringRatFunc_4) R hKc hGenusEqG hm hd
      hminImpl
    (hs0 valuationSubringRatFunc_4) hT hcoefImpl fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, hToFinsetExistsMinImage O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T valuationSubringRatFunc_4)) = k from hSubalgebraEqSubmodule.2] at this

private theorem powBoundInProof_1832 {G : ℕ → ℕ} (hG : ValuationCondition G) {g k b : ℕ} (hgb : g ≤ b) (hkbImpl : k ≤ b) :
    hspanFinrankFactorial G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => xLePow_4 hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have hk0Impl : k ≤ G^[0] b := hkbImpl
  have h4 : 4 ≤ G^[1] b := smallLePow hG b le_rfl
  have h1 : 1 ≤ G^[1] b := smallLePow hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := smallLePow hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := mulLeMax_2 hG hg0 hg0
  have hPowIdentity_747 : g * g * g ≤ G^[2] b := mulLeMax_2 hG hgg (up hg0 (by norm_num))
  have expInProof_148 : 4 * 4 ≤ G^[2] b := mulLeMax_2 hG h4 h4
  have hn : hspanFinrank g ≤ G^[3] b := by
    have := mulLeMax_2 hG expInProof_148 hPowIdentity_747
    calc hspanFinrank g = 12 * (g * g * g) := by simp only [hspanFinrank]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (hspanFinrank g) ≤ G^[4] b := powBoundInProof_131 hG hn
  have hc : G k ≤ G^[1] b := powBoundInProof_131 hG hk0Impl
  have ha2Impl : G (hspanFinrank g) + 2 ≤ G^[5] b := addLeMax hG ha (up h2 (by norm_num))
  have hsq : (G (hspanFinrank g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact mulLeMax_2 hG ha2Impl ha2Impl
  have hk' : liftCondition_191 G g ≤ G^[7] b := mulLeMax_2 hG (up h4 (by norm_num)) hsq
  have hPowEqHk : hspanFinrank g + liftCondition_191 G g ≤ G^[8] b := addLeMax hG (up hn (by norm_num)) hk'
  have hHspanFinrankIdentity_4 : hspanFinrank g + liftCondition_191 G g + k ≤ G^[9] b := addLeMax hG hPowEqHk (up hk0Impl (by
      norm_num))
  have hPowEqZeroLe : 4 * (G (hspanFinrank g) + 2) ≤ G^[6] b := mulLeMax_2 hG (up h4 (by norm_num)) ha2Impl
  have hHspanFinrankIdentity_2 : 4 * (G (hspanFinrank g) + 2) * G (hspanFinrank g) ≤ G^[7] b :=
    mulLeMax_2 hG hPowEqZeroLe (up ha (by norm_num))
  have hHspanFinrankIdentity_3 : 4 * (G (hspanFinrank g) + 2) * G (hspanFinrank g) * G k ≤ G^[8] b :=
    mulLeMax_2 hG hHspanFinrankIdentity_2 (up hc (by norm_num))
  have hg' : hspanFinrank_3 G g k ≤ G^[11] b :=
    addLeMax hG (up (powBoundInProof_131 hG hHspanFinrankIdentity_4) (by norm_num)) (up hHspanFinrankIdentity_3 (by norm_num))
  have he : G (hspanFinrank_3 G g k) ≤ G^[12] b := powBoundInProof_131 hG hg'
  have expInProof_151 : G (hspanFinrank g + G (hspanFinrank_3 G g k)) ≤ G^[14] b :=
    powBoundInProof_131 hG (addLeMax hG (up hn (by norm_num)) he)
  have hkeyImpl : G (hspanFinrank g + liftCondition_191 G g + G (hspanFinrank_3 G g k)) ≤ G^[14] b :=
    powBoundInProof_131 hG (addLeMax hG (up hPowEqHk (by norm_num)) he)
  have hKc : G (hspanFinrank g + liftCondition_191 G g) ≤ G^[9] b := powBoundInProof_131 hG hPowEqHk
  have hae : G (hspanFinrank g) * G (hspanFinrank_3 G g k) ≤ G^[13] b := mulLeMax_2 hG (up ha (by
      norm_num)) he
  have hs1 : G (hspanFinrank g) * G (hspanFinrank_3 G g k) + G (hspanFinrank g + liftCondition_191 G g) ≤ G^[14]
      b :=
    addLeMax hG hae (up hKc (by norm_num))
  have hs2Impl : (G (hspanFinrank g) + 2) *
      (G (hspanFinrank g) * G (hspanFinrank_3 G g k) + G (hspanFinrank g + liftCondition_191 G g)) ≤ G^[15] b :=
    mulLeMax_2 hG (up ha2Impl (by norm_num)) hs1
  have hEquivIdentity := addLeMax hG (up hae (by norm_num)) hs2Impl
  have hSBound_4 := addLeMax hG hEquivIdentity (up ha (by norm_num))
  have absDiv := addLeMax hG hSBound_4 (up h1 (by norm_num))
  have hSumUnivSixIdentity := mulLeMax_2 hG (up h2 (by norm_num)) absDiv
  have hM : hspanFinrank_2 G g k ≤ G^[20] b := addLeMax hG (up h1 (by norm_num)) hSumUnivSixIdentity
  have hc1 : 1 + G k ≤ G^[5] b := addLeMax hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (hspanFinrank g) * (1 + G k) ≤ G^[6] b := mulLeMax_2 hG (up ha (by norm_num)) hc1
  have hM1 : 1 + hspanFinrank_2 G g k ≤ G^[21] b := addLeMax hG (up h1 (by norm_num)) hM
  have hSmall_3 := mulLeMax_2 hG (up hac (by norm_num)) hM1
  have hΛ : factorialInProof_13 G g k ≤ G^[23] b := addLeMax hG hSmall_3 (up hae (by norm_num))
  have hTInProof : G (k + factorialInProof_13 G g k) ≤ G^[25] b :=
    powBoundInProof_131 hG (addLeMax hG (up hk0Impl (by norm_num)) hΛ)
  have i1Impl := addLeMax hG (up hkeyImpl (by norm_num)) hTInProof
  have i2Impl := addLeMax hG (up expInProof_151 (by norm_num)) i1Impl
  exact addLeMax hG (up ha (by norm_num)) i2Impl

private theorem disjointUnionBound {G : ℕ → ℕ} (hG : ValuationCondition G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), hspanFinrankFactorial G g k) * (2 * hspanFinrank g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => xLePow_4 hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), hspanFinrankFactorial G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), hspanFinrankFactorial G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => powBoundInProof_1832 hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hd1Impl : d + 1 ≤ G^[2] b := addLeMax hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (smallLePow hG b (by norm_num))
  have hs := mulLeMax_2 hG (up hd1Impl (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := mulLeMax_2 hG hg0 hg0
  have hPowIdentity_747 : g * g * g ≤ G^[2] b := mulLeMax_2 hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := smallLePow hG b le_rfl
  have expInProof_148 : 4 * 4 ≤ G^[2] b := mulLeMax_2 hG h4 h4
  have h2 : 2 ≤ G^[1] b := smallLePow hG b (by norm_num)
  have h2n : 2 * hspanFinrank g ≤ G^[4] b := by
    have hSmall_5 := mulLeMax_2 hG expInProof_148 hPowIdentity_747
    have := mulLeMax_2 hG (up h2 (by norm_num)) hSmall_5
    calc 2 * hspanFinrank g = 2 * (12 * (g * g * g)) := by simp only [hspanFinrank]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have hprodImpl := mulLeMax_2 hG (hsum.trans hs) (up h2n (by norm_num))
  exact up hprodImpl (by norm_num)

end LiftCondition_69

theorem liftCondition_90 : LiftCondition_69 := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, hdegImpl, hminImpl⟩ := CenterInvariantCondition.heightBound_15 hM hKc rfl hg2
  set n := hspanFinrank (functionFieldGenus F K) with hn
  set Bd := ∑ k ∈ Finset.range (finrank ℚ F + 1), LiftCondition_69.hspanFinrankFactorial G (functionFieldGenus F K) k
      with hBd
  have hAevalEqAlgebraMap_3 : ((fun O : pointsImpl F K => valueImpl O t) '' Set.univ).encard ≤ Bd :=
    LiftCondition_69.encardLeB_3 _ fun S _ hS =>
      LiftCondition_69.valueLeRange hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm hdegImpl
          hminImpl S hS
  have hfin : ((fun O : pointsImpl F K => valueImpl O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      hAevalEqAlgebraMap_3
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hSLeUniv : ∀ c : F, {O : pointsImpl F K | valueImpl O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact hdegImpl.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (pointsImpl F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | valueImpl O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have hcountImpl : (pointsImpl F K).encard ≤ ((Bd * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (pointsImpl F K).encard = (Set.univ : Set (pointsImpl F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((CenterInvariantCondition.encardLeCard_2 _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => hSLeUniv c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ Bd := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact hAevalEqAlgebraMap_3
    push_cast
    gcongr
  refine hcountImpl.trans ?_
  exact_mod_cast (LiftCondition_69.disjointUnionBound hG (functionFieldGenus F K) (finrank ℚ F)).trans (hG' _)

end Corollaries.Curves
