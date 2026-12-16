import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.MvPolynomialDistinct
import P.AbcPolynomialMethod.GrowthSteps.HeightLeFinrank

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework NumberField Module _root_.AbcStatement Height Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem powBoundInProof_356 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCondition a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold arithmeticInProof
  have expInProof_148 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) expInProof_148

private theorem addBound_159 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCondition a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem powBoundInProof_6 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCondition a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (addBound_159 h _))

private theorem elimLeOne {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (honeImpl : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, honeImpl]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem zLeMul {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (hJImpl : Y * z ≤ J) : z ≤ ρ * J := by
  have kInProof : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY kInProof) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left hJImpl kInProof

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem subLeLog {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x - y) ≤ Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B} {g g₁ : ℕ} (h : EffectiveFormSteps.CardArithmeticCondition g 𝓜) (hg : g ≤
        g₁) : EffectiveFormSteps.CardArithmeticCondition g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded g P → Bounded g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeBoundedDegreeCondition g q → NatDegreeBoundedDegreeCondition g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ} {g g₁ : ℕ}
    (h : EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g 𝒜) (hg : g ≤ g₁) :
        EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded g P → Bounded g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, NatDegreeBoundedDegreeCondition g q → NatDegreeBoundedDegreeCondition g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem arithmeticInProof_127 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : WittVectorData Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.CardNatAbsCondition g) (hg : g ≤ g₁) : 𝒞.CardNatAbsCondition g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem sizesStep : WittVectorCondition_2 := by
  intro a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize hs hn
    hgen F _ _ hdim J c t ϑ v u f₀ f₁ hJImpl hcJ hI hptImpl hvImpl hu hinf hfin horder
  have hcastInProof := step.1
  set d := finrank ℚ F with hSubEqD
  obtain ⟨D, hcompG, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn (by omega)
  set b : ℕ := g * (D * g ^ 2 * d + 1) with hcposInProof_3
  obtain ⟨hCardEqBy_19, -⟩ := hvalid.2.2
  have hCardIdentity_11 := hsize.1
  set N := G g with hN
  have hCoeffLeN : g ≤ N := (by omega : g ≤ a + g + 2).trans (addBound_159 hcastInProof g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (addBound_159 hcastInProof g)
  have hDLeN : d ≤ N + 1 := by omega
  have isIntegralAdjoin_72 : b ≤ 2 * (N + 1) ^ 6 := by
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) := by
      rw [hcposInProof_3]
      gcongr
      · omega
      · omega
      · omega
      · exact Nat.one_le_pow _ _ (by omega)
    have h5 : (N + 1) ^ 5 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) =
        (N + 1) ^ 5 + (N + 1) ^ 6 := by ring
    omega
  have hPowEqLeTrans_9 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hg₁ : g + b + D ≤ G N := by
    have := powBoundInProof_356 hcastInProof N
    omega
  set M := G (G N) with hM
  have encodeInProof_9 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (addBound_159 hcastInProof _)
  set E := G (g + b) with hE
  have coreInProof_94 : E ≤ M := hcastInProof.1 (by omega)
  have hgEImpl : g < E := (by omega : g < a + (g + b) + 2).trans_le (addBound_159 hcastInProof _)
  set g' := G M with hg'
  have hAddEqAddBound_3 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (addBound_159 hcastInProof _)
  have hCardIdentity_13 := powBoundInProof_356 hcastInProof M
  have hMulEqOne_2 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCardEqMulLeMul_3 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have heightLeFinrank : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have hPowEqPowBound : G g' ≤ G' g := by
    have hMulLeMulOfNonnegLeftIdentity_5 := powBoundInProof_6 hcastInProof (by norm_num : 5 ≤ 9) g
    exact hMulLeMulOfNonnegLeftIdentity_5.trans (step.2 g)
  have hLeMulOfPosLeftIdentity : E ≤ G' g := by
    have pointsInProof_15 : G^[3] g ≤ G^[9] g := powBoundInProof_6 hcastInProof (by norm_num) g
    exact coreInProof_94.trans (pointsInProof_15.trans (step.2 g))
  obtain ⟨𝒜, hcov, hEt, pderivInProof_13, hpts⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (mvPolynomialBoundedDegree_2 hvalid.2.2 (by omega)) (arithmeticInProof_127 hsize (by omega)) (by omega)
  have hcov' : EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g' 𝒜 := boundedDegree_12 hcov ((hcastInProof.1
      hg₁).trans (by omega))
  have hPrimeAevalCondition : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', AevalCondition_3 I c' → SubfieldMvPolynomialCondition 𝒜 p n E
      E c' :=
    fun p _ hp c' hc' => pderivInProof_13 p n E c' (hD b p hp c' hc' (hgen p (hgEImpl.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with hvalidInProof
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [hvalidInProof]; exact_mod_cast this
  have hQ1Impl : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, hDenIdentity_3⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E d g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (hEt I hvalid.1) hPrimeAevalCondition heightLeFinrank hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ hQ1Impl.ne').symm)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hvalid.1 F c t ϑ v hI hptImpl.1 hptImpl.2.1 hptImpl.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have hValuePos_4 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI hptImpl.1 hptImpl.2.1 hptImpl.2.2).1
  have hv0Impl : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMvPolynomialNeMulNeZero : ∀ f, 𝒞.mvPolynomialInProof_4 v u f ≠ 0 := fun f => mul_ne_zero (hv0Impl _) (Units.ne_zero _)
  obtain ⟨hD0, hPolynomialGtAlgebraMap, hz, hβ⟩ := hpts F c t ϑ v u hptImpl
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))
  have hQ2Impl : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hHahnSeriesIdentity : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ hQ2Impl
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le hHahnSeriesIdentity
      (by linarith : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hClosedBallMembership : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ hQ2Impl hPowEqPowBound
  have hd0Impl : (0 : ℝ) < d := by rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgJ : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [hvalidInProof]; linarith) hJ0Impl
  have hEvalDerivationEqBy : 1 * J ≤ ExplicitBounds.infinitePlaceMult_2
      (fun f => evalMvPolynomial c x ϑ (𝒜.β f) / mvPolynomialInProof_13 c x 𝒜.D) a' b' := by
    have hfunImpl : (fun f => evalMvPolynomial c x ϑ (𝒜.β f) / mvPolynomialInProof_13 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.mvPolynomialInProof_4 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [hfunImpl, AbcToolkit.powEqAdd_2 (fun f : ψ × Φ => 𝒞.mvPolynomialInProof_4 v u f.1) (fun f => v f.2)
      (fun f => hMvPolynomialNeMulNeZero _) (fun f => hv0Impl _) b D a' b']
    have hS : ExplicitBounds.infinitePlaceMult_2
        (fun f : ψ × Φ => 𝒞.mvPolynomialInProof_4 v u f.1) a' b' = ExplicitBounds.infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ ExplicitBounds.infinitePlaceMult_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := ExplicitBounds.primeAlgebraicNumbers.infinitePlaceLeLogHeight_2 v hv0Impl y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := hvImpl f
        rw [AbcStatement.ht, ← hSubEqD, div_le_iff₀ hd0Impl] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have finiteIndexInProof_16 : (b : ℝ) = g * (D * g ^ 2 * d + 1) := by rw [hcposInProof_3]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 * d := by positivity
    have h1 : (D * g ^ 2 * d + 1) * J ≤ (b : ℝ) * ExplicitBounds.infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁ := by
      rw [finiteIndexInProof_16]
      calc ((D : ℝ) * g ^ 2 * d + 1) * J
          ≤ (D * g ^ 2 * d + 1) * (g * ExplicitBounds.infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 * d + 1) * ExplicitBounds.infinitePlaceMult_2 (𝒞.mvPolynomialInProof_4 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * ExplicitBounds.infinitePlaceMult_2
        (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * d * J := by ring
    have h4 : ((D : ℝ) * g ^ 2 * d + 1) * J = D * g ^ 2 * d * J + J := by ring
    linarith
  have hdisc : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J := zLeMul hClosedBallMembership hXY hρ (by linarith) hJImpl
  have hCBound_4 : ∀ j, AbcStatement.ht (c j) ≤ ρ * J :=
    fun j => zLeMul hClosedBallMembership hXY hρ (valueNonneg_2 _) (hcJ j)
  have hxC : ∀ l, AbcStatement.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement.ht (t i) ≤ C * J
      rw [← oneLeExpExp i]
      exact (hvImpl _).trans hgJ
    · exact (hu j).trans hgJ
  have hAbcStatementEqBy : AbcStatement.ht ϑ ≤ C * J := by
    rw [← hValuePos_4]
    have h1 := subLeLog (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := hvImpl a₁
    have h4 := hvImpl a₂
    rw [hvalidInProof]
    linarith
  have filterInProof_54 : ∀ f, evalMvPolynomial c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (hMvPolynomialNeMulNeZero f.1)) (pow_ne_zero _ (hv0Impl f.2)) h1.symm
  have hfin' : ∀ (w : FinitePlace F) i, w (evalMvPolynomial c x ϑ (𝒜.z (b' w) i) / mvPolynomialInProof_13
      c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have hLogEqBy_8 :
      ∀ (w : InfinitePlace F) i, w (evalMvPolynomial c x ϑ (𝒜.z (a' w) i) / mvPolynomialInProof_13 c x
          𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, hH0, hdegImpl, hcoefImpl, logHeightLeFinrank⟩ :=
    hDenIdentity_3 F hSubEqD.symm J c x ϑ a' b' hdisc hI hCBound_4 hxC hAbcStatementEqBy hD0 hPolynomialGtAlgebraMap filterInProof_54 hfin' hLogEqBy_8 hEvalDerivationEqBy
  exact ⟨H, hH0, hdegImpl.trans hLeMulOfPosLeftIdentity, fun α => (hcoefImpl α).trans_eq (inv_mul_eq_div _ _), logHeightLeFinrank⟩

end ExplicitBounds.NumberFieldAbc.GrowthSteps
