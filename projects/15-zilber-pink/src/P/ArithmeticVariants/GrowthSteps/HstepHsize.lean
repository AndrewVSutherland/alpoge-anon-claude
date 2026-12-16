module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.GrowthSteps.DomainGtForm
public import P.ArithmeticVariants.GrowthSteps.MvPolynomialCardCondition
public import P.ArithmeticVariants.GrowthSteps.MvPolynomial2

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Fintype (card)
open FinsetProdPowSubTheory InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (LiftCondition_6.valueNonneg_2)

namespace DegreeMapDomainDegreeDerivativeLtTheory

theorem powBoundInProof_429 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem expBound_33 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := powBoundInProof_429 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h9Impl := h.2 g
  have i1Impl : G g ≤ G (G g) := hle _
  have i2Impl : G (G g) ≤ G (G (G g)) := hle _
  have i4Impl : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have i3Impl : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans i3Impl (h4.trans h9Impl), le_trans (i4Impl.trans (le_trans ?_ i3Impl)) (h4.trans h9Impl),
    le_trans i1Impl (le_trans i2Impl (le_trans ?_ i3Impl) |>.trans (h4.trans h9Impl))⟩
  · nlinarith
  · nlinarith

theorem boundedDegree_7 {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : NatDegreeBoundedDegreeCondition n P) (hn : n ≤ n') :
    NatDegreeBoundedDegreeCondition n' P :=
  ⟨h.1.trans hn, fun k => MvPolynomialBoundedDegreeCondition.boundedDegree hn (h.2 k)⟩

theorem polynomialDerivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : NatDegreeBoundedDegreeCondition n P) :
    NatDegreeBoundedDegreeCondition (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := MvPolynomialBoundedDegreeCondition.boundedDegree_3 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _

theorem derivativeNeZero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmonImpl : W.Monic) (hPolynomialGtAlgebraMap : evalDerivation c T ϑ W = 0)
    (hminImpl : Arithmetic.V.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c T ϑ W) : evalDerivation c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1Impl : W = 1 := hmonImpl.natDegree_eq_zero.1 (by omega)
    subst hW1Impl
    simp [evalDerivation] at hPolynomialGtAlgebraMap
  have := hminImpl _ (Polynomial.degree_derivative_lt hmonImpl.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmonImpl.coeff_natDegree, one_mul] at this
  simp only [derivationInProof_2, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem boundedDegree_69 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded g (rename f Q)) : Bounded g Q :=
  MvPolynomialBoundedDegreeCondition.boundedDegree_24 (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem totalDegreeIdentity_6 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (evalDerivation c t θ B)) :
    evalDerivation c t θ (domainGtForm B A f) = evalDerivation c t θ B ^ f.totalDegree *
      aeval (fun l => evalDerivation c t θ (A l) * Ring.inverse (evalDerivation c t θ B)) f := by
  set b := evalDerivation c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [domainGtForm, evalDerivation, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [derivationInProof_2, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have hdegImpl : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [hdegImpl]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem hstepHsize_4 (hJImpl : NumberFieldRelativeInequalityAt_3) (hS : NumberFieldRelativeInequalityAt_5) (hP : MvPolynomialCardCondition_29) : HeightTransferCondition_2 := by
  intro injectiveAlgebraMap_25 a G G' hstepImpl diteEqLeftOfEqTrue numInProof_6 leMaxRight hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize isIntegralInProof_181 t
  let z₀ : Arithmetic.V.PointImpl ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have hvalImpl : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [Arithmetic.V.PointImpl.val, z₀]
  have het := hJImpl σ r 𝓛 x V A isIntegralInProof_181
  obtain ⟨K', _, _, x', z', -, hF, hx', hzeroImpl, hind, -⟩ := injectiveAlgebraMap_25 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (vEqAlgebraicIndependent 𝓛)) (matrixCard 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hvalImpl]; exact het)
  set T := Finset.univ.map (vEqAlgebraicIndependent 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [Arithmetic.V.PointImpl.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [Arithmetic.V.PointImpl.val, z₀] using this
  let adjoinMembership : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have hqA : ∀ q, z'.φ (adjoinMembership q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hMatrixCardEqBy_2 : AevalPderivCondition T (fun i => subst 𝓛.c (matrixCard 𝓛 i)) x' := by
    refine derivationPderivGt z'.A z'.φ 𝓛.c (adjoinMembership ∘ 𝓛.c) (fun k => rfl) (fun k => hqA _) T (matrixCard 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← derivationEqAeval_2]
    exact hzeroImpl i hi
  have hAlgebraicIndependentIdentity_2 : AlgebraicIndependent ℚ (x' ∘ vEqAlgebraicIndependent 𝓛) :=
    hind.comp (fun j => ⟨vEqAlgebraicIndependent 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (vEqAlgebraicIndependent 𝓛).injective (congrArg Subtype.val h))
  have hAevalIdentity_6 : ∀ i, Bounded g (matrixCard 𝓛 i) := by
    rintro (i | i)
    · exact MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', hHspec_3, hθ, hsizeInProof_2, hBBound_6, hAb, hmonImpl, hgen⟩ := leMaxRight g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (vEqAlgebraicIndependent 𝓛) (matrixCard 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hAevalIdentity_6 hMatrixCardEqBy_2 hAlgebraicIndependentIdentity_2
  obtain ⟨hPolynomialGtAlgebraMap, hminImpl, hB0, hAx⟩ := hgen
  set sumSubtypeAddSumSubtype := derivationInProof_2 (algebraMap ℚ K' ∘ c') x' θ with hNNRealIdentity_4
  set ϑ : ℚ := derivationInProof_2 c' x θ with hValuePos_4
  let isAdicCompleteIdeal_2 : γ' → z'.A := fun k => adjoinMembership (c' k)
  let derivationInProof_139 : z'.A := derivationInProof_2 isAdicCompleteIdeal_2 xA θ
  have hsub : ∀ P, ((evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P : z'.A) : K') =
      evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype P := fun P => by
    have h1 := elimIdentity z'.A.subtype isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P
    have h2 := wittVectorEqDerivation z'.A.subtype isAdicCompleteIdeal_2 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have hCNotMemAdjoin : z'.φ ∘ isAdicCompleteIdeal_2 = c' := funext fun k => hqA _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P) = evalDerivation c' t ϑ P := fun P => by
    rw [elimIdentity, wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have hspec0 : ∀ P, evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype P = 0 → evalDerivation c' t ϑ P = 0 := by
    intro P h
    have : evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hordle : ∀ l, evalDerivation c' t ϑ B * x l = evalDerivation c' t ϑ (A' l) := fun l => by
    have : evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 B * xA l = evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hCIdentity_4 : evalDerivation c' t ϑ W = 0 := hspec0 W hPolynomialGtAlgebraMap
  have hDerivationIdentity_6 : ∀ q, ((derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q : z'.A) : K') = derivationInProof_2 (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, wittVectorEqDerivation]; rfl
  have hDerivationIdentity_7 : ∀ q, z'.φ (derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q) = derivationInProof_2 c' t q := fun q => by
    rw [wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have carrierInProof_15 : 1 ≤ 𝓛.heightImpl := by
    unfold IsAlgClosedCharZeroCondition_2.heightImpl
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => LiftCondition_6.valueNonneg_2 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.heightImpl := hHspec_3.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.heightImpl := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.heightImpl) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast hHspec_3.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.heightImpl := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := expBound_33 hstepImpl g
  have hmono := hstepImpl.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → NatDegreeBoundedDegreeCondition n b →
      evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype b ≠ 0 →
      evalDerivation c' t ϑ b = 0 → MvPolynomialAevalCondition_2 (G' g) (G' g * 𝓛.heightImpl) t := by
    intro n b hn1 hn2 hb' hNeInProof hz
    obtain ⟨q, b'', hqb, -, hq0Impl, hqe⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ sumSubtypeAddSumSubtype W b hmonImpl (boundedDegree_7 hsizeInProof_2 hn1) hb'
      hPolynomialGtAlgebraMap hminImpl hNeInProof
    have hqt : derivationInProof_2 c' t q = 0 := by
      have e1 : derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q = evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 b'' * evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 b :=
        Subtype.ext (by push_cast; rw [hDerivationIdentity_6, hsub, hsub]; exact hqe)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hDerivationIdentity_7] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := mapZeroOneLeTwoPow diteEqLeftOfEqTrue c' hqb hq0Impl hqt
    have hPolynomialDvdG : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.heightImpl) :=
          mul_le_mul (by exact_mod_cast hPolynomialDvdG) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => LiftCondition_6.valueNonneg_2 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.heightImpl := by push_cast; ring
      _ ≤ G' g * 𝓛.heightImpl := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have hSquarefreeIdentity := powBoundInProof_429 hstepImpl.1 (G g)
  have hDerivativeIdentity_2 : g ≤ G g := by nlinarith [powBoundInProof_429 hstepImpl.1 g]
  by_cases hunitInProof_5 : evalDerivation c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) hBBound_6 hB0 hunitInProof_5)
  by_cases hCommuteIdentity : evalDerivation c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (polynomialDerivative hsizeInProof_2)
      (derivativeNeZero _ _ _ hmonImpl hPolynomialGtAlgebraMap hminImpl) hCommuteIdentity)
  right
  have hcoord : FieldCharZeroCharZeroData.coordImpl ⟨W, B, A', hmonImpl⟩ c' t ϑ = x :=
    funext fun l => by rw [FieldCharZeroCharZeroData.coordImpl, ← hordle l, mul_div_cancel_left₀ _ hunitInProof_5]
  have boundedDegree_142 : ∀ i, Bounded g (ρ i) := fun i => boundedDegree_69 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : FieldCharZeroCharZeroData.RegularImpl ⟨W, B, A', hmonImpl⟩ c' t ϑ := ⟨hCIdentity_4, hCommuteIdentity, fun l => by rw [hcoord]; exact isIntegralInProof_181.ne_zero l⟩
  have aevalInProof_83 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzeroImpl (.inr i) (by simp [hT, vEqAlgebraicIndependent])
    simpa [matrixCard, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', hmonImpl⟩, c', ϑ, ⟨hHspec_3.2.1.trans hb.2.2, boundedDegree_7 hsizeInProof_2 hb.2.2,
    boundedDegree_7 hBBound_6 hb.2.2, fun l => boundedDegree_7 (hAb l) hb.2.2,
    fun i => MvPolynomialBoundedDegreeCondition.boundedDegree (le_trans hDerivativeIdentity_2 hb.2.2) (boundedDegree_142 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    isAdmissibleInProof_9 _ ρ c' 𝓛.e x' sumSubtypeAddSumSubtype hAlgebraicIndependentIdentity_2 hminImpl hPolynomialGtAlgebraMap hB0 hAx aevalInProof_83, hreg, hcoord,
    ⟨θ, 1, MvPolynomialBoundedDegreeCondition.boundedDegree hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, derivationInProof_2, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', hmonImpl⟩ c' j ϑ hHspec_3.1 isIntegralInProof_181 hreg hcoord ?_
    intro S _ _ t' θ hAlgebraMapIdentity_22 hBuImpl
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have hgenericImage : (fun l => evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype (A₂ l) /
        evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [derivationInProof_2]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have hAlgebraMapGt : (fun l => evalDerivation (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => evalDerivation (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (evalDerivation (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have hvImpl := Ring.mul_inverse_cancel _ hBuImpl
        simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hvImpl ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, hvImpl, mul_one]; simp [derivationInProof_2]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (vEqAlgebraicIndependent 𝓛)
      · exact Or.inr hi
      left
      have hiTImpl : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have rEqZero : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (matrixCard 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← hHspec_3.1]
          · rfl
        rw [heq]; exact hzeroImpl i hiTImpl
      have hgen : evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype
          (domainGtForm B A₂ (rename (Sum.map j id) (matrixCard 𝓛 i))) = 0 := by
        rw [mvPolynomialIdentity_73 _ _ _ _ _ _ hB0, hgenericImage, rEqZero, mul_zero]
      have h := algebraMapEqZero_22 c' hAlgebraicIndependentIdentity_2 hmonImpl hminImpl hPolynomialGtAlgebraMap hgen t' θ hAlgebraMapIdentity_22
      rw [totalDegreeIdentity_6 _ _ _ _ _ _ hBuImpl, hAlgebraMapGt] at h
      exact (hBuImpl.pow _).mul_right_eq_zero.1 h
    · have hgen : evalDerivation (algebraMap ℚ K' ∘ c') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype
          (A' (vEqAlgebraicIndependent 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (vEqAlgebraicIndependent 𝓛 i)
        simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [derivationInProof_2]
      have h := algebraMapEqZero_22 c' hAlgebraicIndependentIdentity_2 hmonImpl hminImpl hPolynomialGtAlgebraMap hgen t' θ hAlgebraMapIdentity_22
      simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hvImpl := Ring.mul_inverse_cancel _ hBuImpl
      simp only [evalDerivation] at hvImpl ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hvImpl, one_mul]
      simp [derivationInProof_2]
  · intro E _ _ z t₀ germInProof_16 h hz hspecInProof_2 hSubmoduleEqTop
    exact hP a G G' hstepImpl diteEqLeftOfEqTrue hInv γ' σ K' 𝓛.s r g ⟨W, B, A', hmonImpl⟩ ρ c' (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype t ϑ 𝓛.heightImpl
      ha ⟨hHspec_3.2.1, hsizeInProof_2, hBBound_6, hAb, fun i => MvPolynomialBoundedDegreeCondition.boundedDegree hDerivativeIdentity_2 (boundedDegree_142 i)⟩ carrierInProof_15 hc' hAlgebraicIndependentIdentity_2
      hPolynomialGtAlgebraMap hminImpl hreg E z t₀ germInProof_16 h hz hspecInProof_2 hSubmoduleEqTop

end DegreeMapDomainDegreeDerivativeLtTheory
end Arithmetic.V.GrowthSteps
