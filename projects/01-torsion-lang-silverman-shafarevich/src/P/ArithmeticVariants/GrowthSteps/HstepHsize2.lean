import P.ArithmeticVariants.GrowthSteps.ArithmeticPointsCondition
import P.ArithmeticVariants.GrowthSteps.HzeroDerivation
import P.ArithmeticVariants.GrowthSteps.HstepHsize

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.GrowthSteps.FinsetProdPowSubTheory Arithmetic.V.GrowthSteps.DegreeMapDomainDegreeDerivativeLtTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames heightImpl)
open Fintype (card)

namespace MvPowerSeriesCondition

theorem renameEqEval {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c t (rename (Sum.map Sum.inl id) q) = derivationInProof_2 (c ∘ Sum.inl) t q := by
  simp only [derivationInProof_2, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem renameEqInl_3 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = evalDerivation (c ∘ Sum.inl) t θ P := by
  have h : (derivationInProof_2 c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      derivationInProof_2 (c ∘ Sum.inl) t :=
    RingHom.ext fun q => renameEqEval c t q
  simp only [evalDerivation, Polynomial.eval₂_map, h]

theorem renameToRingHom_2 {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : NatDegreeBoundedDegreeCondition n P) : NatDegreeBoundedDegreeCondition n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact MvPolynomialBoundedDegreeCondition.boundedDegreeRename (h.2 k) f⟩

theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem sizeBound_2 {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.CardNatAbsCondition ρ n) (hn : n ≤ n') : 𝒮.CardNatAbsCondition ρ n' :=
  ⟨h.1.trans hn, boundedDegree_7 h.2.1 hn, boundedDegree_7 h.2.2.1 hn, fun l => boundedDegree_7 (h.2.2.2.1 l) hn,
    fun i => MvPolynomialBoundedDegreeCondition.boundedDegree hn (h.2.2.2.2 i)⟩

theorem powBoundInProof_333 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact powBoundInProof_429 hG _

theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [powBoundInProof_333 hG g n]) h

theorem mulLeMax_2 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := monotoneGtPow hG g hi
  have h2 := monotoneGtPow hG g hj
  have h3 := powBoundInProof_333 hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem addBound_599 {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end MvPowerSeriesCondition

open MvPowerSeriesCondition

theorem hstepHsize_3 : ArithmeticPointsCondition_2 := by
  intro hGNotMemIdeal hESImpl commuteInProof_56 hV hJImpl hS hstepInProof_4 zeroRe_3 cInProof_5 injectiveAlgebraMap_25 a G G' hstepImpl diteEqLeftOfEqTrue _ leMaxRight hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize isIntegralInProof_181 t
  have hG := hstepImpl.1
  let z₀ : Arithmetic.V.PointImpl F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have hvalImpl : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [Arithmetic.V.PointImpl.val, z₀]
  have het := hJImpl F σ r 𝓛 c₀ x V A isIntegralInProof_181
  obtain ⟨K', _, _, x', z', -, hF, hx', hzeroImpl, hind, -⟩ := injectiveAlgebraMap_25 F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (vEqAlgebraicIndependent 𝓛)) (matrixCard 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hvalImpl]; exact het)
  set T := Finset.univ.map (vEqAlgebraicIndependent 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [Arithmetic.V.PointImpl.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [Arithmetic.V.PointImpl.val, z₀] using this
  let adjoinMembership : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have hqA : ∀ q, z'.φ (adjoinMembership q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hMatrixCardEqBy_2 : AevalPderivCondition T (fun i => subst c₀ (matrixCard 𝓛 i)) x' := by
    refine hESImpl F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (adjoinMembership ∘ c₀) (fun k => rfl) (fun k => hqA _) T (matrixCard 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← SubringAlgebraMapCondition_2.derivationEqAeval_9]
    exact hzeroImpl i hi
  have hAlgebraicIndependentIdentity_2 : AlgebraicIndependent F (x' ∘ vEqAlgebraicIndependent 𝓛) :=
    hind.comp (fun j => ⟨vEqAlgebraicIndependent 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (vEqAlgebraicIndependent 𝓛).injective (congrArg Subtype.val h))
  have hAevalIdentity_6 : ∀ i, Bounded g (matrixCard 𝓛 i) := by
    rintro (i | i)
    · exact MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', hHspec_3, hθ, hsizeInProof_2, hBBound_6, hAb, hmonImpl, hgen⟩ := leMaxRight g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (vEqAlgebraicIndependent 𝓛) (matrixCard 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hAevalIdentity_6 hMatrixCardEqBy_2 hAlgebraicIndependentIdentity_2
  obtain ⟨hPolynomialGtAlgebraMap, hminImpl, hB0, hAx⟩ := hgen
  set sumSubtypeAddSumSubtype := derivationInProof_2 (algebraMap F K' ∘ c') x' θ with hNNRealIdentity_4
  have carrierInProof_15 : 1 ≤ heightImpl c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.LiftCondition_6.valueNonneg_2 (c₀ k)
    simp only [heightImpl]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * heightImpl c₀ := hHspec_3.2.2
  have hDerivativeIdentity_2 : g ≤ G g := by nlinarith [powBoundInProof_429 hG g]
  have hLeTransIdentity_5 : 1 ≤ G g := by nlinarith [powBoundInProof_429 hG g]
  have hH : 1 ≤ (G g : ℝ) * heightImpl c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast hLeTransIdentity_5
    nlinarith
  obtain ⟨δ, _, d, W₁, hHover, hδ, hHover_2, hd, hHover_3, hDegreeLeHspanFinrank, hoverImpl⟩ := hstepInProof_4 a G hG diteEqLeftOfEqTrue hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype W (G g * heightImpl c₀) hsa hHspec_3.2.1 hmonImpl hsizeInProof_2 hH hc' hAlgebraicIndependentIdentity_2 hPolynomialGtAlgebraMap hminImpl
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with hcImpl
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have hDerivationIdentity_14 : derivationInProof_2 (algebraMap F K' ∘ c'') x' θ₁ = sumSubtypeAddSumSubtype := by
    rw [hθ₁, renameEqEval]; rfl
  have hAlgebraMapDistinct_26 : evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype B₁ ≠ 0 := by
    rw [hB₁, renameEqInl_3]; exact hB0
  have hAlgebraMapIdentity_180 : ∀ l, evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype B₁ * x' l =
      evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype (A₁ l) := fun l => by
    rw [hB₁, hA₁, renameEqInl_3, renameEqInl_3]; exact hAx l
  set ϑ : F := derivationInProof_2 c'' x θ₁ with hValuePos_4
  let isAdicCompleteIdeal_2 : γ' ⊕ δ → z'.A := fun k => adjoinMembership (c'' k)
  let derivationInProof_139 : z'.A := derivationInProof_2 isAdicCompleteIdeal_2 xA θ₁
  have hsub : ∀ P, ((evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P : z'.A) : K') =
      evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype P := fun P => by
    have h1 := elimIdentity z'.A.subtype isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P
    have h2 := wittVectorEqDerivation z'.A.subtype isAdicCompleteIdeal_2 xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← hDerivationIdentity_14]; rfl
  have hCNotMemAdjoin : z'.φ ∘ isAdicCompleteIdeal_2 = c'' := funext fun k => hqA _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P) = evalDerivation c'' t ϑ P := fun P => by
    rw [elimIdentity, wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have hspec0 : ∀ P, evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype P = 0 → evalDerivation c'' t ϑ P = 0 := by
    intro P h
    have : evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hordle : ∀ l, evalDerivation c'' t ϑ B₁ * x l = evalDerivation c'' t ϑ (A₁ l) := fun l => by
    have : evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 B₁ * xA l = evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAlgebraMapIdentity_180 l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hCIdentity_4 : evalDerivation c'' t ϑ W₁ = 0 := hspec0 W₁ hHover_3
  have hDerivationIdentity_6 : ∀ q, ((derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q : z'.A) : K') = derivationInProof_2 (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, wittVectorEqDerivation]; rfl
  have hDerivationIdentity_7 : ∀ q, z'.φ (derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q) = derivationInProof_2 c'' t q := fun q => by
    rw [wittVectorEqDerivation, hCNotMemAdjoin, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := monotoneGtPow hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := powBoundInProof_333 hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have hCardEqBy_66 : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := hHspec_3.2.1
    nlinarith
  have hCLeH : ∀ k, ht (c'' k) ≤ G^[5] g * heightImpl c₀ := by
    have depInProof_131 : G g ≤ G^[5] g := monotoneGtPow hG g (i := 1) (j := 5) (by norm_num)
    have hPowEqPowLePowRight_2 : G^[3] (G g) * G g ≤ G^[5] g := mulLeMax_2 hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * heightImpl c₀ := hc' k
        _ ≤ G^[5] g * heightImpl c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast depInProof_131) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * heightImpl c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * heightImpl c₀ := by push_cast; ring
        _ ≤ G^[5] g * heightImpl c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqPowLePowRight_2) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * heightImpl c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * heightImpl c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hCLeH k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast hCardEqBy_66
    have h0 : (0 : ℝ) ≤ G^[5] g * heightImpl c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h9Impl : G^[9] g ≤ G' g := hstepImpl.2 g
  have hAckEqAckLeAck : G^[7] g ≤ G^[9] g := monotoneGtPow hG g (by norm_num)
  have hrel : ∀ b, NatDegreeBoundedDegreeCondition (2 * G (G g)) b → evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype b ≠ 0 →
      evalDerivation c'' t ϑ b = 0 → MvPolynomialAevalCondition_2 (G' g) (G' g * heightImpl c₀) t := by
    intro b hb' hNeInProof hz
    obtain ⟨q, b'', hqb, -, hq0Impl, hqe⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ sumSubtypeAddSumSubtype W₁ b hHover
      (boundedDegree_7 hHover_2 (by omega)) hb' hHover_3 hDegreeLeHspanFinrank hNeInProof
    have hqt : derivationInProof_2 c'' t q = 0 := by
      have e1 : derivationInProof_2 isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) q = evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 b'' * evalDerivation isAdicCompleteIdeal_2 (xA ∘ vEqAlgebraicIndependent 𝓛) derivationInProof_139 b :=
        Subtype.ext (by push_cast; rw [hDerivationIdentity_6, hsub, hsub]; exact hqe)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hDerivationIdentity_7] at e2
    have hR := commuteInProof_56 G diteEqLeftOfEqTrue F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ vEqAlgebraicIndependent 𝓛) q t hqb hq0Impl hqt
    have hLeTransIdentity : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have hPowEqLeTrans_12 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 hLeTransIdentity
    have dualCondition_5 : G^[3] g * G^[5] g ≤ G^[6] g := mulLeMax_2 hG g (by norm_num) (by norm_num)
    have hPowEqLeTrans_6 : G^[5] g ≤ G^[6] g := monotoneGtPow hG g (by norm_num)
    have hLe_77 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := powBoundInProof_333 hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine arithmeticOne hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := monotoneGtPow hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * heightImpl c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * heightImpl c₀ := by push_cast; ring
        _ ≤ G' g * heightImpl c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have hCInProof_8 : NatDegreeBoundedDegreeCondition (G g) B₁ := renameToRingHom_2 _ hBBound_6
  have hCInProof_10 : ∀ l, NatDegreeBoundedDegreeCondition (G g) (A₁ l) := fun l => renameToRingHom_2 _ (hAb l)
  by_cases hunitInProof_5 : evalDerivation c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (boundedDegree_7 hCInProof_8 (by omega)) hAlgebraMapDistinct_26 hunitInProof_5)
  by_cases hCommuteIdentity : evalDerivation c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (polynomialDerivative hHover_2) (derivativeNeZero _ _ _ hHover hHover_3 hDegreeLeHspanFinrank) hCommuteIdentity)
  right
  have hcoord : FieldCharZeroCharZeroData.coordImpl ⟨W₁, B₁, A₁, hHover⟩ c'' t ϑ = x :=
    funext fun l => by rw [FieldCharZeroCharZeroData.coordImpl, ← hordle l, mul_div_cancel_left₀ _ hunitInProof_5]
  have boundedDegree_142 : ∀ i, Bounded g (ρ i) := fun i => boundedDegree_69 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : FieldCharZeroCharZeroData.RegularImpl ⟨W₁, B₁, A₁, hHover⟩ c'' t ϑ := ⟨hCIdentity_4, hCommuteIdentity, fun l => by rw [hcoord]; exact isIntegralInProof_181.ne_zero l⟩
  have aevalInProof_83 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzeroImpl (.inr i) (by simp [hT, vEqAlgebraicIndependent])
    simpa [matrixCard, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := monotoneGtPow hG g (i := 1) (j := 3) (by norm_num)
  have hPowIdentity_652 : FieldCharZeroCharZeroData.CardNatAbsCondition ⟨W₁, B₁, A₁, hHover⟩ ρ (G^[3] g) :=
    ⟨hCardEqBy_66, boundedDegree_7 hHover_2 (by omega), boundedDegree_7 hCInProof_8 h1, fun l => boundedDegree_7 (hCInProof_10 l) h1,
      fun i => MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (boundedDegree_142 i)⟩
  have h3 : G^[3] g ≤ G' g := (monotoneGtPow hG g (by norm_num)).trans h9Impl
  have h5 : G^[5] g ≤ G' g := (monotoneGtPow hG g (by norm_num)).trans h9Impl
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, hHover⟩, c'', ϑ, sizeBound_2 hPowIdentity_652 h3, fun k => (hCLeH k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, hHover⟩ ρ c'' 𝓛.e x' sumSubtypeAddSumSubtype hAlgebraicIndependentIdentity_2 hDegreeLeHspanFinrank hHover_3 hAlgebraMapDistinct_26 hAlgebraMapIdentity_180 aevalInProof_83, hreg, hcoord,
    ⟨θ₁, 1, MvPolynomialBoundedDegreeCondition.boundedDegree (h1.trans h3) (MvPolynomialBoundedDegreeCondition.boundedDegreeRename hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, derivationInProof_2, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, hHover⟩ c'' (Sum.inl ∘ j) ϑ hHspec_3.1 isIntegralInProof_181 hreg hcoord ?_
    intro S _ _ t' θ' hAlgebraMapIdentity_22 hBuImpl
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have hgenericImage : (fun l => evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype (A₂ l) /
        evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hAlgebraMapDistinct_26 ⊢
        rw [mul_div_cancel_left₀ _ hAlgebraMapDistinct_26]; simp [derivationInProof_2]
      · simp only [A₂, Sum.elim_inr]; rw [← hAlgebraMapIdentity_180 l, mul_div_cancel_left₀ _ hAlgebraMapDistinct_26]
    have hAlgebraMapGt : (fun l => evalDerivation (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (evalDerivation (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => evalDerivation (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (evalDerivation (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have hvImpl := Ring.mul_inverse_cancel _ hBuImpl
        simp only [A₂, Sum.elim_inl, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hvImpl ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, hvImpl, mul_one]; simp [derivationInProof_2]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (vEqAlgebraicIndependent 𝓛)
      · exact Or.inr hi
      left
      have hiTImpl : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have rEqZero : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (matrixCard 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← hHspec_3.1]
          · rfl
        rw [heq]; exact hzeroImpl i hiTImpl
      have hgen : evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype
          (domainGtForm B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (matrixCard 𝓛 i))) = 0 := by
        rw [mvPolynomialIdentity_73 _ _ _ _ _ _ hAlgebraMapDistinct_26, hgenericImage, rEqZero, mul_zero]
      have h := hGNotMemIdeal F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype W₁ _ hAlgebraicIndependentIdentity_2 hHover hDegreeLeHspanFinrank hHover_3 hgen t' θ' hAlgebraMapIdentity_22
      rw [totalDegreeIdentity_6 _ _ _ _ _ _ hBuImpl, hAlgebraMapGt] at h
      exact (hBuImpl.pow _).mul_right_eq_zero.1 h
    · have hgen : evalDerivation (algebraMap F K' ∘ c'') (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype
          (A₁ (vEqAlgebraicIndependent 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := hAlgebraMapIdentity_180 (vEqAlgebraicIndependent 𝓛 i)
        simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [derivationInProof_2]
      have h := hGNotMemIdeal F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype W₁ _ hAlgebraicIndependentIdentity_2 hHover hDegreeLeHspanFinrank hHover_3 hgen t' θ' hAlgebraMapIdentity_22
      simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hvImpl := Ring.mul_inverse_cancel _ hBuImpl
      simp only [evalDerivation] at hvImpl ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hvImpl, one_mul]
      simp [derivationInProof_2]
  ·
    intro E _ _ z t₀ germInProof_16 h hz hspecInProof_2 hSubmoduleEqTop
    have hPowEqPowLePowRight_18 : 1 ≤ (G^[5] g : ℝ) * heightImpl c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast hLeTransIdentity_5.trans (monotoneGtPow hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases cInProof_5 hGNotMemIdeal a G hG (zeroRe_3 hGNotMemIdeal a G hG hInv diteEqLeftOfEqTrue) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, hHover⟩ ρ c'' t ϑ
        (G^[5] g * heightImpl c₀) K' (x' ∘ vEqAlgebraicIndependent 𝓛) sumSubtypeAddSumSubtype ha hPowIdentity_652 hPowEqPowLePowRight_18 hCLeH hreg hAlgebraicIndependentIdentity_2 hHover_3 hoverImpl E z t₀ germInProof_16 h hz hspecInProof_2
        hSubmoduleEqTop with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have hAlgebraMapEqMulLeMul : G^[7] g * G^[5] g ≤ G^[8] g := mulLeMax_2 hG g (by norm_num) (by norm_num)
      have hPowIdentity_25 : G^[8] g ≤ G^[9] g := monotoneGtPow hG g (by norm_num)
      refine arithmeticOne hR (by rw [h7]; omega) ?_
      rw [h7]
      have hNLeT_2 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast hLeTransIdentity_5.trans (monotoneGtPow hG g (i := 1) (j := 5) (by norm_num))
      have hPowIdentity_962 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast hAlgebraMapEqMulLeMul.trans (hPowIdentity_25.trans h9Impl)
      exact addBound_599 (Nat.cast_nonneg _) hNLeT_2 hPowIdentity_962 carrierInProof_15 (abs_nonneg h)
    · exact Or.inr hR

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
