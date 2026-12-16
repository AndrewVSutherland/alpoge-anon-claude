import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurveCondition
import P.PointedCurveHeights.FamilyHeightBounds.TwoPosTransLeMap

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open Polynomial IntermediateField KaehlerDifferential NumberField Height MilnorWood Module
open SmoothCurve.FamilyHeightBounds SmoothCurve.FamilyHeightBounds.IsAlgClosedCharZeroCondition

private theorem ContinuousOnClosedBallCondition.move {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {m M N : ℕ} {s t T d : K}
    (h : ContinuousOnClosedBallCondition σ m M N s t) (hd : d ≠ 0) (mvPolynomialInProof_20 : D F K t = d • D F K T) : ContinuousOnClosedBallCondition σ m M N (s * d ^ m) T := by
  classical
  obtain ⟨Z, hZImpl, hs, hχ⟩ := h
  refine ⟨Z.image fun z => (z.1, z.2 * d), Finset.card_image_le.trans hZImpl, fun w hw => ?_, fun χ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨by rw [(hs z hz).1, mvPolynomialInProof_20, smul_smul], mul_ne_zero (hs z hz).2.1 hd, (hs z hz).2.2⟩
  · obtain ⟨z, hz, le⟩ := hχ χ
    refine ⟨_, Finset.mem_image_of_mem _ hz, le_of_eq_of_le ?_ le⟩
    have := (hs z hz).2.1
    congr 2
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

private theorem rangeLogHeight (b : NodalFamilyLemmas.PowersChainRestrictData) {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} {x : C.Point}
    {n m M N κ : ℕ} (hκ : 0 < κ) (line : ∀ (σ : F →+* ℂ) (T s : C.field) (n e : ℕ) (β : Fin n → F) (p : F[X]) (R : ℝ),
      Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
      s * (∏ j, (1 - algebraMap F _ (β j) * T)) ^ e = aeval T p → ContinuousOnClosedBallCondition σ m M N s T → ‖σ (p.coeff 0)‖ ≤ κ * R ^ m)
    {y : Fin n → C.X} {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing x.valuationLtOne_4) (hy : ∀ l, VanishesAt (y l) (U - algebraMap F _ (α l))) :
    FieldInfinitePlaceCondition_2 x (Set.range y) m M N (m * diffHeight α + finrank ℚ F * Real.log κ) := by
  obtain ⟨e, he, hvImpl, hp, -, ht⟩ := localRingIff b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.valuationLtOne_4).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.valuationLtOne_4).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have locInProof_64 := valuationLtOne_20 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := intermediateFieldEqTop hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at locInProof_64 hT hg hβ
  have addMembership := (ValuationSubring.valuation_le_one_iff _ _).1 locInProof_64.le
  obtain ⟨inj, -⟩ := (b.arithmeticSmoothCurve_2 F C m).2 T hT
  have lt := (hvImpl _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ := valueNeZero_24 hg hW addMembership ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := (par T).1 ((hvImpl _ _).2 locInProof_64)
    exact valuationLtOne_86 hg hW hm inj.1 lt ((he _ _).2 hc) polynomialEqMvPolynomial mvPolynomialInProof_20 (by simpa using hε)
  have eq (s : C.field) : s • power F m (D F _ t) = (s * d ^ m) • power F m (D F _ T) := by
    rw [mvPolynomialInProof_20, smoothCurveIdentity, mul_smul]
  have key {s a} (h : WittVectorMvPolynomialCondition x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, epImpl⟩ := evalIdentity_21 (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW maxInProof_2 => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuationLtOne_24 (aevalMemAdjoin hW maxInProof_2 _) (valuationLtOne_24 maxInProof_2 ((hvImpl _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := derivationEqAlgebraMap hg hW maxInProof_2
          (by rwa [show ((e z).1 : Set C.field) = localRing z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans polynomialEqMvPolynomial) ▸ hc)
    exact ⟨p, N, epImpl, coeffEqRange_2 hW locInProof_64 epImpl (valuationLtOne_87 hW ((hvImpl _ _).1 h.2.1) hε m)⟩
  have d0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := (par T).1 ((hvImpl _ _).2 locInProof_64)
    exact valuationLtOne_86 hg hW hm inj.1 lt ((he _ _).2 hc) polynomialEqMvPolynomial mvPolynomialInProof_20 (by simp)
  have padicAlgCl_21 : (κ : F) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have realInProof_50 : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have hInfinitePlaceEqNormEmbeddingEq (v : InfinitePlace F) : v κ = κ := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  have main := (infinitePlaceLeLogHeight (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2)) (a := fun v => a v / κ) (m := m)
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨div_ne_zero (hs v).1.2.2 padicAlgCl_21, powBoundInProof_436 hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, powBoundInProof_436 hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · have h2 : ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) =
        ∑ v : InfinitePlace F, v.mult * Real.log (v (a v / κ)) + finrank ℚ F * Real.log κ := by
      rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_div₀, hInfinitePlaceEqNormEmbeddingEq, Real.log_div (InfinitePlace.pos_iff.2 (hs v).1.2.2).ne' realInProof_50.ne']
      ring
    rw [h2, add_right_comm]
    exact add_le_add_left main _
  · obtain ⟨p, N', epImpl, e0⟩ := key (hs v).1
    have := line v.embedding T _ n N' _ p R hT hg hR (fun l => (v.norm_embedding_eq _).trans_le (le l))
      (by rw [← epImpl]; simp [den, map_prod]) (((hs v).2 _ v.mk_embedding).move d0 mvPolynomialInProof_20)
    rw [v.norm_embedding_eq, e0] at this
    change v (a v / κ * ε ^ m) ≤ _
    rwa [div_mul_eq_mul_div, map_div₀, hInfinitePlaceEqNormEmbeddingEq, div_le_iff₀' realInProof_50]
  · obtain ⟨p, N, epImpl, e0⟩ := key (hs' v).1
    rw [← e0]
    exact idealBound_6 hT hg v.add_le hR le epImpl inj.1 (by rw [← eq]; exact (hs' v).2)

theorem lineTwoPosMap : DualDualConditionExpansionData → PolynomialTranscendentalCondition_2 → ArithmeticSmoothCurveCondition_55 := by
  intro hK line n hn m M N hm
  have b := hK.toPowersChainRestrictData
  obtain ⟨c, hc1, hc⟩ := line m M N
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨Real.log (⌈c⌉₊ : ℕ), fun F E _ _ _ _ _ P σ h g hh => ?_⟩
  obtain ⟨u, f, hf⟩ := ((b.topFilter F).1 P).1.1 g
  obtain ⟨U, α, e, inj, hU, hx, hy⟩ := algebraicClosureEqProd b σ hf
  have le := hh.1 E u f n α hf e
  intro t s a s' a' h1 h2 h3 h4
  rw [σ.divisor] at h2 h3
  refine (rangeLogHeight b (κ := ⌈c⌉₊) (Nat.ceil_pos.2 (by linarith)) (fun ρ T s n e β p R k1Impl k2Impl k3 k4 k5 k6 =>
    (hc E _ (b.words' E σ.C).1 ρ T s n e β p R k1Impl k2Impl k3 k4 k5 k6).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
    (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
  have := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)
  linarith

end Arithmetic.SmoothCurve.lamInProof
