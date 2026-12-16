import P.ArithmeticMiyaokaYau.ResidueFieldModels.NG2
import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem mulEqMaximalIdeal (hDi : UnitIsUnitPosEuclideanDomainData) (hDe : AlgebraicNumbersGenusCondition) : PerfectFieldOrderCondition fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), ChartMvPolynomialChartAtSourceData O d B θ → LinearIndependentCondition_5 O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, BijectiveOfRealCondition O d B θ w (G w)) ∧ BijectiveOfRealCondition O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ logHeightInProof_9 O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have b0Impl : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      BijectiveOfRealCondition O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := iffLinearIndependentSubmodule hDi hDe F K logHeightInProof_9 O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, gamSubmodule_2.powMembership_14 O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f b0Impl using b0Impl
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, CoeffEvalCondition d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 addBound =>
    h.polynomialIdentity_2 h3 addBound fun i l => ((b0Impl _ (by omega)).1.imLmEqReLm (b0Impl _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (b0Impl _ (by omega)).1.idealMemAdjoin (b0Impl _ (by omega)).2 ih
  obtain ⟨γ, gcdInProof_2, gcdInProof_3⟩ := h.maximalIdealMembership (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := gamSubmodule_2.sumGt_17 O d B θ (b0Impl 32 (by omega)).1 γ gcdInProof_2
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (b0Impl w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).intermediateFieldAlgebraicNumbers _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ arithmeticEqMvPolynomial O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨b1Impl, b2Impl⟩ := b0Impl 7 (by omega)
  obtain ⟨b3Impl, b4Impl⟩ := b0Impl 17 (by omega)
  obtain ⟨y, y1Impl, y2⟩ := c1.imLmEqReLm (fun j => algebraMapEqSum (b0Impl 32 (by omega)).2 (γ j))
    (((b1Impl.idealMemAdjoin i).pderivDivisibility (b1Impl.idealMemAdjoin i')).mul (b3Impl.idealMemAdjoin l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [b2Impl, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, b4Impl, u, elimEqCard, δ]
      field_simp
      ring
  refine ⟨y, y1Impl, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact gcdInProof_3 y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue AlgebraicClosureCarrier ℝ} (hvImpl : IsNonarchimedean v) {ι : Type} [Fintype ι]
include hvImpl

theorem cardAbsSumLeSumAbs (a : ι → AlgebraicClosureCarrier) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (hvImpl a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem detLeCard_5 [DecidableEq ι] (γ : Matrix ι ι AlgebraicClosureCarrier) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine cardAbsSumLeSumAbs hvImpl _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem iffFinitePlaceValuationSubring (hDi : UnitIsUnitPosEuclideanDomainData) (hDe : AlgebraicNumbersGenusCondition) (hAlgebraMapMemO : SubmoduleSpanCondition_13) (factInProof_2 : ValuationSubringAbsoluteValue) :
    FrameDerivationCondition_4 fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue AlgebraicClosureCarrier ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ a, a ∈ O ↔ l a ≤ 1) → PluricanonicalDegree.HermiteCondition v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      ChartMvPolynomialChartAtSourceData O d B θ → LinearIndependentCondition_5 O d B θ μ → DimValuationSubringCondition (genusImpl AlgebraicClosureCarrier K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO hvImpl q0 q1Impl hq hA hN a U ha
  have hR := hAlgebraMapMemO F K₀ logHeightInProof_9 K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := mulEqMaximalIdeal hDi hDe F K₀ logHeightInProof_9 O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have elimInrSubfield : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hvImpl.finitePlaceLeOne a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (hvImpl.valuationIffComap _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((elimInrSubfield b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have smImpl : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, AlgebraMapIntermediateFieldCondition V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → AlgebraicClosureCarrier, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | CoeffEvalCondition d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      gamSubmodule_2.submoduleIdentity_97] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := factInProof_2 F K₀ logHeightInProof_9 K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v elimInrSubfield (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y y1Impl y2 using hw
  choose x x1 x2Impl using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' powBoundInProof_2 powBoundInProof_8 using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z z1Impl z2Impl using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.idealMemAdjoin j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K, hV, elimInrSubfield]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (gamSubmodule_2.powMembership_14 O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have hRLeY := fun α β ζ => congrArg (algebraMap K₀ K) (y1Impl α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, smImpl] at hRLeY
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (genusImpl AlgebraicClosureCarrier K) 32)))), ← Finset.smul_sum, ← hRLeY]
    rw [pderivDivisibility, x1, powBoundInProof_2, z1Impl, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have q2Impl : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log q2Impl]
    refine inv_mul_le_one_of_le₀ ((detLeCard_5 hvImpl.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine cardAbsSumLeSumAbs hvImpl.1 _ (by positivity) fun α => cardAbsSumLeSumAbs hvImpl.1 _ (by positivity) fun β =>
        cardAbsSumLeSumAbs hvImpl.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (x2Impl i α) (v.nonneg _) (powBoundInProof_8 i β)) (v.nonneg _)
        (z2Impl i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one q2Impl.le ((hvImpl.valuationLtOne_8 q).2 q1Impl).le hm

end Arithmetic.Parshin.SlopeInequality
