module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.XMemS
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.FinitePlaceBound
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.Telescope
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DiscrHt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueNonneg
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.MvPolynomialDistinct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GConditionCondition_5
open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem bStrictBound_2 (hG : ValuationCondition G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem bLePow (hG : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (bStrictBound_2 hG _).le

theorem addLeMax (hG : ValuationCondition G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := bStrictBound_2 hG (G^[i] b); omega

theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (bLePow hG t _)

theorem addLeMax_3 (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem powBoundInProof_38 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := hJImpl.2 b
  simp only [Function.iterate_one, jump] at h
  refine le_trans (powBoundInProof_6 hJImpl.1 ?_ le_rfl) h
  have := addLeMax hJImpl.1 99 b
  omega

theorem algOfSize_2 {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial_2 {σ : Type} (m : ℕ) : Bounded m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem monoHp {Φ : ω.DerivDerivationVolumeMinorData o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.GenCardCondition g c U T) : Φ.GenCardCondition g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, boundedDegree h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => AlgebraMapCondition_3.algOfSize h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨AlgebraMapCondition_3.algOfSize h (hΦ.2.2.2.2.2.2 l).1, fun i => AlgebraMapCondition_3.algOfSize h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem quotOfSizeAeval {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : Bounded m p) : QuotOfSize m w (aeval w p) :=
  ⟨p, 1, hp, boundedDegreeMvPolynomial_2 _, by simp, by simp⟩

end GConditionCondition_5

open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm GConditionCondition_5

theorem hderivLiftHcard : GConditionCondition_5 := by
  intro G G' hJImpl hT logHeightInProof_8 hderivLift hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ hEqImpl ι' _ σ e valuationCondition_93 hcard sizedInProof_31 hNO F _ _ z
    hz V
  classical
  have hG : ValuationCondition G := hJImpl.1
  set y := depInProof_14 c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have hCardinalEqCard : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have hrle : r + 1 ≤ g := by omega
  have hCardIdentity_22 : Fintype.card γ ≤ g := by omega
  have hbig : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => powBoundInProof_38 hJImpl hi g
  have hitImpl : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hdefImpl : ∀ m a, m ≤ G' g → AlgOfSize m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (AlgebraMapCondition_3.algOfSize hm ha)
  obtain ⟨S₀, hHbmax_10, hCardIdentity_4⟩ := RootsCountTheory.xMemS hG y hind (G g)
    (hCardinalEqCard.trans (by simpa using bLePow hG 1 g))
  let S : Finset K := S₀.filter fun u => AlgOfSize (G g) y u
  have hSmem : ∀ u, AlgOfSize (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨hCardIdentity_4 u hu, hu⟩
  have hRootsIdentity : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (hHbmax_10.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : FieldCharZeroCharZeroQuotData := AlgebraMapCondition_3.depIndep hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let finiteIndexInProof_68 : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have hAlgOfSizeGt : ∀ l, AlgOfSize g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have hchart : ∀ b, ξ b ≠ 0 → ∀ l, AlgOfSize (G g) y (ξ l / ξ b) := fun b hb l =>
    AlgebraMapCondition_3.algOfSizeDep_2 hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize (G^[2] g) y (s b i) := fun b hb i => by
    simpa using AlgebraMapCondition_3.algOfSizeAeval hT hG hΦ hb (sizedInProof_31 i)
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hT.1.1
  have hLeSupRightIdentity : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (phiInProof_4 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [hitImpl] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, AlgOfSize (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (phiInProof_4 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (AlgebraMapCondition_3.algOfSize (powBoundInProof_6 hG (by norm_num) le_rfl) (hss b hb i)) (hLeSupRightIdentity b hb i₀)).2.1
    rw [hitImpl] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, AlgOfSize g y (c' j) := fun j => AlgebraMapCondition_3.algOfSizeDep hΦ j
  have ofSymmApply : SizeCalculus.DerivationFamCondition G := hT.1.2.2.2.2.2.2.2.1
  have hDerivativeIdentity_2 : g ≤ G g := (bStrictBound_2 hG g).le
  have hValuationEqOne : ∀ u ∈ S, ∀ i, AlgOfSize (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have hPMemS : AlgOfSize (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have finInfLeD : E.FamImpl (G g) fun j => D (E.y j) := by
      refine ⟨hCardinalEqCard.trans hDerivativeIdentity_2, hCardinalEqCard.trans hDerivativeIdentity_2, ?_⟩
      rintro (j | t)
      · show AlgOfSize (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact algOfSize_2 y ((Nat.zero_le g).trans_lt (bStrictBound_2 hG g))
      · exact AlgebraMapCondition_3.algOfSize hDerivativeIdentity_2 ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : AlgOfSize (G (G g)) y (Φ.D i u) := ofSymmApply E (G g) D u finInfLeD hPMemS
    have hinv : AlgOfSize (G (G g)) y u⁻¹ := (phiInProof_4 E (G g) u u hPMemS hPMemS).2.2.2.1
    have h := (phiInProof_4 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => powBoundInProof_6 hG hi le_rfl
  have hFamEmpty : E.FamImpl m₂ c' :=
    ⟨hCardinalEqCard.trans (hm₂ 0 (by norm_num)), hCardIdentity_22.trans (hm₂ 0 (by norm_num)),
      fun j => AlgebraMapCondition_3.algOfSize (hm₂ 0 (by norm_num)) (hc' j)⟩
  have hFamEqBy_10 : ∀ b, ξ b ≠ 0 → ∀ i₀, E.FamImpl m₂ (finiteIndexInProof_68 b i₀) := by
    intro b hb i₀
    refine ⟨hCardinalEqCard.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (powBoundInProof_6 hG (by norm_num) le_rfl)
      have hPowBound_78 : g ≤ G^[4] g := bLePow hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (addLeMax_3 hG hRootsIdentity (hnle.trans hPowBound_78)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (addLeMax_3 hG (hrle.trans hPowBound_78) (hcard.trans hPowBound_78)).1
      have h6Impl : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (addLeMax_3 hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact AlgebraMapCondition_3.algOfSize (hm₂ 1 (by norm_num)) (hchart b hb l)
      · exact AlgebraMapCondition_3.algOfSize (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact AlgebraMapCondition_3.algOfSize (hm₂ 3 (by norm_num)) (hValuationEqOne p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, finiteIndexInProof_68 b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O hOneBound_27 hyO
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => hOneBound_27 _ (hgen a)
    have hSMemO : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 hSMemO).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have hlti : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (hyO (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ hEqImpl ι' σ sizedInProof_31 hNO O b hk hb
      (fun l => hyO (Sum.inl l)) hlti
    exact hnot (hyO (Sum.inr (Sum.inr (⟨u, hSmem u hu⟩, i))))
  have diteEqLeftOfEqTrue : NumberFieldQuotOfSizeCondition G := hT.2.2.2.2.2.1
  obtain ⟨ν, onePoint_30, hν, hCand_3⟩ := ProdLeProdOfSubsetOfOneLePosLogOneTheory.finitePlaceBound_2 hG diteEqLeftOfEqTrue (G m₂) c' z
    (fun j => (hdefImpl g _ (by simpa using hbig 0 (by norm_num)) (hc' j)).1)
    (fun bp hbpImpl hNeInProof => (hdefImpl _ _ (show G (G (G^[6] g)) ≤ G' g by rw [hitImpl, hitImpl]; exact hbig 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => AlgebraMapCondition_3.algOfSize
        ((hm₂ 0 (by norm_num)).trans (bStrictBound_2 hG _).le) (hc' l))
        (quotOfSizeAeval c' hbpImpl))).2 hNeInProof)
  let B : Type := Option {β : K × Fin Φ.n // AlgOfSize g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let mvPolynomialCodRestrict : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have hMonomialIdentity : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (mvPolynomialCodRestrict β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (mvPolynomialCodRestrict β) := by
    intro v
    let filterInProof : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have hmemP : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ filterInProof := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have hzeroImpl : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, PairForm.PosMatrixSubData.valueEqZero_2, map_zero]
    by_cases hP : ∃ p ∈ filterInProof, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, hIsMaximalIdentity⟩ := Finset.exists_max_image filterInProof (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have hqS := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, AlgebraMapCondition_3.algOfSize (bLePow hG 7 (G g)) (Finset.mem_filter.1 hqS).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (hIsMaximalIdentity p hp)), fun u hu i => ?_⟩
      by_cases hDi : Φ.D i u = 0
      · rw [hzeroImpl u i hDi]; exact (zero_le_one.trans hp1).trans (hIsMaximalIdentity p hp)
      · exact hIsMaximalIdentity (u, i) (hmemP u hu i hDi)
    · push_neg at hP
      refine ⟨none, by simp [mvPolynomialCodRestrict], fun u hu i => ?_⟩
      have h1 : v (mvPolynomialCodRestrict none) = 1 := by simp [mvPolynomialCodRestrict]
      rw [h1]
      by_cases hDi : Φ.D i u = 0
      · rw [hzeroImpl u i hDi]; exact zero_le_one
      · exact (hP (u, i) (hmemP u hu i hDi)).le
  choose pick hbmaxInProof_4 hbmaxInProof_6 using hMonomialIdentity
  have hkeyImpl : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (mvPolynomialCodRestrict (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (mvPolynomialCodRestrict (pick v)))) := by
    intro v
    set μ := v (mvPolynomialCodRestrict (pick v)) with finrankExp_4
    have hμ1 : 1 ≤ μ := hbmaxInProof_4 v
    have hZeroLeIdentity_5 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (bStrictBound_2 hG m₂)
    have hLogIdentity_23 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have hLogBound_73 : 0 ≤ Real.log (ν v) := Real.log_nonneg (onePoint_30 v)
    have hLogLeS_2 : 0 ≤ Real.log (G m₂) := Real.log_nonneg hZeroLeIdentity_5
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have honeImpl : z.val (ξ o) = 1 := by rw [Φ.mvPolynomialInProof_35.2.1]; exact PairForm.PosMatrixSubData.valuationEqOne z
    have hb0Impl : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [honeImpl, h, map_zero, map_one] at this
      linarith
    have hValueNeZero_22 : ξ b ≠ 0 := fun h => hb0Impl (by rw [h]; exact PairForm.PosMatrixSubData.valueEqZero_2 z)
    have hg' : g ≤ G' g := by simpa using hbig 0 (by norm_num)
    have hHgIdentity_5 : ξ b ∈ z.A := (hdefImpl g _ hg' (hAlgOfSizeGt b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (hdefImpl _ _ (hbig 2 (by norm_num)) (hss b hValueNeZero_22 i)).1
    have hENNRealIdentity : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have hvalImpl : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [CorollariesLogCotangentCondition_16.aevalEqPow_9 σ (valuationCondition_93 i) hValueNeZero_22]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [PairForm.PosMatrixSubData.algebraMapInProof_2 z (hsA i) (pow_mem hHgIdentity_5 e), PairForm.PosMatrixSubData.valuationEqUnder z hHgIdentity_5, map_mul, map_pow]
    have hMPos : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos hb0Impl) e
    have htermImpl : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [hENNRealIdentity, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg hMPos.le]; exact iSup_congr hvalImpl]
      rw [div_mul_cancel_right₀ hMPos.ne']
    rw [htermImpl]
    by_cases hNeInProof : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at hNeInProof
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [hNeInProof, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := hNeInProof
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, hExistsMaxImageUniv_2⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := hExistsMaxImageUniv_2 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact PairForm.PosMatrixSubData.valueEqZero_2 z)
    have hSeq : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => hExistsMaxImageUniv_2 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (hdefImpl _ _ (hbig 3 (by norm_num)) (hLeSupRightIdentity b hValueNeZero_22 i₀)).1
    have hAevalIdentity_36 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (PairForm.PosMatrixSubData.eqOrNeInvZeroEq z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (finiteIndexInProof_68 b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have hlAImpl : ξ l / ξ b ∈ z.A := (hdefImpl _ _ (hbig 1 (by norm_num)) (by simpa using hchart b hValueNeZero_22 l)).1
        have h := PairForm.PosMatrixSubData.algebraMapInProof_2 z hlAImpl hHgIdentity_5
        rw [div_mul_cancel₀ _ hValueNeZero_22] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos hb0Impl, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, PairForm.PosMatrixSubData.algebraMapInProof_2 z (hsA i) hfA, hAevalIdentity_36, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact hExistsMaxImageUniv_2 i (Finset.mem_univ _)
      · exact hbmaxInProof_6 v p.1.1 p.1.2 p.2
    have hMaxBound_2 : TendstoHeightPushCondition (G m₂) E.y z := fun a ha => hz a (AlgebraMapCondition_3.algOfSize (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact hbig 7 (by norm_num)) ha)
    have hHbmax_5 := logHeightInProof_8 E m₂ γ _ c' (finiteIndexInProof_68 b i₀) (s b i₀)⁻¹ hFamEmpty (hFamEqBy_10 b hValueNeZero_22 i₀)
      (AlgebraMapCondition_3.algOfSize (powBoundInProof_6 hG (by norm_num) le_rfl) (hLeSupRightIdentity b hValueNeZero_22 i₀))
      (hint b hValueNeZero_22 i₀ hsK) F z hMaxBound_2 v μ (ν v) hμ1 (onePoint_30 v) hylt (fun a ha haAImpl => hν v a ha haAImpl)
    have hfacInProof : 0 < v (z.val (s b i₀)⁻¹) := by rw [hAevalIdentity_36]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [hSeq, hAevalIdentity_36, map_inv₀]
    rw [hinv]
    have hMinpolyIdentity_3 : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log hfacInProof hHbmax_5.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [onePoint_30 v]))) hMinpolyIdentity_3.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [onePoint_30 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log hfacInProof (hHbmax_5.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [onePoint_30 v])) hMinpolyIdentity_3.ne', Real.log_pow]
  have hΦ₁ : Φ.GenCardCondition g₁ c U T := monoHp (bLePow hG 8 g) hΦ
  have hHbmax_7 : TendstoHeightPushCondition (G g₁) y z := fun a ha => hz a (AlgebraMapCondition_3.algOfSize (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact hbig 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := hderivLift g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z hHbmax_7 a b'
  have hInfinitePlaceMult_5 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (mvPolynomialCodRestrict (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (mvPolynomialCodRestrict (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      infinitePlaceMult (B := B) mvPolynomialCodRestrict (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold infinitePlaceMult
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', mvPolynomialCodRestrict, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have hLogIdentity_286 : Real.log (w.1 (mvPolynomialCodRestrict (pick w.1))) = Real.log (w (mvPolynomialCodRestrict (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have hIsNonarchimedeanEqFinitePlace : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have hInrMembership : placeFinrank e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (mvPolynomialCodRestrict (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (mvPolynomialCodRestrict (pick w.1)))) := by
    unfold placeFinrank
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hkeyImpl v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (hkeyImpl w.1).2 (hIsNonarchimedeanEqFinitePlace w))
  have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (mvPolynomialCodRestrict (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (mvPolynomialCodRestrict (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (mvPolynomialCodRestrict (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (mvPolynomialCodRestrict (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := hCand_3 V
  have hHc : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [hitImpl]; exact hbig 7 (by norm_num)
  have hPowIdentity_571 : G m₂ = G^[7] g := hitImpl 6
  have hCardEqBy_176 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have h8Impl : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (addLeMax_3 hG hPowIdentity_571.le (hCardIdentity_22.trans (bLePow hG 7 g))).1
    have := Monotone.iterate hG.1 3 h8Impl
    rwa [← Function.iterate_add_apply] at this
  have n2Impl : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (addLeMax_3 hG hPowIdentity_571.le ((bStrictBound_2 hG g).trans_le (powBoundInProof_6 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have toNNRealSubmodule : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have hPowEqAdd_2 : G g₁ = G^[9] g := hitImpl 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (addLeMax_3 hG (hPowIdentity_571.le.trans (powBoundInProof_6 hG (by norm_num) le_rfl)) hPowEqAdd_2.le).2
    have := (addLeMax_3 hG (hp.trans (powBoundInProof_6 hG (by norm_num) le_rfl)) hCardEqBy_176).1
    exact this.trans (hbig 12 (by norm_num))
  have powBoundInProof_3 : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (powBoundInProof_6 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => powBoundInProof_6 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (bLePow hG i b)
    have monicInProof_33 : G m₂ ≤ G^[7] b := hPowIdentity_571.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (addLeMax_3 hG (hdb 7) monicInProof_33).2
    have x2Impl : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (addLeMax_3 hG (hCardEqBy_176.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (addLeMax_3 hG (gb 8) (hdb 8)).1
    have hPowEqLeTrans_13 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have powBoundInProof_2 : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (addLeMax_3 hG (up monicInProof_33 (by norm_num)) hPowEqLeTrans_13).2
    have hUnionIdentity_3 := (addLeMax_3 hG (up x1 (by norm_num)) x2Impl).1
    have hSubNeSubNeZero_4 := (addLeMax_3 hG hUnionIdentity_3 (up powBoundInProof_2 (by norm_num))).1
    exact hSubNeSubNeZero_4.trans (powBoundInProof_38 hJImpl (by norm_num) b)
  unfold LogForms.logHeightFinrank_6 at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := LogForms.oneLeLog_2 F
  have hLogHeightEqLogHeightNonneg : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have hValueNonnegIdentity_18 : 0 ≤ ω.heightOneSpectrumValuation_2 fun l => z.val (ξ l) := LogForms.valueNonneg_45 ω _
  have hHcNonneg : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hNV : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hCastNonnegIdentity_23 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have hLogEqLogLeSubOneOfPos_9 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (bStrictBound_2 hG m₂))).trans (by linarith)
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hC0Impl : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have hMulEqLeSqrtOfSqLe := hInfinitePlaceMult_5.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left hLogEqLogLeSubOneOfPos_9 hd0Impl).trans (le_mul_of_one_le_right (mul_nonneg hd0Impl hCastNonnegIdentity_23) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (mvPolynomialCodRestrict (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (mvPolynomialCodRestrict (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.heightOneSpectrumValuation_2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCastNonnegIdentity_23
  have addBound : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast powBoundInProof_3) (by linarith)
  have zMod_4 : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ hLogHeightEqLogHeightNonneg
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast n2Impl
  have hboundaryEq : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.heightOneSpectrumValuation_2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.heightOneSpectrumValuation_2 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast toNNRealSubmodule) (by linarith)
  have hideal : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) hNV
  have baseInProof_2 : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg hC0Impl hd0Impl) hL
  have baseInProof_4 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.heightOneSpectrumValuation_2 fun l => z.val (ξ l)) := mul_nonneg hC0Impl hValueNonnegIdentity_18
  push_cast at addBound hboundaryEq
  rw [hHc] at hν'
  rw [hA, hB, hmult] at hInrMembership
  linarith [hInrMembership, hν', r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2, baseInProof_4]

end Corollaries.LogCotangent
