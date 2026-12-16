module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Dual

open NumberField Neron
open scoped NNReal ENNReal

namespace ArithmeticAbelianHeightsCondition_27

private lemma yMemO_7 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma dNeAlgebraMap_4 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section SubgroupCoreConditionCondition
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma unfoldNegSmulEq (φ : F) (x : Fin g → F) : natDegreeIdentity L (-φ) x = -natDegreeIdentity L φ x := neg_smul _ _

private lemma mulIdentity_68 (c φ : F) (x : Fin g → F) : natDegreeIdentity L (c * φ) x = c • natDegreeIdentity L φ x := mul_smul _ _ _

end SubgroupCoreConditionCondition

private lemma sumIdentity_765 (hFLeM_2 : CharZeroAlgebraMapCondition) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : natDegreeIdentity L φ x = ∑ j, natDegreeIdentity L (c j) (f j)) :
    natDegreeIdentity L' (ψ φ) (ψ ∘ x) = ∑ j, natDegreeIdentity L' (ψ (c j)) (ψ ∘ f j) := by
  have := (hFLeM_2 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, unfoldNegSmulEq, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, unfoldNegSmulEq, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma sumIdentityEq_3 (hFLeM_2 : CharZeroAlgebraMapCondition) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : natDegreeIdentity L φ x = natDegreeIdentity L φ' x') : natDegreeIdentity L' (ψ φ) (ψ ∘ x) = natDegreeIdentity L' (ψ φ') (ψ ∘ x') := by
  have := sumIdentity_765 hFLeM_2 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma toAlgebraIsAlgebraic (hFLeM_2 : CharZeroAlgebraMapCondition) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, BijectiveOfRealCondition L T) {φ φ' : F}
    {x x' : Fin g → F} (e : natDegreeIdentity L' (ψ φ) (ψ ∘ x) = natDegreeIdentity L' (ψ φ') (ψ ∘ x')) : natDegreeIdentity L φ x = natDegreeIdentity L φ' x' := by
  have := (hFLeM_2 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, unfoldNegSmulEq, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, unfoldNegSmulEq] at this
  exact add_neg_eq_zero.1 this

private lemma letIInProof_41 {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L AlgebraicClosureCarrier := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma formNeZero (distCone : CharZeroMatrixCondition) {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : BijectiveOfRealCondition AlgebraicClosureCarrier x) (hφ : φ ≠ 0) : natDegreeIdentity AlgebraicClosureCarrier φ x ≠ 0 := by
  have h1 : natDegreeIdentity AlgebraicClosureCarrier 1 x ≠ 0 := ((distCone AlgebraicClosureCarrier F g x).2.1).1 hx.1
  have e : natDegreeIdentity AlgebraicClosureCarrier φ x = φ • natDegreeIdentity AlgebraicClosureCarrier 1 x := by
    rw [← mulIdentity_68, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma algebraMapIdentity_504 {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra AlgebraicClosureCarrier E]
    {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* E} (h : IsCompositumAlgebraMapCondition a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap AlgebraicClosureCarrier E (a k) :=
  RingHom.congr_fun h.1 k

private lemma regularInProof_4 (hSLImpl : NumberFieldCondition_8) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* AlgebraicClosureCarrier) (m : TopFormModel L K g)
    (h : ∀ σ : AlgebraicClosureCarrier →+* ℂ, 0 < m.eNNReal (σ.comp a) ∧ m.eNNReal (σ.comp a) < ⊤) : m.Regular := by
  intro s
  obtain ⟨σ, rfl⟩ := (hSLImpl L a).2.2.1 s
  exact h σ

private lemma flatLeCard (hCoeffMemL : TopFormModelCoordCondition) (hAB : RelIndexCondition_2) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra AlgebraicClosureCarrier E] {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* E} (hψ : IsCompositumAlgebraMapCondition a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : BijectiveOfRealCondition AlgebraicClosureCarrier x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : TopFormModel L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ BijectiveOfRealCondition L x' ∧
      m.natDegreeIdentity = natDegreeIdentity L φ' x' ∧ ∀ σ : AlgebraicClosureCarrier →+* ℂ, m.eNNReal (σ.comp a) = topFormModelCoeff σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : BijectiveOfRealCondition L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, hcoImpl⟩ := ((hCoeffMemL L K g).2 φ' x' hxL hφ').1
  have hcoord : (fun j => (m.coord j : K)) = x' := funext hcoImpl
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [TopFormModel.natDegreeIdentity, natDegreeIdentity, hc, hcoImpl]
  · rw [hB.2 hxL hφ' σ, ← ((hCoeffMemL L K g).1 m).2 (σ.comp a), hc, hcoord]

private lemma coeffGtCoord_3 (hCoeffMemL : TopFormModelCoordCondition) (hAB : RelIndexCondition_2) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra AlgebraicClosureCarrier E] {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* E} (hψ : IsCompositumAlgebraMapCondition a ψ) {g : ℕ}
    (m : TopFormModel L K g) (hm : m.Regular) : RelIndexCondition (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : BijectiveOfRealCondition L (fun j => (m.coord j : K)) := ((hCoeffMemL L K g).1 m).1
  have hNeInProof : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 hNeInProof, fun σ => ?_⟩
  rw [hB.2 hb hNeInProof σ, ((hCoeffMemL L K g).1 m).2]
  exact hm _

private lemma dNeAlgebraMap_2 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma dNeAlgebraMap {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma xMemO_5 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma coeffGtCoord_2 (hFLeM_2 : CharZeroAlgebraMapCondition) (hIntegrableGtMul : MatrixSiegelCondition_95) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : SiegelImpl τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hcone : RingHomKerCondition L i τ M F ρ) {E : Type} [Field E]
    [Algebra AlgebraicClosureCarrier E] {a : L →+* AlgebraicClosureCarrier} {ψ : intermediateFieldInProof_4 hM ρ →+* E} (hclImpl : IsCompositumAlgebraMapCondition a ψ)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g)
    (hspanImpl : ∀ b, ∃ (n : ℕ) (A : Fin n → intermediateFieldInProof_4 hM ρ) (I : Fin n → Fin g → CharZeroDerivationRankGermData g M),
      (∀ j, A j ∈ coordBlowupChartRing hM ρ b) ∧
        m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) = ∑ j, A j • exteriorPowerMulti_2 hM ρ b (I j)) :
    ValuationSubringRegularOnCondition (ψ (m.coeff : intermediateFieldInProof_4 hM ρ)) (ψ ∘ fun j => (m.coord j : intermediateFieldInProof_4 hM ρ)) := by
  classical
  choose n A I hA hform using hspanImpl
  have hO : ∀ b (d : 𝓞 L), algebraMap L (intermediateFieldInProof_4 hM ρ) (algebraMap (𝓞 L) L d) ∈
      subringInProof_118 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ subringInProof_118 hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine dNeAlgebraMap _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := dNeAlgebraMap_2 hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, hMaxBound_2⟩ := dNeAlgebraMap_4 (fun p : Σ b, Fin (n b) => subringInProof_118 hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (expInProof_10 hM ρ c / expInProof_10 hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (yMemO_7 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := hIntegrableGtMul g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : subringInProof_118 hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => xMemO_5 _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (hMaxBound_2 ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (expInProof_10 hM ρ (I b j k) / expInProof_10 hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : natDegreeIdentity L (algebraMap L (intermediateFieldInProof_4 hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : intermediateFieldInProof_4 hM ρ)) (fun j => (m.coord j : intermediateFieldInProof_4 hM ρ)) =
        ∑ j, natDegreeIdentity L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => expInProof_10 hM ρ (I b j k) / expInProof_10 hM ρ b := by
      have e : natDegreeIdentity L (m.coeff : intermediateFieldInProof_4 hM ρ) (fun j => (m.coord j : intermediateFieldInProof_4 hM ρ)) =
          m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) := by
        rfl
      rw [mulIdentity_68, e, hform b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulIdentity_68]; rfl
    have e₁ := sumIdentity_765 hFLeM_2 a ψ hclImpl.1 _ _ _ _ e₀
    rw [map_mul, algebraMapIdentity_504 hclImpl] at e₁
    exact e₁

end ArithmeticAbelianHeightsCondition_27

open ArithmeticAbelianHeightsCondition_27 in
public theorem unfoldUsin : ValuationConditionCondition_51 := by
  intro distCone hFLeM_2 hCoeffMemL hAB hSLImpl hAddOrderOfEqN primeCondition_23 injectiveAlgebraMap_25 hSA hCS hIntegrableGtMul
  unfold MatrixSiegelCondition_72 at primeCondition_23
  unfold MatrixSiegelCondition_71 at injectiveAlgebraMap_25
  unfold MatrixSiegelCondition_116 at hSA
  unfold MatrixSiegelCondition_58 at hCS
  choose M₁ hM₁ primeCondition_23 using primeCondition_23
  choose M₂ hM₂ injectiveAlgebraMap_25 using injectiveAlgebraMap_25
  choose M₃ hComputable hSA using hSA
  choose M₄ hComputable_2 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (hComputable g)) (hComputable_2 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : SiegelImpl τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have rationalInProof_4 : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, matrixInProof_953, hy₀, isPrimitiveRoot_16, inrFinsuppMembership_3, hCoord_13, rationalInProof_6, -, -⟩ :=
    hAddOrderOfEqN g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := primeCondition_23 g M hM d₁ τ hS L₀ _ y₀ hy₀ isPrimitiveRoot_16 inrFinsuppMembership_3 F₀ ρ₀ hCoord_13
  obtain ⟨φ₀, x₀, hspecInProof_2, hCoord_5⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), RelIndexCondition φ₀ x₀ ∧ ValuationSubringRegularOnCondition φ₀ x₀ :=
    ⟨_, _, coeffGtCoord_3 hCoeffMemL hAB rationalInProof_6 m₀ hm₀,
      coeffGtCoord_2 hFLeM_2 hIntegrableGtMul hM hS hCoord_13 rationalInProof_6 m₀ (hCS g M hM rationalInProof_4 τ hS L₀ _ y₀ hy₀ F₀ ρ₀ hCoord_13 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, hspecInProof_2, hCoord_5, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, hLogHeightIdentity_5, hCoord_4, hIsClosedEqIsClosedOfMemIrreducible, hS₁, -⟩ :=
      hAddOrderOfEqN g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, charZeroSubEqZero⟩ :=
      flatLeCard hCoeffMemL hAB hIsClosedEqIsClosedOfMemIrreducible hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨hHm_9, x₀', m', hHm_3, hValueNeZero_42, -, hm', hDistEqBy_6⟩ :=
      flatLeCard hCoeffMemL hAB hIsClosedEqIsClosedOfMemIrreducible hspecInProof_2.1 hspecInProof_2.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.Regular := regularInProof_4 hSLImpl a₁ m fun σ => by rw [charZeroSubEqZero]; exact hreg.2.2 σ
    have r' : m'.Regular := regularInProof_4 hSLImpl a₁ m' fun σ => by rw [hDistEqBy_6]; exact hspecInProof_2.2.2 σ
    obtain ⟨k, -, hk⟩ := injectiveAlgebraMap_25 g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ hLogHeightIdentity_5 F₁ ρ₁ hCoord_4 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← mulIdentity_68] at hk
    have := sumIdentityEq_3 hFLeM_2 a₁ ψ₁ hIsClosedEqIsClosedOfMemIrreducible.1 hk
    rwa [hφ', hx', map_mul, hValueNeZero_42, algebraMapIdentity_504 hIsClosedEqIsClosedOfMemIrreducible, hHm_3] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply formNeZero distCone hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have evalEqNatDegree : ∀ σ : AlgebraicClosureCarrier →+* ℂ, topFormModelCoeff σ (algebraMap AlgebraicClosureCarrier E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * topFormModelCoeff σ φ₀ x₀ :=
      fun σ => ((hCoeffMemL AlgebraicClosureCarrier E g).2 _ _ hspecInProof_2.1 hspecInProof_2.2.1).2 σ c hc
    have hc0 : algebraMap AlgebraicClosureCarrier E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) hspecInProof_2.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, hLogHeightIdentity_5, hCoord_4, hIsClosedEqIsClosedOfMemIrreducible, hS₁, -⟩ :=
      hAddOrderOfEqN g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap AlgebraicClosureCarrier E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', hEvalNeAevalEqEval, hm, charZeroSubEqZero⟩ :=
      flatLeCard hCoeffMemL hAB hIsClosedEqIsClosedOfMemIrreducible hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, hValueNeZero_42, -, hm', hDistEqBy_6⟩ :=
      flatLeCard hCoeffMemL hAB hIsClosedEqIsClosedOfMemIrreducible hspecInProof_2.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.Regular := regularInProof_4 hSLImpl a₁ m' fun σ' => by
      rw [hDistEqBy_6, evalEqNatDegree]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (hspecInProof_2.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hspecInProof_2.2.2 σ').2⟩
    have hValuationIff : m.SubringGenCondition_3 m' := by
      show m.natDegreeIdentity = m'.natDegreeIdentity
      rw [hm, hm']
      refine toAlgebraIsAlgebraic hFLeM_2 a₁ ψ₁ hIsClosedEqIsClosedOfMemIrreducible.1 (letIInProof_41 a₁) ⟨x', hEvalNeAevalEqEval⟩ ?_
      rw [hφ', hx', hu, hValueNeZero_42]
      exact he
    have hExpBound_8 := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ hLogHeightIdentity_5 F₁ ρ₁ hCoord_4 m m' r' hValuationIff (σ.comp a₁)
    rw [← evalEqNatDegree σ, ← charZeroSubEqZero, ← hDistEqBy_6, hExpBound_8]

end Arithmetic.AbelianHeights.Dual
