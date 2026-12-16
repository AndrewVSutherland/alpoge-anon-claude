import P.BombieriLangHeights.GeneralTypeModels.FMemW
import P.BombieriLangHeights.HeightTransferSites.BothLead

noncomputable section

namespace Arithmetic.ProjectiveHeights

open IntermediateField Module HeightTransfer

theorem isAlgebraicInProof_21 {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have hcoefImpl : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 hcoefImpl)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : Site M)

abbrev intermediateFieldInProof_24 : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem valueEqZero_1109 (δ : Derivation ℚ X.K X.K) : ∀ a ∈ intermediateFieldInProof_24 X, δ a = 0 :=
  fun _ ha => valueEqZero_105 δ (mem_algebraicClosure_iff.1 ha)

def derivationIntermediateField_3 (δ : Derivation ℚ X.K X.K) : Derivation (intermediateFieldInProof_24 X) X.K X.K :=
  derivationInProof_21 _ δ (valueEqZero_1109 X δ)

@[simp]
theorem arithmeticProjectiveHeightsEq (δ : Derivation ℚ X.K X.K) (a : X.K) : derivationIntermediateField_3 X δ a = δ a := rfl

theorem aMemIntermediateField_3 (a : X.K) (ha : IsAlgebraic (intermediateFieldInProof_24 X) a) :
    a ∈ (⊥ : IntermediateField (intermediateFieldInProof_24 X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem isTranscendenceBasisIntermediate_2 {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (intermediateFieldInProof_24 X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (intermediateFieldInProof_24 X)).1 hz

theorem intermediateFieldIntermediateField_2 : (⊤ : IntermediateField (intermediateFieldInProof_24 X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (intermediateFieldInProof_24 X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (intermediateFieldInProof_24 X) (Set.range X.x)) hy

theorem oMembership_12 {O : ValuationSubring X.K}
    (hk : ∀ c : intermediateFieldInProof_24 X, algebraMap (intermediateFieldInProof_24 X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : intermediateFieldInProof_24 X)

theorem algebraMapMemO_6 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : intermediateFieldInProof_24 X) : algebraMap (intermediateFieldInProof_24 X) X.K c ∈ O :=
  fMemW O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem regularInProof_7 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : RegularInProof (fun i => derivationIntermediateField_3 X (X.D i)) m g) : TwoTopTheory.RegularImpl X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (isDiscreteValuationRingInProof_4 X hn hO) (algebraMapMemO_6 X hO.1)
  have hj : TwoTopTheory.matrixDependent X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => derivationIntermediateField_3 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : TwoTopTheory.matrixDependent X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem intermediateFieldInProof_115 (hn : 0 < X.n) (hG : SearchHeights.CharZeroIntermediateFieldCondition X.K) : AlgebraicClosureRatFuncCarrier (intermediateFieldInProof_24 X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have htrImpl := hind.transcendental ⟨0, hn⟩
  have rEqZero : f 0 ≠ 0 := fun h0 => htrImpl (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => isAlgebraicInProof_21 fun O hO => by
        have h := hf i O hO
        have hsetImpl : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, SearchHeights.matrixDependent X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [hsetImpl] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply htrImpl
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with ratFunc_83
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := matrixInProof_638 X.D z
  have hJImpl : J.det ≠ 0 := matrixNeZero_39 X.D hz
  have hreg : ∀ i, RegularInProof (fun l => derivationIntermediateField_3 X (evalIdentity_3 X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, SearchHeights.matrixDependent X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => derivationIntermediateField_3 X (evalIdentity_3 X.D z i) (u j)).det := by
      intro u
      have h1 := matrixIdentity_596 X.D z (fun a => (u a : X.K))
      have h2 : SearchHeights.matrixDependent X.D (fun a => (u a : X.K)) = (matrixInProof_638 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (matrixInProof_638 (evalIdentity_3 X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hJImpl, one_mul]
    obtain ⟨a, ha, u, hu⟩ := isHomogeneousEqEval_6 O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => derivationIntermediateField_3 X (evalIdentity_3 X.D z i) (u j)).det) hm _ hψ
      (hf i O (oMembership_12 X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hJImpl)]
  refine ⟨intermediateFieldIntermediateField_2 X, X.n, z, fun l => derivationIntermediateField_3 X (evalIdentity_3 X.D z l), m, f 0 / J.det ^ m,
    isTranscendenceBasisIntermediate_2 X hz, matrixEqOne_59 X.D hz, hm,
    div_ne_zero rEqZero (pow_ne_zero _ hJImpl), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [ratFunc_83]
    field_simp
  rw [this]
  exact hreg _

def derivationIntermediateField : Fin X.n → Derivation (intermediateFieldInProof_24 X) X.K X.K := fun i => derivationIntermediateField_3 X (X.D i)

theorem matrixEqOne_57 : (Matrix.of fun i j => derivationIntermediateField X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [derivationIntermediateField, X.dual, Matrix.one_apply]

theorem functionFieldEqMvPolynomial {m : ℕ} (h : adjoin (intermediateFieldInProof_24 X) {a | ∃ g g', RegularInProof (derivationIntermediateField X) m g ∧
    RegularInProof (derivationIntermediateField X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, RegularInProof (derivationIntermediateField X) m (g i)) ∧
      (∀ i, RegularInProof (derivationIntermediateField X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', RegularInProof (derivationIntermediateField X) m g ∧ RegularInProof (derivationIntermediateField X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (intermediateFieldInProof_24 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (intermediateFieldInProof_24 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := intermediateFieldInProof_24 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (isTranscendenceBasisIntermediate_2 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (intermediateFieldInProof_24 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => htsImpl (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem intermediateFieldBasis : IsCMConditionCoeffConditionCondition := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (intermediateFieldInProof_24 X) X.K (X.x ∘ X.T) (derivationIntermediateField X) (aMemIntermediateField_3 X) (intermediateFieldInProof_115 X hn hG)
    (isTranscendenceBasisIntermediate_2 X X.basis) (matrixEqOne_57 X)
  obtain ⟨g, g', hg, hg', hind⟩ := functionFieldEqMvPolynomial X hgen
  have hNeInProof : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, TwoTopTheory.RegularImpl X (m₀ X.n) (g i) := fun i =>
    regularInProof_7 X hn (hm₀ _) (hNeInProof i).1 (hg i)
  have hr' : ∀ i, TwoTopTheory.RegularImpl X (m₀ X.n) (g' i) := fun i =>
    regularInProof_7 X hn (hm₀ _) (hNeInProof i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, TwoTopTheory.RegularImpl X (m₀ X.n) (a j)) →
      TwoTopTheory.RegularImpl X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using TwoTopTheory.RegularImpl.inlMemInr (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (hNeInProof j).2]
      · simp
    rw [this]
    exact hind

end Arithmetic.ProjectiveHeights
