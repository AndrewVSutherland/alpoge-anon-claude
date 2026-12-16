module
public import P.SerreUniformityBounds.MultiplicityEstimates.ShiftOneLeOrderIffConstCoeffEqZero
public import P.EffectiveVojtaInequality.UltrafilterFrames.MvPolynomialAeval
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence
open MvPowerSeries IsLocalRing Finsupp

def derivIdeal (F : subringInProof_51 ℂ) (n : ℕ) : Ideal (subringInProof_51 ℂ) := Ideal.span {y | ∃ μ : Fin 2 →₀ ℕ, μ 0 + μ 1 ≤ n ∧ y = subringInProof_194 μ F}

variable {F : subringInProof_51 ℂ}

theorem derivIdeal_mono : Monotone (derivIdeal F) := fun _ _ h =>
  Ideal.span_mono fun _ ⟨μ, hμ, e⟩ => ⟨μ, hμ.trans h, e⟩

theorem finsuppEqSum_4 (μ : Fin 2 →₀ ℕ) (i : Fin 2) :
    (μ + single i 1 : Fin 2 →₀ ℕ) 0 + (μ + single i 1 : Fin 2 →₀ ℕ) 1 = μ 0 + μ 1 + 1 := by
  rw [← finsuppEqAdd_5, ← finsuppEqAdd_5, map_add, degree_single]

theorem pderivMemDerivIdeal {n : ℕ} (i : Fin 2) {b : subringInProof_51 ℂ} (hb : b ∈ derivIdeal F n) : pderiv i b ∈ derivIdeal F (n + 1) :=
  (pderivIdentity_27 i).algebraMapMemSubmodule_3 (derivIdeal_mono n.le_succ) (fun _ ⟨μ, hμ, e⟩ => Ideal.subset_span
    ⟨μ + single i 1, by rw [finsuppEqSum_4]; omega, by rw [e, singleEqPderiv]; rfl⟩) hb

theorem subringMemDerivIdeal {n : ℕ} {b : subringInProof_51 ℂ} (hb : b ∈ derivIdeal F n) :
    ∀ μ : Fin 2 →₀ ℕ, subringInProof_194 μ b ∈ derivIdeal F (n + (μ 0 + μ 1)) :=
  stepSingle hb fun μ i ih => by
    rw [singleEqPderiv, finsuppEqSum_4]
    exact pderivMemDerivIdeal i ih

theorem primeLtOne {T : ℕ} (h₀ : F ≠ 0) (h : ((2 * T + 1 : ℕ) : ℕ∞) ≤ F.order) :
    ∃ n q, q ∈ (derivIdeal F n).minimalPrimes ∧ derivIdeal F (n + T) ≤ q := by
  have top : derivIdeal F (T + T) ≤ maximalIdeal _ := Ideal.span_le.2 fun _ ⟨μ, hμ, e⟩ hu => by
    rw [isUnit_iff_constantCoeff, e, constantCoeffEqCoeff_5, orderIffCoeff.1 h μ (by omega), zero_mul] at hu
    exact not_isUnit_zero hu
  obtain ⟨q₂, h₂, l₂⟩ := Ideal.exists_minimalPrimes_le top
  have := h₂.1.1
  obtain ⟨q₁, h₁, l₁⟩ := Ideal.exists_minimalPrimes_le ((derivIdeal_mono (T.le_add_right T)).trans h₂.1.2)
  have := h₁.1.1
  obtain ⟨q₀, h₀', l₀⟩ := Ideal.exists_minimalPrimes_le ((derivIdeal_mono T.zero_le).trans h₁.1.2)
  have := h₀'.1.1
  rcases l₀.eq_or_lt with e | l₀
  · exact ⟨0, q₀, h₀', by rw [zero_add, e]; exact h₁.1.2⟩
  rcases l₁.eq_or_lt with e | l₁
  · exact ⟨T, q₁, h₁, e ▸ h₂.1.2⟩
  have b : (⊥ : Ideal (subringInProof_51 ℂ)) < q₀ := bot_lt_iff_ne_bot.2 fun e =>
    h₀ (Ideal.mem_bot.1 (e ▸ h₀'.1.2 (Ideal.subset_span ⟨0, le_rfl, rfl⟩)))
  have dim : (maximalIdeal (subringInProof_51 ℂ)).height ≤ (2 : ℕ) := by
    refine (Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top).trans (Nat.cast_le.2 ?_)
    rw [maximalIdealEqIdeal_2]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have : (0 + 1 + 1 + 1 : ℕ∞) ≤ (2 : ℕ) := (add_le_add (α := ℕ∞) ((add_le_add (α := ℕ∞) ((add_le_add (α := ℕ∞) bot_le le_rfl).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime b)) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime l₀)) le_rfl).trans
    ((Ideal.height_add_one_le_of_lt_of_isPrime l₁).trans ((Ideal.height_mono l₂).trans dim))
  exact absurd this (by decide)

theorem powMemI {R : Type} [CommRing R] {I q : Ideal R} (h : q ∈ I.minimalPrimes) {b : R} (hb : b ∈ q) :
    ∃ e ∉ q, ∃ k : ℕ, e * b ^ k ∈ I := by
  have := h.1.1
  by_contra hn
  obtain ⟨P, hP, l, d⟩ := I.exists_le_prime_disjoint (q.primeCompl ⊔ Submonoid.powers b)
    (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨e, he, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hx'
      exact hn ⟨e, he, k, hx⟩)
  exact Set.disjoint_left.1 d (h.2 ⟨hP, l⟩ (fun x hx => by_contra fun hx' =>
    Set.disjoint_left.1 d hx (Submonoid.mem_sup_left hx')) hb) (Submonoid.mem_sup_right (Submonoid.mem_powers b))

section Field
variable {K : Type} [Field K] [Algebra ℂ K]

theorem ratFuncEqOne {t : K} (ht : ∀ c, algebraMap ℂ K c ≠ t) :
    ∃ D : K →+ K, DerivationLaurentSeriesCondition D ∧ (∀ c, D (algebraMap ℂ K c) = 0) ∧ D t ≠ 0 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let κ : IntermediateField ℚ K := (algebraMap ℂ K).toRatAlgHom.fieldRange
  have : IsAlgClosed κ := IsAlgClosed.of_ringEquiv ℂ κ (AlgEquiv.ofInjectiveField (algebraMap ℂ K).toRatAlgHom).toRingEquiv
  have tr : Transcendental κ t := fun h => by
    obtain ⟨⟨_, c, rfl⟩, e⟩ := minpoly.mem_range_of_degree_eq_one κ t
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral))
    exact ht c e
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := κ) (s := {t})
    ((algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).2 tr)
  obtain ⟨D, D₁, D₂⟩ := Arithmetic.V.DerivationCharZeroTheory.mvPolynomialAeval K κ s _ hb
  refine ⟨(D ⟨t, hs rfl⟩).toLinearMap.toAddMonoidHom, fun a b => ?_, fun c => D₁ _ _ ⟨c, rfl⟩,
    ((D₂ _ ⟨t, hs rfl⟩).trans (if_pos rfl)).trans_ne one_ne_zero⟩
  exact (Derivation.leibniz _ a b).trans (by simp only [smul_eq_mul, mul_comm b]; rfl)

theorem mvPolynomialIdentity_332 (π : K →ₗ[ℂ] ℂ) (y : subringInProof_51 K) (s : subringInProof_51 ℂ) :
    mvPolynomialInProof_36 π.toAddMonoidHom (y * map (algebraMap ℂ K) s) = mvPolynomialInProof_36 π.toAddMonoidHom y * s := by
  classical
  ext μ
  simp only [mvPolynomialEqCoeff_11, coeff_mul, map_sum, coeff_map, LinearMap.toAddMonoidHom_coe, mul_comm _ (algebraMap ℂ K _),
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (π _)]

theorem mvPolynomialIdentity_484 (D : K →+ ℂ) (a : K) : mvPolynomialInProof_36 D (C a) = C (D a) := by
  classical
  ext μ
  rw [mvPolynomialEqCoeff_11, coeff_C, coeff_C, apply_ite D, map_zero]

theorem modularFormLeZMod (s : Set (subringInProof_51 ℂ)) (h : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ y ∈ (Ideal.span (map (algebraMap ℂ K) '' s)).radical,
    constantCoeff y = 0 ∧ ∑ i, v i • coeff (single i 1) y ≠ 0) : ∃ M : ℕ, maximalIdeal (subringInProof_51 ℂ) ^ M ≤ Ideal.span s := by
  obtain ⟨J, hJImpl⟩ : ∃ J, J = Ideal.span (map (algebraMap ℂ K) '' s) := ⟨_, rfl⟩
  rw [← hJImpl] at h
  obtain ⟨y, y₁, y₂, y₃⟩ : ∃ y ∈ J.radical, constantCoeff y = 0 ∧ coeff (single 0 1) y = 1 := by
    obtain ⟨y, y₁, y₂, y₃⟩ := h ![1, 0] (by simp)
    exact ⟨C (coeff (single 0 1) y)⁻¹ * y, Ideal.mul_mem_left _ _ y₁, by simp [y₂],
      (coeff_C_mul _ _ _).trans (inv_mul_cancel₀ (by simpa using y₃))⟩
  obtain ⟨z, z₁, z₂, z₃⟩ : ∃ z ∈ J.radical, constantCoeff z = 0 ∧
      coeff (single 1 1) z - coeff (single 0 1) z * coeff (single 1 1) y ≠ 0 := by
    by_cases ht : ∃ c, algebraMap ℂ K c = coeff (single 1 1) y
    · obtain ⟨c, hc⟩ := ht
      obtain ⟨z, z₁, z₂, z₃⟩ := h ![-c, 1] (by simp)
      refine ⟨z, z₁, z₂, fun e => z₃ (Eq.trans ?_ e)⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_neg, hc, map_one]
      ring
    · obtain ⟨D, D₁, D₂, D₃⟩ := ratFuncEqOne (not_exists.1 ht)
      refine ⟨mvPolynomialInProof_36 D y, D₁.mvPolynomialInProof_36.isLocalRingMaximalIdeal (fun n => ?_) (fun a ha => ?_) y₁, (congrArg D y₂).trans D.map_zero, ?_⟩
      · simpa using (Ne.isUnit (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℂ) ≠ 0)).map (algebraMap ℂ (subringInProof_51 K))
      · subst hJImpl
        refine D₁.mvPolynomialInProof_36.algebraMapMemSubmodule_3 le_rfl ?_ ha
        rintro _ ⟨b, -, rfl⟩
        exact (show mvPolynomialInProof_36 D (map (algebraMap ℂ K) b) = 0 from funext fun μ => D₂ _) ▸ Ideal.zero_mem _
      · rwa [mvPolynomialEqCoeff_11, mvPolynomialEqCoeff_11, y₃, ← map_one (algebraMap ℂ K), D₂, zero_mul, sub_zero]
  obtain ⟨A, B, e, hA, hB⟩ := fEqCoeff y₂
  obtain ⟨A', B', e', hA', hB'⟩ := fEqCoeff z₂
  have unit : IsUnit (A * B' - A' * B) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_sub, map_mul, map_mul]
    simp only [← coeff_zero_eq_constantCoeff_apply, hA, hB, hA', hB', zero_add, Finsupp.zero_apply, if_true, y₃, one_mul]
    exact z₃
  rw [e] at y₁
  rw [e'] at z₁
  clear h y₂ y₃ z₂ z₃ hA hB hA' hB' e e'
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℂ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℂ K).injective)
  have down : ∀ i, X i ∈ J.radical → (X i : subringInProof_51 ℂ) ∈ (Ideal.span s).radical := fun i ⟨k, hk⟩ => by
    have key : ∀ z ∈ Ideal.span (map (algebraMap ℂ K) '' s), ∀ y, mvPolynomialInProof_36 π.toAddMonoidHom (y * z) ∈ Ideal.span s := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨b, hb, rfl⟩ := ha
        exact fun y => mvPolynomialIdentity_332 π y b ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span hb)
      | zero => simp
      | add a b _ _ ha hb => exact fun y => by rw [mul_add, map_add]; exact add_mem (ha y) (hb y)
      | smul c a _ ih => exact fun y => by rw [smul_eq_mul, ← mul_assoc]; exact ih _
    have := key _ (hJImpl ▸ hk) (C (algebraMap ℂ K 1))
    rw [← map_X (algebraMap ℂ K), ← map_pow, mvPolynomialIdentity_332, mvPolynomialIdentity_484,
      show π.toAddMonoidHom (algebraMap ℂ K 1) = 1 from LinearMap.congr_fun hπ 1, map_one, one_mul] at this
    exact ⟨k, this⟩
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [maximalIdealEqIdeal_2, Ideal.span_le]
  rintro _ (rfl | rfl) <;> refine down _ ((Ideal.unit_mul_mem_iff_mem _ unit).1 ?_)
  · convert sub_mem (Ideal.mul_mem_left _ B' y₁) (Ideal.mul_mem_left _ B z₁) using 1
    ring
  · convert sub_mem (Ideal.mul_mem_left _ A z₁) (Ideal.mul_mem_left _ A' y₁) using 1
    ring
end Field

theorem orIffNotImpLeftResidueField : ArithmeticConditionCondition_76 := by
  classical
  intro _ Γ κ _ F T U g f h₀ h hU hF
  obtain ⟨n, q, hq, le⟩ := primeLtOne h₀ h
  have := hq.1.1
  refine or_iff_not_imp_left.2 fun hvImpl γ => modularFormLeZMod (K := q.ResidueField) _ fun v v0 => ?_
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ q, filterInProof_3 v b ∉ q := by
    by_contra hn
    refine hvImpl ⟨v, v0, fun μ k hμ => by_contra fun e => this.ne_top (q.eq_top_of_isUnit_mem ?_
      (isUnit_iff_constantCoeff.2 (Ne.isUnit e)))⟩
    exact Set.MapsTo.iterate (s := q) (fun b hb => by_contra fun h => hn ⟨b, hb, h⟩) k
      (le (Ideal.subset_span ⟨μ, by omega, rfl⟩))
  clear hvImpl h h₀ v0
  let φ := algebraMap (subringInProof_51 ℂ) q.ResidueField
  have ker : ∀ {a}, φ a = 0 ↔ a ∈ q := Ideal.algebraMap_residueField_eq_zero
  have lin : ∀ (c : ℂ) a, φ (c • a) = c • φ a := fun c a => (IsScalarTower.toAlgHom ℂ (subringInProof_51 ℂ) q.ResidueField).toLinearMap.map_smul c a
  let comb := fun γ (g' : κ → subringInProof_51 ℂ) => ∑ i, C (g' i) * map C (f γ i)
  let good := fun k (g' : κ → subringInProof_51 ℂ) => ∀ γ, comb γ g' ∈ (derivIdeal F k).map mvPolynomialInProof_300
  have hMvPolynomialEqComb : ∀ i γ g', mvPolynomialInProof_36 (endInProof_2 i) (comb γ g') = comb γ fun j => pderiv i (g' j) := fun i γ g' => by
    refine MvPowerSeries.ext fun μ => ?_
    simp only [comb, mvPolynomialEqCoeff_11, map_sum, coeff_C_mul, coeff_map, pderivIdentity_25, pderivIdentity_12, pderiv_C, mul_zero, zero_add]
  have up : ∀ {k k' g'}, k ≤ k' → good k g' → good k' g' := fun h hg γ => Ideal.map_mono (derivIdeal_mono h) (hg γ)
  have hGoodIdentity_2 : ∀ i {k g'}, good k g' → good (k + 1) fun j => pderiv i (g' j) := fun i k g' hg γ => by
    rw [← hMvPolynomialEqComb]
    refine (pderivIdentity_27 i).mvPolynomialInProof_36.algebraMapMemSubmodule_3 (Ideal.map_mono (derivIdeal_mono k.le_succ)) ?_ (hg γ)
    rintro _ ⟨a, ha, rfl⟩
    exact (mvPolynomialEqShift i a).symm ▸ Ideal.mem_map_of_mem mvPolynomialInProof_300 (pderivMemDerivIdeal i ha)
  have gen : ∀ μ : Fin 2 →₀ ℕ, shift (subringInProof_194 μ F) ∈ Ideal.span (comb γ '' {g' | good (μ 0 + μ 1) g'}) := by
    refine stepSingle ((Ideal.mul_unit_mem_iff_mem _ (hU γ)).1 (Ideal.subset_span ⟨g, fun γ' => ?_, (hF γ).symm⟩))
      fun μ i ih => ?_
    · exact (show comb γ' g = _ from (hF γ').symm) ▸ Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem mvPolynomialInProof_300 (Ideal.subset_span ⟨0, le_rfl, rfl⟩))
    · rw [singleEqPderiv, finsuppEqSum_4, ← mvPolynomialEqShift]
      refine (pderivIdentity_27 i).mvPolynomialInProof_36.algebraMapMemSubmodule_3 (Ideal.span_mono (Set.image_mono fun _ => up (Nat.le_succ _))) ?_ ih
      rintro _ ⟨g', hg, rfl⟩
      exact Ideal.subset_span ⟨_, hGoodIdentity_2 i hg, (hMvPolynomialEqComb i γ g').symm⟩
  have ord : ∀ y ∈ (derivIdeal F n).map mvPolynomialInProof_300, (T : ℕ∞) ≤ (map φ y).order := fun y hy => by
    have : (derivIdeal F n).map mvPolynomialInProof_300 ≤ (Ideal.span {(X 0 : subringInProof_51 q.ResidueField), X 1} ^ T).comap (map φ) :=
      Ideal.map_le_iff_le_comap.2 fun a ha => orderIffIdeal.1 (orderIffCoeff.2 fun μ hμ => ker.2 (by
        change coeff μ (shift a) ∈ q
        rw [mvPolynomialEqCoeff_2]
        exact Submodule.smul_of_tower_mem _ _ (le (derivIdeal_mono (by omega) (subringMemDerivIdeal ha μ)))))
    exact orderIffIdeal.2 (this hy)
  have evalDistinct : ∀ γ g', map φ (comb γ g') = ∑ i, C (φ (g' i)) * map (algebraMap ℂ _) (f γ i) := fun γ g' => by
    simp only [comb, map_sum, map_mul, map_C]
    rfl
  obtain ⟨J, hJImpl⟩ : ∃ J, J = Ideal.span (map (algebraMap ℂ q.ResidueField) ''
    {y | ∃ c : κ → ℂ, (∀ γ', (T : ℕ∞) ≤ (∑ i, c i • f γ' i).order) ∧ y = ∑ i, c i • f γ i}) := ⟨_, rfl⟩
  have mem : ∀ g', good n g' → map φ (comb γ g') ∈ J := fun g' hg => by
    let β := Module.Basis.ofVectorSpace ℂ q.ResidueField
    let s := Finset.univ.biUnion fun i => (β.repr (φ (g' i))).support
    have e : ∀ i, φ (g' i) = ∑ j ∈ s, β j * algebraMap ℂ _ (β.coord j (φ (g' i))) := fun i => by
      conv_lhs => rw [← β.linearCombination_repr (φ (g' i)), linearCombination_apply, sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (β.repr (φ (g' i))).support) (Finset.mem_univ i)) _ (by simp)]
      exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
    rw [evalDistinct, Finset.sum_congr rfl fun i _ => by rw [e i, map_sum, Finset.sum_mul], Finset.sum_comm]
    refine Ideal.sum_mem _ fun j _ => ?_
    simp only [map_mul, mul_assoc, ← Finset.mul_sum]
    refine hJImpl ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨fun i => β.coord j (φ (g' i)), fun γ' => ?_, rfl⟩, ?_⟩)
    · refine orderIffCoeff.2 fun μ hμ => Eq.trans ?_ ((congrArg (β.coord j) (orderIffCoeff.1 (ord _ (hg γ')) μ hμ)).trans (map_zero _))
      rw [evalDistinct, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    · simp only [map_sum, smul_eq_C_mul, map_mul, map_C]
  let E := (map φ).comp mvPolynomialInProof_300
  have subalgebraInProof_4 : ∀ a, constantCoeff (E a) = φ a := fun a => congrArg φ (powerSeriesEqEval a)
  have hDerivIdealEqIdeal : derivIdeal F n ≤ J.comap E := Ideal.span_le.2 fun _ ⟨μ, hμ, e⟩ => e ▸
    (Ideal.span_le.2 (by rintro _ ⟨g', hg, rfl⟩; exact mem g' (up hμ hg)) : _ ≤ J.comap (map φ)) (gen μ)
  obtain ⟨e, he, k, hk⟩ := powMemI hq hb
  refine ⟨E b, ⟨k, hJImpl ▸ (J.unit_mul_mem_iff_mem (isUnit_iff_constantCoeff.2 (Ne.isUnit ((subalgebraInProof_4 e).trans_ne (ker.not.2 he))))).1
    (by rw [← map_pow, ← map_mul]; exact hDerivIdealEqIdeal hk)⟩, (subalgebraInProof_4 b).trans (ker.2 hb), fun h => hb' (ker.1 (Eq.trans ?_ h))⟩
  rw [filterInProof_3, map_sum]
  refine Finset.sum_congr rfl fun i _ => (lin _ _).trans
    (congrArg (v i • φ ·) (show pderiv i b = coeff (single i 1) (shift b) from ?_))
  have := congrArg constantCoeff ((pderivEqShift i b).trans (mvPolynomialEqShift i b))
  rw [powerSeriesEqEval, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at this
  simpa using this.symm

end Corollaries.EllipticTranscendence
