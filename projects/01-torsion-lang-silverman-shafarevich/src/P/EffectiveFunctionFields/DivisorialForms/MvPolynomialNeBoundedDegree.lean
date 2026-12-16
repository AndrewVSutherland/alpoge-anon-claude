module
public import P.EffectiveFunctionFields.DivisorialForms.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem boundedDegree {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : Bounded a p) :
    Bounded b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem boundedDegreeWeightedHomogeneous_2 {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded b p) (d : ℕ) : Bounded b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem weightedHomogeneousComponentMem_2 {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem weightedHomogeneousComponentInProof_4 {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem mvPolynomialNeBoundedDegree {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B : ℕ} (hP : LevelSizedElimConeData P s) (hsB : s ≤ B) (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    (f : Fin B → MvPolynomial P.CardCarrier ℤ)
    (hf : ∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.expBound e)
    (hsatImpl : ∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (hsizeInProof_2 : ∀ f, Bounded B (W f)) (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    (hDb : ∀ E, Bounded B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n))
    (boundedDegree_144 : ∀ k, Bounded B (ch k))
    (etaleInProof_14 : ∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g))
    (isHomogeneousTotalDegree_4 : ∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2))
    (etaleInProof_15 : ∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g))
    (x : P.CardCarrier → ℂ) (hx : ∀ F ∈ P.idealIdentity_3, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → CharZeroDerivationRankGermData g M} (hNeInProof : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → CharZeroDerivationRankGermData g M) (selImpl : cardCarrier_2 P fr' → Fin B)
      (h : MvPolynomial P.CardCarrier ℤ), W fr' ∉ P.idealIdentity_3 ∧ D E' ∉ P.idealIdentity_3 ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      Bounded (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.expBound e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ selImpl))) ∧
      aeval x (h * (Matrix.of fun i j : cardCarrier_2 P fr' => pderiv (j : P.CardCarrier) (f (selImpl i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, htrImpl, -, -, hradImpl, -⟩ := hgood
  obtain ⟨a, m, chartImpl, eqn, Δ, ha, hConeMemRange, -, hChartEqn_2, hspanImpl, hdvd, hrad', -⟩ :=
    P.mvPolynomialNeEqn hfin htrImpl hradImpl hc W etaleInProof_14 hW D isHomogeneousTotalDegree_4 hD ch etaleInProof_15 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    have hle : P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (hallImpl β)
    have hmem := Ideal.radical_mono hle (hrad' k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact hNeInProof h0
  change ∀ α, (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 =>
    pderiv (j : P.CardCarrier) (eqn α i)).det ∣ Δ α at hChartEqn_2
  obtain ⟨hEvalIdentity_5, hValueEqZero_33, hWeightedHomogeneousComponent_5⟩ := hdvd α
  have hprodImpl : aeval x (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) hWeightedHomogeneousComponent_5
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have hdet0 : aeval x (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 =>
      pderiv (j : P.CardCarrier) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (hChartEqn_2 α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose algebraicIndependentElim hai using fun i : cardCarrier_2 P (chartImpl α).2.1 => hsatImpl (eqn α i) (hConeMemRange α i)
  set A := ∑ i, algebraicIndependentElim i with hAEqAdd
  set K : MvPolynomial P.CardCarrier ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.CardCarrier ℤ) with hLogIdentity_4
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : cardCarrier_2 P (chartImpl α).2.1 → MvPolynomial P.CardCarrier ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - algebraicIndependentElim i) * B ! ^ algebraicIndependentElim i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.idealIdentity_3 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have hIdealEqBy_11 : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hspanImpl α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.CardCarrier) (p : MvPolynomial P.CardCarrier ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have hMatrixIdentity_45 : (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (e i)).det =
      K ^ card (cardCarrier_2 P (chartImpl α).2.1) *
        (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (eqn α i)).det := by
    have : (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have hchart : IdealSpanCondition_5 (Ideal.span (Set.range f)) (cardCarrier_2 P (chartImpl α).2.1) e (K * Δ α) x := by
    refine ⟨he, hIdealEqBy_11, ?_⟩
    rw [hMatrixIdentity_45, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) hdet0)
  have cardInProof_137 : card P.CardCarrier ≤ B := by
    obtain ⟨τ, _, y, hy, hfam⟩ := hP.sized
    have := hfam.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.CardCarrier + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨selImpl, h, coneInProof_47, -, hSelCard, hSelCard_2⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.CardCarrier + B) P.CardCarrier (Fin B) f
    (cardCarrier_2 P (chartImpl α).2.1) x (by simp) (fun j => boundedDegree (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, hchart⟩
  have hCardEqBy_2 : Bounded (G^[2] B) h := boundedDegree (hG.1 hgB) coneInProof_47
  rw [map_mul] at hSelCard_2
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hSelCard_2
  have hdx := right_ne_zero_of_mul hSelCard_2
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.expBound d h) ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.expBound h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => hallImpl d
  have hfh : ∀ i, ∃ n, ((f ∘ selImpl) i).IsWeightedHomogeneous P.expBound n := fun i => (hf (selImpl i)).2.2
  refine ⟨(chartImpl α).1, (chartImpl α).2.1, (chartImpl α).2.2, selImpl, weightedHomogeneousComponent P.expBound d h, hEvalIdentity_5, hValueEqZero_33,
    hprodImpl, boundedDegreeWeightedHomogeneous_2 _ hCardEqBy_2 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.expBound F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := weightedHomogeneousComponentMem_2 P.expBound f (fun j => (hf j).2.2) hF n
    have hmem := weightedHomogeneousComponentMem_2 P.expBound (f ∘ selImpl) hfh (hSelCard _ hFn) (d + n)
    rwa [weightedHomogeneousComponentInProof_4 P.expBound h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end Arithmetic.AbelianHeights.SizedThetaPresentations
