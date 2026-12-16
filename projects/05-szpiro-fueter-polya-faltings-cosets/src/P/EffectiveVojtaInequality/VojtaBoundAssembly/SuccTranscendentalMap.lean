module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.NotAlgebraicIndependent

@[expose] public section

noncomputable section
open NumberField Height IsDedekindDomain Module MvPolynomial

namespace Arithmetic.V.LastSumUnivCastSuccTheory

theorem mvPolynomialEqAeval_38 {K : Type} [Field K] [Algebra ℚ K] {n : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent ℚ t) {y : K}
    (hy : ¬ AlgebraicIndependent ℚ (Fin.cons y t : Fin (n + 1) → K)) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ),
      ∑ l, aeval t (Q l) * y ^ (l : ℕ) = 0 ∧ aeval t (Q (Fin.last L)) ≠ 0 := by
  rw [algebraicIndependent_iff] at hy
  push Not at hy
  obtain ⟨R, hR0Impl, hR⟩ := hy
  set p := finSuccEquiv ℚ n R with hp
  have hp0 : p ≠ 0 := fun h => hR ((finSuccEquiv ℚ n).injective (h.trans (map_zero _).symm))
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom y).toRatAlgHom.comp (finSuccEquiv ℚ n).toAlgHom =
      aeval (Fin.cons y t : Fin (n + 1) → K) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have h1 : aeval (Fin.cons y t : Fin (n + 1) → K) R = Polynomial.eval₂ (aeval t).toRingHom y p := by
    rw [← key]
    rfl
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range (fun i => (aeval t).toRingHom (p.coeff i) * y ^ i)] at h1
  refine ⟨p.natDegree, fun l => p.coeff l, ?_, ?_⟩
  · rw [← hR0Impl, h1]
    rfl
  · intro h
    have h2 : (aeval t) p.leadingCoeff = 0 := by simpa using h
    exact (Polynomial.leadingCoeff_ne_zero.2 hp0) (algebraicIndependent_iff.1 ht _ h2)

section Points

variable {K F : Type} [Field K] [Algebra ℚ K] [Field F] [CharZero F] [AdmissibleAbsValues F] {n : ℕ}

theorem logHeightIdentity_20 (f : Fin (n + 1) → K) (rEqZero : f 0 ≠ 0) (A : Subalgebra ℚ K) (hf : ∀ i, f i ∈ A)
    (hinv : (f 0)⁻¹ ∈ A) (φ : A →ₐ[ℚ] F) :
    φ ⟨f 0, hf 0⟩ ≠ 0 ∧ φ ⟨(f 0)⁻¹, hinv⟩ = (φ ⟨f 0, hf 0⟩)⁻¹ ∧
      logHeight (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
        logHeight (fun i => φ ⟨f i, hf i⟩) := by
  have h1 : φ ⟨f 0, hf 0⟩ * φ ⟨(f 0)⁻¹, hinv⟩ = 1 := by
    rw [← map_mul, ← map_one φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ rEqZero)
  have hw0 : φ ⟨f 0, hf 0⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨hw0, eq_inv_of_mul_eq_one_right h1, ?_⟩
  have : (Fin.cons 1 (fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹) : Fin (n + 1) → F) =
      (φ ⟨f 0, hf 0⟩)⁻¹ • fun i => φ ⟨f i, hf i⟩ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hw0]
    · simp [mul_comm]
  rw [this, logHeight_smul_eq_logHeight _ (inv_ne_zero hw0)]

theorem subalgebraNonneg_3 {M : ℕ} (f : Fin (n + 1) → K) (rEqZero : f 0 ≠ 0) (x : Fin (M + 1) → K)
    {L : Fin (M + 1) → ℕ} (Q : ∀ b, Fin (L b + 1) → MvPolynomial (Fin n) ℚ)
    (hQ : ∀ b, ∑ l, aeval (fun j => f j.succ / f 0) (Q b l) * x b ^ (l : ℕ) = 0)
    (hlead : ∀ b, aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))) ≠ 0) :
    ∃ (E C : ℝ), 0 ≤ E ∧ ∀ (A : Subalgebra ℚ K) (hx : ∀ b, x b ∈ A) (hf : ∀ i, f i ∈ A) (_ : (f 0)⁻¹ ∈ A)
      (_ : ∀ b, (aeval (fun j => f j.succ / f 0) (Q b (Fin.last (L b))))⁻¹ ∈ A) (φ : A →ₐ[ℚ] F),
      logHeight (fun b => φ ⟨x b, hx b⟩) ≤ E * logHeight (fun i => φ ⟨f i, hf i⟩) + C := by
  choose e C aevalEqEvalEval using fun b => existsLogHeightMvPolynomial (K := F) (Q b)
  refine ⟨∑ b, (e b : ℝ), ∑ b, (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
    Real.log (L b + 1) + C b), Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, ?_⟩
  intro A hx hf hinv hl φ
  obtain ⟨hw0, hHineq, hcons⟩ := logHeightIdentity_20 f rEqZero A hf hinv φ
  set w : Fin (n + 1) → F := fun i => φ ⟨f i, hf i⟩ with hw
  set t : Fin n → K := fun j => f j.succ / f 0 with ht
  have htA : ∀ j, t j ∈ A := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A.mul_mem (hf _) hinv
  set tA : Fin n → A := fun j => ⟨t j, htA j⟩ with hconsInProof_3
  set z : Fin n → F := fun j => φ ⟨f j.succ, hf j.succ⟩ * (φ ⟨f 0, hf 0⟩)⁻¹ with hz
  have hφt : ∀ j, φ (tA j) = z j := fun j => by
    have : tA j = ⟨f j.succ, hf j.succ⟩ * ⟨(f 0)⁻¹, hinv⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [this, map_mul, hHineq]
  have hcoe : ∀ q : MvPolynomial (Fin n) ℚ, ((aeval tA q : A) : K) = aeval t q := fun q => by
    have := comp_aeval_apply (f := tA) A.val q
    exact this
  have hφa : ∀ q : MvPolynomial (Fin n) ℚ, φ (aeval tA q) = aeval z q := fun q => by
    rw [comp_aeval_apply]
    exact congrArg (fun g => aeval g q) (funext hφt)
  have hbound : ∀ b, logHeight₁ (φ ⟨x b, hx b⟩) ≤
      e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
    intro b
    have hrel : (∑ l, aeval tA (Q b l) * (⟨x b, hx b⟩ : A) ^ (l : ℕ)) = 0 := by
      apply Subtype.val_injective
      have h := hQ b
      simp only [← hcoe] at h
      simpa using h
    have hu : (aeval tA (Q b (Fin.last (L b)))) * ⟨_, hl b⟩ = 1 :=
      Subtype.ext (by simp only [Subalgebra.coe_mul, hcoe, Subalgebra.coe_one]; exact mul_inv_cancel₀ (hlead b))
    have hu0 : aeval z (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← hφa]
      exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, hu, map_one])
    have hAevalIdentity_32 : ∑ l, aeval z (Q b l) * (φ ⟨x b, hx b⟩) ^ (l : ℕ) = 0 := by
      have := congrArg φ hrel
      simp only [map_sum, map_mul, map_pow, hφa, map_zero] at this
      exact this
    have hr := logHeightLeTotalWeight (fun l => aeval z (Q b l)) hu0 _ hAevalIdentity_32
    have hp := aevalEqEvalEval b z
    rw [hcons] at hp
    linarith
  calc logHeight (fun b => φ ⟨x b, hx b⟩) ≤ ∑ b, logHeight₁ (φ ⟨x b, hx b⟩) := heightBound_2 _
    _ ≤ ∑ b, (e b * logHeight w + (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) *
          Real.log (L b + 1) + C b)) := Finset.sum_le_sum fun b _ => hbound b
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

end Points

end Arithmetic.V.LastSumUnivCastSuccTheory

namespace AbcStatement
open Arithmetic.V.LastSumUnivCastSuccTheory

theorem succTranscendentalMap : PairCondition_2 → IsCMConditionCurvesCondition := by
  intro hV P m f hn differentiableOnEqExp hind F _ _ B
  classical
  set t : Fin P.n → P.K := fun j => f j.succ / f 0 with ht
  have rEqZero : f 0 ≠ 0 := by
    intro h0
    have h := hind.transcendental ⟨0, hn⟩
    simp only [t, h0, div_zero] at h
    exact absurd isAlgebraic_zero h
  have hDepPos_3 := fun y => mvPolynomialEqAeval_38 hind (notAlgebraicIndependent_2 P.aevalEqPolynomial (Fin.cons y t))
  choose L Q hQ hlead using fun b => hDepPos_3 (P.x b)
  obtain ⟨E, C1, hE, hcomp⟩ := subalgebraNonneg_3 (F := F) f rEqZero P.x Q hQ hlead
  have hDPos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set ε : ℝ := 1 / (2 * (E + 1)) with hε
  have hDivPosIdentity_2 : 0 < ε := by positivity
  have isAlgebraicInProof_153 : ε * E ≤ 1 / 2 := by
    have e : ε * E = E / (2 * (E + 1)) := by rw [hε]; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨U, C, hU⟩ := hV P m 0 (P.n + 1) f differentiableOnEqExp (Module.finrank ℚ F) ε hDivPosIdentity_2
  set H0 : ℝ := 2 * ((Module.finrank ℚ F : ℝ) * (m * B) + ε * C1 +
    (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|))) with hH0
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H0
  set S := hfin.toFinset with hS
  set j0Impl : Fin P.n := ⟨0, hn⟩ with hj0
  set g : P.K := ∏ a ∈ S, Polynomial.aeval (t j0Impl) (minpoly ℚ a) with hg
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h =>
    (hind.transcendental j0Impl) ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  set E' : Finset P.K := insert (f 0)⁻¹ (insert g⁻¹
    (Finset.univ.image fun b => (aeval t (Q b (Fin.last (L b))))⁻¹)) with hEImpl
  set A' : Subalgebra ℚ P.K := U.A ⊔ Algebra.adjoin ℚ (E' : Set P.K) with hA'
  have hsub : ∀ a ∈ E', a ∈ A' := fun a ha =>
    (le_sup_right : Algebra.adjoin ℚ (E' : Set P.K) ≤ A') (Algebra.subset_adjoin ha)
  have hxA : ∀ b, P.x b ∈ A' := fun b => (le_sup_left : U.A ≤ A') (U.singleMemAntidiagonalTupleMem b)
  have hfA : ∀ i, f i ∈ A' := fun i => (le_sup_left : U.A ≤ A') (U.fMembership_4 i)
  have hMulEqMatrix : (f 0)⁻¹ ∈ A' := hsub _ (Finset.mem_insert_self _ _)
  have hgA : g⁻¹ ∈ A' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hlAImpl : ∀ b, (aeval t (Q b (Fin.last (L b))))⁻¹ ∈ A' := fun b =>
    hsub _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
  have htA : ∀ j, t j ∈ A' := fun j => by
    simp only [t, div_eq_mul_inv]
    exact A'.mul_mem (hfA _) hMulEqMatrix
  refine ⟨⟨A', U.fg.sup (Subalgebra.fg_adjoin_finset E'), hxA, hfA⟩, fun φ => ?_⟩
  by_contra hT
  push Not at hT
  have hT2Impl : P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, hxA i⟩) ≤ B := hT
  have h1 := hU F rfl (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A')))
  have e1 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨f i, U.fMembership_4 i⟩) =
      fun i => φ ⟨f i, hfA i⟩ := rfl
  have e2 : (fun i => (φ.comp (Subalgebra.inclusion (le_sup_left : U.A ≤ A'))) ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) =
      fun i => φ ⟨P.x i, hxA i⟩ := rfl
  rw [e1, e2] at h1
  have h2 := hcomp A' hxA hfA hMulEqMatrix hlAImpl φ
  obtain ⟨-, hHineq, hcons⟩ := logHeightIdentity_20 f rEqZero A' hfA hMulEqMatrix φ
  have h3 : logHeight₁ (φ ⟨t j0Impl, htA j0Impl⟩) ≤ logHeight (fun i => φ ⟨f i, hfA i⟩) := by
    have e : (⟨t j0Impl, htA j0Impl⟩ : A') = ⟨f j0Impl.succ, hfA _⟩ * ⟨(f 0)⁻¹, hMulEqMatrix⟩ := Subtype.ext (div_eq_mul_inv _ _)
    rw [e, map_mul, hHineq, ← hcons]
    exact logHeightCons (fun j => φ ⟨f j.succ, hfA j.succ⟩ * (φ ⟨f 0, hfA 0⟩)⁻¹) j0Impl
  set rangeInProof_4 := logHeight (fun i => φ ⟨f i, hfA i⟩) with hRankLtAleph0IffIdentity
  set Hx := logHeight (fun i => φ ⟨P.x i, hxA i⟩) with hAevalIdentity_5
  have hLogHeightNonnegIdentity_2 : 0 ≤ rangeInProof_4 := logHeight_nonneg _
  rw [div_le_iff₀ hDPos] at h1
  have h1Impl : rangeInProof_4 ≤ (Module.finrank ℚ F : ℝ) * (m * P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, hxA i⟩)) + ε * Hx +
      (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by
    refine h1.trans (le_of_eq ?_)
    calc _ = (Module.finrank ℚ F : ℝ) * (m * P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, hxA i⟩)) +
          ε * (Hx / (Module.finrank ℚ F : ℝ) * (Module.finrank ℚ F : ℝ)) +
          (Module.finrank ℚ F : ℝ) * (C * (1 + Real.log |(discr F : ℝ)|)) := by push_cast; ring
      _ = _ := by rw [div_mul_cancel₀ _ hDPos.ne']
  have hT' : (Module.finrank ℚ F : ℝ) * (m * P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, hxA i⟩)) ≤
      (Module.finrank ℚ F : ℝ) * (m * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2Impl (Nat.cast_nonneg m)) hDPos.le
  have hPowBound_109 : ε * Hx ≤ ε * (E * rangeInProof_4) + ε * C1 := by
    calc ε * Hx ≤ ε * (E * rangeInProof_4 + C1) := mul_le_mul_of_nonneg_left h2 hDivPosIdentity_2.le
      _ = _ := by ring
  have hRangeEqBy_22 : ε * (E * rangeInProof_4) ≤ rangeInProof_4 / 2 := by
    calc ε * (E * rangeInProof_4) = (ε * E) * rangeInProof_4 := by ring
      _ ≤ (1 / 2) * rangeInProof_4 := mul_le_mul_of_nonneg_right isAlgebraicInProof_153 hLogHeightNonnegIdentity_2
      _ = rangeInProof_4 / 2 := by ring
  have hRangeIdentity_39 : rangeInProof_4 ≤ H0 := by rw [hH0]; linarith
  have hmem : φ ⟨t j0Impl, htA j0Impl⟩ ∈ S := by
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  set hconsInProof_5 : A' := ⟨t j0Impl, htA j0Impl⟩ with hconsInProof_4
  set gAImpl : A' := ∏ a ∈ S, Polynomial.aeval hconsInProof_5 (minpoly ℚ a) with polynomialAeval_30
  have hHcons : A'.val gAImpl = g := by
    rw [polynomialAeval_30, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have honeImpl : gAImpl * ⟨g⁻¹, hgA⟩ = 1 := Subtype.ext (by
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [show (gAImpl : P.K) = g from hHcons]
    exact mul_inv_cancel₀ hg0)
  have hφg : φ gAImpl = 0 := by
    rw [polynomialAeval_30, map_prod]
    exact Finset.prod_eq_zero hmem (by rw [← Polynomial.aeval_algHom_apply]; exact minpoly.aeval ℚ _)
  have := congrArg φ honeImpl
  rw [map_mul, hφg, zero_mul, map_one] at this
  exact zero_ne_one this

end AbcStatement
