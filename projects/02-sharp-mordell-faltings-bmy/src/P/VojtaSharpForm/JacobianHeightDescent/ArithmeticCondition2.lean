module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition
public import P.VojtaSharpForm.JacobianHeightDescent.ResidualByPow

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial

namespace ArithmeticCondition_143

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def MatrixDerivationCondition (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma valuationLtOne_147 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma coeffValuation {F G : MvPolynomial (Fin c) Ω} (hF : MatrixDerivationCondition O F) (hG : MatrixDerivationCondition O G) :
    MatrixDerivationCondition O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma coeffSubEqAddNeg {F G : MvPolynomial (Fin c) Ω} (hF : MatrixDerivationCondition O F) (hG : MatrixDerivationCondition O G) :
    MatrixDerivationCondition O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma powBoundInProof_364 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, MatrixDerivationCondition O (F i)) : MatrixDerivationCondition O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact valuationLtOne_147 O _ _ fun i hi => h i hi α

private lemma valuationLtR {F G : MvPolynomial (Fin c) Ω} (hF : MatrixDerivationCondition O F) (hG : Integral O G) :
    MatrixDerivationCondition O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine valuationLtOne_147 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact valuationLtOne_17 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma isIntegralAdjoin_4 (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma mvPolynomialInProof_693 (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : MatrixDerivationCondition O (mvPolynomialInProof_343 b₀ b) := by
  classical
  refine coeffValuation O (fun α => ?_) (powBoundInProof_364 O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine valuationLtOne_17 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma isLocalRingEqZero_2 (G : MvPolynomial (Fin c) O) (h : MatrixDerivationCondition O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (valuationIffIsLocalRing_3 O _).1 this

end Small

private lemma aevalEqHomogeneousComponent {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma valuationLtOne_37 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (finiteIndexInProof_47 : Fin n → O) (optionEquivLeftInProof_2 maximalSubsetQ : Fin n → Fin c → O) (elimInProof_110 : Fin c → O)
    (isLocalRingResidue_5 : map (IsLocalRing.residue O) (∑ l, mvPolynomialInProof_343 0 (fun j => optionEquivLeftInProof_2 l j * maximalSubsetQ l j) *
      ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (finiteIndexInProof_47 k) (optionEquivLeftInProof_2 k)) = 0)
    (hκ : O.valuation (elimInProof_110 j₀ : Ω) = 1)
    (hValuationIdentity_2 : ∀ l ∈ S, finiteIndexInProof_47 l = 1 ∧ ∀ j, O.valuation ((optionEquivLeftInProof_2 l j : Ω) - elimInProof_110 j) < 1)
    (hTm : ∀ l ∉ S, (finiteIndexInProof_47 l = 1 ∧ ¬ ∀ j, O.valuation ((optionEquivLeftInProof_2 l j : Ω) - elimInProof_110 j) < 1) ∨
      (O.valuation (finiteIndexInProof_47 l : Ω) < 1 ∧ ∃ j, optionEquivLeftInProof_2 l j = -1)) :
    O.valuation (∑ l ∈ S, (maximalSubsetQ l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← valuationIffIsLocalRing_3]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (elimInProof_110 j₀) ≠ 0 := fun h => by
    have h1 := (valuationIffIsLocalRing_3 O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (mvPolynomialInProof_343 (finiteIndexInProof_47 l) (optionEquivLeftInProof_2 l)) =
      mvPolynomialInProof_343 1 (fun j => IsLocalRing.residue O (elimInProof_110 j)) := fun l hl => by
    rw [mvPolynomialIdentity_28, (hValuationIdentity_2 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((hValuationIdentity_2 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (mvPolynomialInProof_343 (finiteIndexInProof_47 l) (optionEquivLeftInProof_2 l)) = mvPolynomialInProof_343 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (elimInProof_110 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (finiteIndexInProof_47 l), fun j => IsLocalRing.residue O (optionEquivLeftInProof_2 l j), mvPolynomialIdentity_28 _ _ _,
      fun hallImpl => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, matrixMvPolynomial, h2⟩
    · refine h2 fun j => ?_
      have h3 := hallImpl j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := hallImpl matrixMvPolynomial
      rw [(valuationIffIsLocalRing_3 O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, mvPolynomialInProof_343 0 (fun j => IsLocalRing.residue O (optionEquivLeftInProof_2 l j * maximalSubsetQ l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (mvPolynomialInProof_343 (finiteIndexInProof_47 k) (optionEquivLeftInProof_2 k)) = 0 := by
    rw [← isLocalRingResidue_5, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, mvPolynomialIdentity_28, map_zero]
  have key := sumEqZero_17 (fun l => map (IsLocalRing.residue O) (mvPolynomialInProof_343 (finiteIndexInProof_47 l) (optionEquivLeftInProof_2 l)))
    (fun l j => IsLocalRing.residue O (optionEquivLeftInProof_2 l j * maximalSubsetQ l j)) S _ j₀ hκ' hS' hT' hsum
  have keyImpl : IsLocalRing.residue O (elimInProof_110 j₀) * IsLocalRing.residue O (∑ l ∈ S, maximalSubsetQ l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((hValuationIdentity_2 l hl).2 j₀)]
  have h := (valuationIffIsLocalRing_3 O _).2 ((mul_eq_zero.1 keyImpl).resolve_left hκ')
  rwa [show ((∑ l ∈ S, maximalSubsetQ l j₀ : O) : Ω) = ∑ l ∈ S, (maximalSubsetQ l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationSubringNeZeroUnitGermData O N)
  (D : Derivation ℚ Ω Ω)

private lemma valuationLtOne_165 {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (valuationAlgebraMap_5 : ∀ α, 𝒲.CondSuccCondition D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => yNeZero 𝒲 (hr j).1
  have hAevalEqBy_3 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (mulInvCancelOneMemMem 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have hDegreeOfNeZero : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have hMvPolynomialDivisibility : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (mulEqAdd_63 𝒲 ((hp l j).resolve_left h).1 (hAevalEqBy_3 j)).1
  have hSqImpl : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have hSO : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (hSqImpl l hl j).le
    simpa using O.add_mem _ _ h1 (hDegreeOfNeZero j)
  have hlam : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨matrixMvPolynomial, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l matrixMvPolynomial) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have hNeInProof : q l matrixMvPolynomial ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l matrixMvPolynomial ≠ 0 := fun h0 => hNeInProof (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l matrixMvPolynomial) := lt_trans zero_lt_one hgt
      refine ⟨q l matrixMvPolynomial, hMvPolynomialDivisibility l matrixMvPolynomial hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, matrixMvPolynomial, mul_inv_cancel₀ hNeInProof⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam lamInProof_126 lamInProof_125 lamInProof_131 hLamLeOne coeffAdd_2 using hlam
  have hLamNonneg_2 : ∀ l, lam l ≠ 0 := fun l => yNeZero 𝒲 (lamInProof_126 l)
  have hLamIdentity_33 : ∀ l ∈ S, lam l = 1 := fun l hl => hLamLeOne l (hSO l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have haO : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨bbImpl, hbbImpl⟩ : ∃ bbImpl : Fin n → Fin c → Ω, bbImpl = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have hLamIdentity_70 : ∀ l j, bbImpl l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [hbbImpl]
  have hNegMemIdentity_3 : ∀ l j, bbImpl l j ∈ O := fun l j => by rw [hLamIdentity_70]; exact O.neg_mem _ (lamInProof_131 l j)
  let idealMvPolynomial_2 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvPolynomialInProof_343 ⟨(lam l)⁻¹, lamInProof_125 l⟩ (fun j => ⟨bbImpl l j, hNegMemIdentity_3 l j⟩)
  let mvPolynomialInProof_1028 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvPolynomialInProof_343 0 (fun j => ⟨bbImpl l j, hNegMemIdentity_3 l j⟩ * ⟨a l j, haO l j⟩)
  have hSubtypeEqMvPolynomial : ∀ l, map O.subtype (idealMvPolynomial_2 l) = mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) := fun l => by
    simp only [idealMvPolynomial_2, mvPolynomialIdentity_28]; rfl
  have hCastRingHomEqPolynomial : ∀ l, map O.subtype (mvPolynomialInProof_1028 l) = mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j) := fun l => by
    simp only [mvPolynomialInProof_1028, mvPolynomialIdentity_28, map_zero, map_mul]; rfl
  have hIntervalIntegrableEqBy : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k)) := fun s => by
    have : ∏ k ∈ s, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k) = map O.subtype (∏ k ∈ s, idealMvPolynomial_2 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (hSubtypeEqMvPolynomial k).symm
    rw [this]; exact isIntegralAdjoin_4 O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, MatrixDerivationCondition O (residualByPow D ρ (mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) +
      C (κ l) * mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) -
      mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j)) := by
    intro l
    rw [residualByPowEqMvPolynomial, mvPolynomialIdentity_186]
    refine mvPolynomialInProof_693 O _ _ ?_ fun j => ?_
    · have hCoeffAdd := mulInvCancelOneMemMem 𝒲 (lamInProof_126 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-cMulXEqMonomial_2 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [unfoldAbsurdEq 𝒲 (lamInProof_126 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [hLamNonneg_2 l]
        ring
      rw [e]
      refine valuationLtOne_68 𝒲 (lamInProof_125 l) hCoeffAdd.1 _ ?_
      rw [map_neg, hCoeffAdd.2]
      rfl
    · by_cases h0 : p l j = 0
      · have hb0Impl : bbImpl l j = 0 := by rw [hLamIdentity_70, hqv, h0]; simp
        simp [hb0Impl]
      · have hPLeSqrt := ((hp l j).resolve_left h0).1
        have h1 := mulEqAdd_63 𝒲 hPLeSqrt (mulInvCancelOneMemMem 𝒲 (hr j).1).1
        have h2 := mulEqAdd_63 𝒲 h1.1 (mulInvCancelOneMemMem 𝒲 (lamInProof_126 l)).1
        have h3 := mulEqAdd_63 𝒲 (valueEqZero_449 𝒲).1 h2.1
        have hbe : bbImpl l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [hLamIdentity_70, hqv]; ring
        have hBDvdH : bbImpl l j ∈ 𝒲.H ∧
            isLocalRingResidueField_3 𝒲 (bbImpl l j) =
              isLocalRingResidueField_3 𝒲 (p l j) - isLocalRingResidueField_3 𝒲 (r j) - isLocalRingResidueField_3 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (valueEqZero_449 𝒲).2, (mulInvCancelOneMemMem 𝒲 (hr j).1).2,
            (mulInvCancelOneMemMem 𝒲 (lamInProof_126 l)).2]
          ring
        have e : D (bbImpl l j) + ρ j * bbImpl l j + κ l * bbImpl l j - bbImpl l j * a l j =
            bbImpl l j * ((cMulXEqMonomial_2 𝒲 (p l j) - cMulXEqMonomial_2 𝒲 (r j) - cMulXEqMonomial_2 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [unfoldAbsurdEq 𝒲 hPLeSqrt, unfoldAbsurdEq 𝒲 (hr j).1, unfoldAbsurdEq 𝒲 (lamInProof_126 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, hLamNonneg_2 l]
          ring
        rw [e]
        refine valuationLtOne_68 𝒲 (hNegMemIdentity_3 l j) hBDvdH.1 _ ?_
        rw [map_sub, map_sub, hBDvdH.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have hLogIdentity_74 : ∀ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, mvPolynomialInProof_343, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, hLamIdentity_70, hqv, map_neg]
    ring
  have hQ : ∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hLogIdentity_74 l
  have hB : MatrixDerivationCondition O (residualByPow D ρ (∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) +
      C (∑ l, κ l) * ∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) := by
    intro α
    have hOneBound_27 := hIntervalIntegrableEqBy Finset.univ α
    have hcoeff : (∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, aevalEqHomogeneousComponent]
    rw [coeff_add', residualByPowEqCoeff, coeff_C_mul, hcoeff]
    rw [hcoeff] at hOneBound_27
    have hnα := valuationAlgebraMap_5 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, hCoeffAdd_2⟩
    · rw [he]; simp
    have hu := prodEqSum_15 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (mulInvCancelOneMemMem 𝒲 (lamInProof_126 l)).1
    have hs := prodEqSum_15 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (powEqMul_34 𝒲 (hAevalEqBy_3 j) _).1
    have constantZeroNumberField := mulEqAdd_63 𝒲 hs.1 heH
    have hc := mulEqAdd_63 𝒲 hu.1 constantZeroNumberField.1
    have hu0 := yNeZero 𝒲 hu.1
    have hs0 := yNeZero 𝒲 hs.1
    have he0 := yNeZero 𝒲 heH
    have hc0 := yNeZero 𝒲 hc.1
    have hValuationEqOne : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [prodEqSum_12 D _ _ fun l _ => inv_ne_zero (hLamNonneg_2 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => derivationLeibnizInvEq_2 D (hLamNonneg_2 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [prodEqSum_12 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [powEqMul_15 D (inv_ne_zero (hr0 j)), derivationLeibnizInvEq_2 D (hr0 j)]
      ring
    have hDrestrict := mulEqAdd_11 D hu0 (mul_ne_zero hs0 he0)
    rw [mulEqAdd_11 D hs0 he0, hValuationEqOne, hDs] at hDrestrict
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have hLamIdentity_13 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← hDrestrict]; field_simp
    have hwt : cMulXEqMonomial ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [cMulXEqMonomial, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let MatrixGeneralPositionCondition : O := cMulXEqMonomial_2 𝒲 (P.coeff α) - ∑ j, (α j : O) * cMulXEqMonomial_2 𝒲 (r j) - ∑ l, cMulXEqMonomial_2 𝒲 (lam l)
    have isOpenInProof_32 : (MatrixGeneralPositionCondition : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [MatrixGeneralPositionCondition]
      push_cast
      rw [unfoldAbsurdEq 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [unfoldAbsurdEq 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => unfoldAbsurdEq 𝒲 (lamInProof_126 l)
    have e : D cc + cMulXEqMonomial ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * MatrixGeneralPositionCondition := by
      rw [hLamIdentity_13, hwt, hκs, isOpenInProof_32]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (valuationLtOne_17 O ((O.valuation_le_one_iff _).2 hOneBound_27) hCoeffAdd_2) ?_
    refine valuationLtOne_68 𝒲 hOneBound_27 hc.1 MatrixGeneralPositionCondition ?_
    rw [hc.2, constantZeroNumberField.2, hu.2, hs.2]
    simp only [MatrixGeneralPositionCondition, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, isLocalRingResidueField_3 𝒲 (lam l)⁻¹ = -∑ l, isLocalRingResidueField_3 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (mulInvCancelOneMemMem 𝒲 (lamInProof_126 l)).2
    have h2 : ∑ j, isLocalRingResidueField_3 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * isLocalRingResidueField_3 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(powEqMul_34 𝒲 (hAevalEqBy_3 j) _).2, (mulInvCancelOneMemMem 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [isLocalRingResidueField_3]
    ring
  have hF : MatrixDerivationCondition O (∑ l, mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k)) := by
    have hUnivIdentity_20 := residualByPowIdentity_2 D ρ Finset.univ (fun l => mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l))
    have hValueNonneg_126 : C (∑ l, κ l) * ∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) =
        ∑ l, (C (κ l) * mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) *
        ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k))
          (Finset.mem_univ l)]
    have e : ∑ l, mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k) =
        (residualByPow D ρ (∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) + C (∑ l, κ l) * ∏ l, mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) -
        ∑ l, (residualByPow D ρ (mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l)) + C (κ l) * mvPolynomialInProof_343 (lam l)⁻¹ (bbImpl l) -
          mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k) := by
      rw [hUnivIdentity_20, hValueNonneg_126, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact coeffSubEqAddNeg O hB (powBoundInProof_364 O _ _ fun l _ => valuationLtR O (hA l) (hIntervalIntegrableEqBy _))
  have isLocalRingResidue_5 : map (IsLocalRing.residue O) (∑ l, mvPolynomialInProof_1028 l * ∏ k ∈ Finset.univ.erase l, idealMvPolynomial_2 k) = 0 := by
    refine isLocalRingEqZero_2 O _ ?_
    have : map O.subtype (∑ l, mvPolynomialInProof_1028 l * ∏ k ∈ Finset.univ.erase l, idealMvPolynomial_2 k) =
        ∑ l, mvPolynomialInProof_343 0 (fun j => bbImpl l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, mvPolynomialInProof_343 (lam k)⁻¹ (bbImpl k) := by
      simp only [map_sum, map_mul, map_prod, hSubtypeEqMvPolynomial, hCastRingHomEqPolynomial]
    rw [this]
    exact hF
  have hfin := valuationLtOne_37 S j₀ (fun l => ⟨(lam l)⁻¹, lamInProof_125 l⟩) (fun l j => ⟨bbImpl l j, hNegMemIdentity_3 l j⟩)
    (fun l j => ⟨a l j, haO l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (hDegreeOfNeZero j)⟩) isLocalRingResidue_5 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := hSqImpl l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [hLamIdentity_33 l hl]), fun j => ?_⟩
    change O.valuation (bbImpl l j - -(q i j)) < 1
    rw [hLamIdentity_70, hLamIdentity_33 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact hSqImpl l hl j
  · intro l hl
    rcases coeffAdd_2 l with h1 | ⟨hsmImpl, matrixMvPolynomial, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun hallImpl => hl ((hS l).2 fun j => ?_)⟩
      have h2 := hallImpl j
      change O.valuation (bbImpl l j - -(q i j)) < 1 at h2
      rw [hLamIdentity_70, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨hsmImpl, matrixMvPolynomial, Subtype.ext (by change bbImpl l matrixMvPolynomial = -1; rw [hLamIdentity_70, hjm])⟩

end Main

end ArithmeticCondition_143

open ArithmeticCondition_143 in
theorem arithmeticCondition_47 : ArithmeticCondition_143 := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi valuationAlgebraMap_5
  exact valuationLtOne_165 𝒲 D p r i j₀ _ hp hr hi valuationAlgebraMap_5 fun l => by simp

end Arithmetic.V.SharpForm
