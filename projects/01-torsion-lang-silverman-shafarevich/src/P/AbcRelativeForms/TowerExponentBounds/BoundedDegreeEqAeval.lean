import P.AbcRelativeForms.TowerExponentBounds.Tangent
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.WittVectorMethod.NumberFieldSide

theorem renameIdentity_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P - Q) ≤ supportCoeff P + supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffIdentity])

theorem mvPolynomialInProof_78 {σ : Type} (n : σ) : MatrixDerivationCondition 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, supportCoeffLeNatAbs]
  norm_num

theorem mvPolynomialInProof_523 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : MatrixDerivationCondition 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [X, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
  norm_num
  omega

theorem aevalLeSupportCoeff {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, MatrixDerivationCondition 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded b P) :
    (aeval Φ P).totalDegree ≤ b ∧ supportCoeff (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aevalLeSum Φ hΦ m _).1.trans (hm m hm'))
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aevalLeSum Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem coordInProof_12 (l : Fin d) : MatrixDerivationCondition 2 1 (coordImpl 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl]
    exact mvPolynomialInProof_78 _
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨l, h⟩, mvPolynomialInProof_197]
    exact mvPolynomialInProof_523 _ (shiftLeOne a l)

theorem elimGtInl (m : 𝓛.γ ⊕ Fin d) :
    MatrixDerivationCondition 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordImpl 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvPolynomialInProof_78 _
  · have h := coordInProof_12 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, renameIdentity_3 Sum.inr_injective]; exact h.2⟩

theorem liftLeSupportCoeff {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ supportCoeff (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aevalLeSupportCoeff _ (elimGtInl 𝓛 a ξ) hP

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded b P) : Bounded b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (renameIdentity_3 hf P).trans_le hP.2⟩

theorem boundedDegreeMatrixCard {g e : ℕ} (hg : 𝓛.CardNatAbsCondition g) (equivFinInProof_5 : e ≤ g) (hξ : ∀ i, Bounded e (ξ i)) (δ : VariantsImpl 𝓛 a ξ) :
    Bounded (2 * g + 1) (matrixCard 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := liftLeSupportCoeff 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [matrixCard, mvPolynomialInProof_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs, supportCoeffEqOne]
    omega
  · have h := liftLeSupportCoeff 𝓛 a ξ (boundedDegreeRename Sum.inr_injective (hξ z.1))
    rw [matrixCard, mvPolynomialInProof_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs]
    have := (h.2.trans (h2 e equivFinInProof_5))
    simp only [Int.natAbs_one]
    omega

theorem supportMatrix_2 {g e : ℕ} (hg : 𝓛.CardNatAbsCondition g) (equivFinInProof_5 : e ≤ g) (hξ : ∀ i, Bounded e (ξ i)) :
    (supportMatrix 𝓛 a ξ).CardNatAbsCondition (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [supportMatrix], by simp [supportMatrix]⟩,
    fun j => boundedDegreeMatrixCard 𝓛 a ξ hg equivFinInProof_5 hξ (cardOnePoint_2 𝓛 a ξ j)⟩

theorem boundedDegreeEqAeval_2 {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded e (ξ i)) (l : ArithmeticRelativeFormCarrier 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ valuationIdentity_4 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [valuationIdentity_4]⟩
    have := (mvPolynomialInProof_78 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [valuationIdentity_4, Sum.elim_inr]
    rcases cardOnePoint_2 𝓛 a ξ j with u | _ | z
    · have hs := mvPolynomialInProof_523 u.1 (t := -shift a u.1) (by simpa using shiftLeOne a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [variantsInProof_2]
    · exact ⟨1, ⟨by simp, by rw [← supportCoeff, supportCoeffEqOne]; exact Nat.one_le_two_pow⟩, by simp [variantsInProof_2]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
