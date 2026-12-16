module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.InlInr

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsTotalDegreeMonomialTheory
open MvPolynomial Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory

section relationsInProof_3

variable {G : ℕ → ℕ}

theorem bStrictBound_2 (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (bStrictBound_2 hG b).le) h b

theorem bLePow (hG : ValuationCondition G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (bStrictBound_2 hG _))

theorem xLePow_4 (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG h b)

theorem addLePow_49 (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem add_memInProof (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).1

theorem mulLeMax (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.1

theorem derivIdealSheafIterate_pow_le (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.2

theorem factorialLeExp (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (addLePow_49 hG hx hx).2.2

theorem powBoundInProof_4 (hG : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem powLeJump_2 (hG : ValuationCondition G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump G b :=
  powBoundInProof_6 hG (hi.trans (bLePow hG 99 b)) b

end relationsInProof_3

section Norms

variable {σ τ : Type*}

def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff_3 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_3 support_add,
    supportCoeffEqCoeff_3 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem supportCoeffIdentity_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg]

theorem supportCoeffBound_22 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P - Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  rw [sub_eq_add_neg, ← supportCoeffIdentity_2 Q]
  exact supportCoeffBound_6 P (-Q)

theorem supportCoeffBound_4 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) :=
  Finset.le_sum_of_subadditive supportCoeff_2 (by simp [supportCoeff_2]) supportCoeffBound_6 s f

theorem supportCoeffLeNatAbs_3 (a : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_3 support_monomial_subset]
  simp [coeff_monomial]

theorem supportCoeffLeNatAbs_5 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (monomial a c * Q) ≤ c.natAbs * supportCoeff_2 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact supportCoeffLeNatAbs_3 _ _

theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (supportCoeffBound_4 _ _).trans ((Finset.sum_le_sum fun a _ =>
    supportCoeffLeNatAbs_5 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem supportCoeffBound_11 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f P) ≤ supportCoeff_2 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact supportCoeffLeNatAbs_3 _ _

theorem supportCoeffLeOne (i : σ) (m : ℕ) : supportCoeff_2 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact supportCoeffLeNatAbs_3 _ _

theorem supportCoeffLeOne_2 (i : σ) : supportCoeff_2 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using supportCoeffLeOne i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (haE : a + E ≤ g)
    (hκ : κ ≤ g) (hmonImpl : ∀ i, (mon i).degree = κ) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    Bounded (g + 1) (mvPolynomialInProof_71 den num e u a E mon q) := by
  have hpowImpl : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hDerivativeIdentity_3 : ∀ v, (X v : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have hValuePos_32 : ∀ v, supportCoeff_2 (X v : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) ≤ 1 := supportCoeffLeOne_2
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, Bounded g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ ArithmeticCarrier_2 α β μ) P).totalDegree ≤ g ∧
      supportCoeff_2 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ ArithmeticCarrier_2 α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (supportCoeffBound_11 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ ArithmeticCarrier_2 α β μ, (X v : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ).totalDegree = 1 ∧
      supportCoeff_2 (X v : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) ≤ 1 := fun v => ⟨hDerivativeIdentity_3 v, hValuePos_32 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71]
    obtain ⟨d2, n2Impl⟩ := hrd (num l) (hnum l)
    obtain ⟨derivationRatFunc_2, casesZero⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)
      omega
    · have h1 := (supportCoeffBound_8 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 casesZero)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨hAlgebraMapEqHd, hNeZeroIffDistinct⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, n2Impl⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [mvPolynomialInProof_71]
      refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (supportCoeffBound_8
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [mvPolynomialInProof_71]
      refine ⟨(totalDegree_sub _ _).trans ?_, (supportCoeffBound_22 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ ArithmeticCarrier_2 α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ ArithmeticCarrier_2 α β μ) E
        omega
      · have h1 := (supportCoeffBound_8
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (supportCoeffLeOne _ a) (supportCoeffLeOne _ E))
        omega
  · simp only [mvPolynomialInProof_71]
    set finsuppAntidiagIffDegree : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have zilberPinkConjectureEqToL : finsuppAntidiagIffDegree.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (hmonImpl i).le
    have nm : supportCoeff_2 finsuppAntidiagIffDegree ≤ 1 := (supportCoeffBound_11 _ _).trans (supportCoeffLeNatAbs_3 _ _)
    set x₁ : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := hDerivativeIdentity_3 _
    have e2 : x₂.totalDegree = 1 := hDerivativeIdentity_3 _
    have e3Impl : x₃.totalDegree = 1 := hDerivativeIdentity_3 _
    have e4 : x₄.totalDegree = 1 := hDerivativeIdentity_3 _
    have f1 : supportCoeff_2 x₁ ≤ 1 := hValuePos_32 _
    have f2 : supportCoeff_2 x₂ ≤ 1 := hValuePos_32 _
    have f3Impl : supportCoeff_2 x₃ ≤ 1 := hValuePos_32 _
    have f4 : supportCoeff_2 x₄ ≤ 1 := hValuePos_32 _
    refine ⟨(totalDegree_sub x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_,
      (supportCoeffBound_22 x₁ (x₂ * finsuppAntidiagIffDegree + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have := totalDegree_mul x₂ finsuppAntidiagIffDegree
      have := totalDegree_mul x₃ x₄
      omega
    · have := supportCoeffBound_6 (x₂ * finsuppAntidiagIffDegree) (x₃ * x₄)
      have h1 := (supportCoeffBound_8 x₂ finsuppAntidiagIffDegree).trans (Nat.mul_le_mul f2 nm)
      have h2 := (supportCoeffBound_8 x₃ x₄).trans (Nat.mul_le_mul f3Impl f4)
      omega

end Relations

abbrev DegreeCarrier_2 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem cardBound_64 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem rangeLeMul_2 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have hWEqPolynomial : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have hgeom : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, hgeom]
        ring

end Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsTotalDegreeMonomialTheory
