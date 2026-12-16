import P.EffectiveVojtaInequality.DegreeOneCharPStep.InlInr
import P.AbcPolynomialMethod.NumberFieldAbcTriples.NumberFieldMaxCondition
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
import P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

namespace ExplicitBounds.EffectiveFormSteps.RelationsTotalDegreeMonomialTheory

open Arithmetic Arithmetic.V
open MvPolynomial Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory

section relationsInProof_3

variable {G : ℕ → ℕ}

theorem bStrictBound_2 (hG : EffectiveForm.ValuationCondition G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem powBoundInProof_6 (hG : EffectiveForm.ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (bStrictBound_2 hG b).le) h b

theorem bLePow (hG : EffectiveForm.ValuationCondition G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (bStrictBound_2 hG _))

theorem xLePow_4 (hG : EffectiveForm.ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG h b)

theorem addLePow_49 (hG : EffectiveForm.ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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

theorem add_memInProof (hG : EffectiveForm.ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).1

theorem mulLeMax (hG : EffectiveForm.ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.1

theorem derivIdealSheafIterate_pow_le (hG : EffectiveForm.ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (addLePow_49 hG (xLePow_4 hG hx (le_max_left i j))
    (xLePow_4 hG hy (le_max_right i j))).2.2

theorem factorialLeExp (hG : EffectiveForm.ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (addLePow_49 hG hx hx).2.2

theorem powBoundInProof_4 (hG : EffectiveForm.ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem powLeJump_2 (hG : EffectiveForm.ValuationCondition G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ EffectiveForm.jump G b :=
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

section PairFilterLogUpdateCommData

variable {ν : Type*}

private theorem totalDegreeLeSupportCoeff_8 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ supportCoeff_2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ supportCoeff_2 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ supportCoeff_2 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (supportCoeffBound_8 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem totalDegreeLeMax_2 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ supportCoeff_2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ supportCoeff_2 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ supportCoeff_2 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (supportCoeffBound_6 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem totalDegreeLeMax_3 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ supportCoeff_2 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ supportCoeff_2 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ supportCoeff_2 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (supportCoeffBound_22 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mvPolynomialLeSupportCoeff_9 (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ supportCoeff_2 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, supportCoeffLeOne i m⟩

private theorem mvPolynomialLeSupportCoeff_6 (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ supportCoeff_2 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using mvPolynomialLeSupportCoeff_9 i 1

private theorem renameLeSupportCoeff_3 {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ supportCoeff_2 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ supportCoeff_2 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_11 f P).trans hP.2⟩

end PairFilterLogUpdateCommData

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem effectiveFormBoundedDegree_8 {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ supportCoeff_2 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : EffectiveForm.Bounded g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (haE : a + E ≤ g)
    (hκ : κ ≤ g) (hmonImpl : ∀ i, (mon i).degree = κ) (hden : EffectiveForm.Bounded g den)
    (hnum : ∀ l, EffectiveForm.Bounded g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    EffectiveForm.Bounded (g + 1) (mvPolynomialInProof_71 den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have hpowImpl : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      supportCoeff_2 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (hmonImpl i).le, supportCoeffLeNatAbs_3 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact effectiveFormBoundedDegree_8 (totalDegreeLeMax_3 (totalDegreeLeSupportCoeff_8 (renameLeSupportCoeff_3 _ hden) (mvPolynomialLeSupportCoeff_6 _))
      (renameLeSupportCoeff_3 _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact effectiveFormBoundedDegree_8 (totalDegreeLeMax_3 (mvPolynomialLeSupportCoeff_6 _) (totalDegreeLeSupportCoeff_8 (mvPolynomialLeSupportCoeff_6 _)
        (renameLeSupportCoeff_3 _ hden))) (by omega) (by omega)
    · exact effectiveFormBoundedDegree_8 (totalDegreeLeMax_3 (mvPolynomialLeSupportCoeff_6 _) (totalDegreeLeSupportCoeff_8 (mvPolynomialLeSupportCoeff_9 _ a)
        (mvPolynomialLeSupportCoeff_9 _ E))) (by omega) (by omega)
  · exact effectiveFormBoundedDegree_8 (totalDegreeLeMax_3 (mvPolynomialLeSupportCoeff_6 _) (totalDegreeLeMax_2
      (totalDegreeLeSupportCoeff_8 (mvPolynomialLeSupportCoeff_6 _) (renameLeSupportCoeff_3 _ (hmo i))) (totalDegreeLeSupportCoeff_8 (mvPolynomialLeSupportCoeff_6 _) (mvPolynomialLeSupportCoeff_6 _))))
      (by omega) (by omega)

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

section Balancing

open _root_.NumberField Module

theorem uNeIdeal (finrankCastPos : AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldIdealCondition_4) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      modularFormCard.varLocalHeight (ζ * D) ≤ modularFormCard.varLocalHeight D + 2 * finrank ℚ F * modularFormCard.logDiscr F ∧
      finrank ℚ F * (modularFormCard.varLocalHeight D - 2 * finrank ℚ F * modularFormCard.logDiscr F) ≤
        Arithmetic.intLogHeight (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hSubEqD, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => modularFormCard.varLocalHeight D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmult,
      ← AbcToolkit.AlgOfSizeQuotOfSizeCondition.normEqInfinitePlace_2 D hD]
    have := AbcToolkit.AlgOfSizeQuotOfSizeCondition.normLeFinrank D
    linarith
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := finrankCastPos F ⊤ top_ne_bot t hsum
  have hOneLeLogDiscr : 1 ≤ modularFormCard.logDiscr F := oneLeArithmetic F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have differentiableOnEqExp : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      modularFormCard.varLocalHeight D - 2 * d * modularFormCard.logDiscr F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ modularFormCard.varLocalHeight D + 2 * d * modularFormCard.logDiscr F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [differentiableOnEqExp]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have hPolynomialNeFindSpec : ζ * D ≠ 0 := mul_ne_zero hValueNonneg_2 hD
  refine ⟨ζ, hValueNonneg_2, ?_, ?_⟩
  · have hL : 0 ≤ modularFormCard.varLocalHeight D + 2 * d * modularFormCard.logDiscr F := by
      have := arithmeticNonneg D
      positivity
    refine (AbcToolkit.AlgOfSizeQuotOfSizeCondition.infinitePlaceIff _ hL).mpr fun w => ?_
    have hMulDistinct_11 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hPolynomialNeFindSpec
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr hMulDistinct_11)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [AbcToolkit.AlgOfSizeQuotOfSizeCondition.normEqInfinitePlace_2 _ hPolynomialNeFindSpec]
    calc d * (modularFormCard.varLocalHeight D - 2 * d * modularFormCard.logDiscr F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (modularFormCard.varLocalHeight D - 2 * d * modularFormCard.logDiscr F) := by
          rw [← Finset.sum_mul, hmult]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem oneLeLog_12 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end ExplicitBounds.EffectiveFormSteps.RelationsTotalDegreeMonomialTheory
