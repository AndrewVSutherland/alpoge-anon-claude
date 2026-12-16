module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.ParameterDependence.Sized
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory
open Fintype (card)

namespace GuardFinsetProdTheory

section PairFilterLogUpdateCommData
variable {ν : Type}

theorem sizedMembership_2 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, SizedImpl d b (f i)) : SizedImpl (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Bounded 0 (1 : MvPolynomial ν ℤ) := by
      simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using sizedPolynomial h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := sizedInProof_3 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact sizedInProof h (by ring_nf; omega) (by ring_nf; omega)

theorem sizedInProof_30 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : SizedImpl d b F) (k : ℕ) :
    SizedImpl (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := sizedMembership_2 (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem sizedMemMvPolynomial {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, SizedImpl d b (M i)) :
    SizedImpl d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show MvPolynomialBoundedDegreeCondition.supportCoeff _ ≤ _
    refine (MvPolynomialBoundedDegreeCondition.supportCoeffBound _ _).trans ?_
    calc ∑ i ∈ s, MvPolynomialBoundedDegreeCondition.supportCoeff (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (MvPolynomialBoundedDegreeCondition.supportCoeffBound_2 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', MvPolynomialBoundedDegreeCondition.supportCoeffLeNatAbs]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem sizedMvPolynomial_5 {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : SizedImpl d b F) (f : ν → ν') :
    SizedImpl d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hF.2 k) f⟩

end PairFilterLogUpdateCommData

section FieldCharZeroCharZeroData
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem regularIffCoeff {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.RegularImpl c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [FieldCharZeroCharZeroData.RegularImpl, FieldCharZeroCharZeroData.coordImpl, guard, evalDerivation, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem valueNeZero_418 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : evalDerivation c t ϑ (guard 𝒮) ≠ 0) : evalDerivation c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, evalDerivation, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def domainGtForm (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem mvPolynomialIdentity_73 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : evalDerivation c t ϑ 𝒮.B ≠ 0) :
    evalDerivation c t ϑ (domainGtForm 𝒮 P g) = MvPolynomial.aeval (𝒮.coordImpl c t ϑ) P * evalDerivation c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [domainGtForm, evalDerivation, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdegImpl : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdegImpl ⊢
  simp only [evalDerivation] at hB
  simp only [FieldCharZeroCharZeroData.coordImpl, evalDerivation, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB hdegImpl]
  simp [derivationInProof_2]
  field_simp

def mvPolynomialInProof_715 (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem mvPolynomialEqInl_5 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    evalDerivation c t ϑ (mvPolynomialInProof_715 𝒮 e j) = evalDerivation c t ϑ (𝒮.A (.inl (e j))) - t j * evalDerivation c t ϑ 𝒮.B := by
  simp [mvPolynomialInProof_715, evalDerivation, derivationInProof_2]

def mvPolynomialEmpty_3 (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem elimIdentity_94 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    evalDerivation (Sum.elim c Empty.elim) t ϑ (mvPolynomialEmpty_3 F) = evalDerivation c t ϑ F := by
  unfold evalDerivation mvPolynomialEmpty_3
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [derivationInProof_2]
  · rcases i with i | i <;> simp [derivationInProof_2]

end FieldCharZeroCharZeroData

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem sizedCard_5 {g : ℕ} (hW : SizedImpl g g 𝒮.W) (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l)) :
    SizedImpl (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := sizedInProof_3 (sizedDerivative hW)
    (sizedMembership_2 Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => sizedInProof_3 (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem sizedCard_4 {g : ℕ} (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : Bounded g P) :
    SizedImpl ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (domainGtForm 𝒮 P g) := by
  refine sizedMemMvPolynomial _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (MvPolynomialBoundedDegreeCondition.totalDegreeBound P hα l).trans hP.1
  have hprodImpl := sizedMembership_2 Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    sizedInProof (sizedInProof_30 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have hpowImpl := sizedInProof (sizedInProof_30 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := sizedInProof_3 hprodImpl hpowImpl
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sizedMvPolynomial_4 {g : ℕ} (hB : SizedImpl g g 𝒮.B) (hA : ∀ l, SizedImpl g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    SizedImpl g (g + 3) (mvPolynomialInProof_715 𝒮 e j) := by
  have hX : SizedImpl 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    sizedPolynomial (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
  have h := sizedInProof_3 hX hB
  exact sizedInProof_6 (sizedInProof (hA _) le_rfl (by omega)) (sizedInProof h (by omega) (by omega))

theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have expInProof_148 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ expInProof_148
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ arithmeticInProof a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end GuardFinsetProdTheory

open GuardFinsetProdTheory in
theorem hWSized : MvPolynomialCardCondition_36 := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : SizedImpl g g 𝒮.W := hW
  have hB' : SizedImpl g g 𝒮.B := hB
  have hA' : ∀ l, SizedImpl g g (𝒮.A l) := hA
  set x := a + g + 2 with hxdef
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have toIntegerInProof : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => mvPolynomialEmpty_3 (guard 𝒮),
    Sum.elim (fun i => mvPolynomialEmpty_3 (domainGtForm 𝒮 (ρ i) g)) (fun j => mvPolynomialEmpty_3 (mvPolynomialInProof_715 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine sizedInProof (sizedMvPolynomial_5 (sizedCard_5 𝒮 hW' hB' hA') _) (powBoundInProof_50 hG g ?_) (powBoundInProof_50 hG g ?_)
    · rw [← hxdef, toIntegerInProof]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← hxdef, toIntegerInProof]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine sizedInProof (sizedMvPolynomial_5 (sizedCard_4 𝒮 hB' hA' (hρ i)) _) (powBoundInProof_50 hG g ?_)
        (powBoundInProof_50 hG g ?_)
      · rw [← hxdef, toIntegerInProof]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← hxdef, toIntegerInProof]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine sizedInProof (sizedMvPolynomial_5 (sizedMvPolynomial_4 𝒮 hB' hA' e j) _) (powBoundInProof_50 hG g ?_)
        (powBoundInProof_50 hG g ?_)
      · rw [← hxdef, toIntegerInProof]; nlinarith
      · rw [← hxdef, toIntegerInProof]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j hPolynomialGtAlgebraMap hD
      rw [elimIdentity_94] at hD
      obtain ⟨kInProof, ht⟩ := h ((regularIffCoeff 𝒮 c t ϑ).2 ⟨hPolynomialGtAlgebraMap, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [elimIdentity_94, mvPolynomialIdentity_73 𝒮 c t ϑ _ (hρ i).1 (valueNeZero_418 𝒮 (.inr i) hD), kInProof i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [elimIdentity_94, mvPolynomialEqInl_5]
        have hB0 := valueNeZero_418 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [FieldCharZeroCharZeroData.coordImpl] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨hPolynomialGtAlgebraMap, hD⟩ := (regularIffCoeff 𝒮 c t ϑ).1 hreg
      have hD' : evalDerivation (Sum.elim c Empty.elim) t ϑ (mvPolynomialEmpty_3 (guard 𝒮)) ≠ 0 := by rwa [elimIdentity_94]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := valueNeZero_418 𝒮 (.inr i) hD
        have h2 := h (.inl i) hPolynomialGtAlgebraMap hD'
        simp only [Sum.elim_inl] at h2
        rw [elimIdentity_94, mvPolynomialIdentity_73 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := valueNeZero_418 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) hPolynomialGtAlgebraMap hD'
        simp only [Sum.elim_inr] at h2
        rw [elimIdentity_94, mvPolynomialEqInl_5, sub_eq_zero] at h2
        simp only [FieldCharZeroCharZeroData.coordImpl]
        rw [div_eq_iff hB0, h2]
end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
