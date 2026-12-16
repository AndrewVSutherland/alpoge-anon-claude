import P.EffectiveLogDerivatives.TangentVectorBounds.DenBind

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial Arithmetic.V.EffectiveForm

namespace DataImpl

variable {ι κ μ ν F : Type} [Field F] (D : DataImpl ι κ μ ν F)

def evalEqZero (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [ackBound, den, ha, hb]⟩

def natDegreeIdentity (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [ackBound, den, hk, hb]⟩

theorem ackBoundDenEq (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.evalEqZero a b ha hb) = D.y a / D.y b := by
  simp [x, evalEqZero, ackBound, den]

theorem aevalIdentity_850 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.natDegreeIdentity j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, natDegreeIdentity, ackBound, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c)) {g : ℕ}
  (V : D.T → F) (hV : DerivationPderivCondition g D.x V) (hrel : ∀ l, Bounded g (D.rel l))
include hom hV hrel

theorem powIdentity_630 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.evalEqZero a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.tangentImpl hom V hV hrel (D.evalEqZero a b ha hb)
  rw [show (D.evalEqZero a b ha hb).1 = .inl (a, b) from rfl, show D.ackBound (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, mvPolynomialIdentity_109, mvPolynomialIdentity_109, aeval_X, aeval_X] at h
  exact h

theorem aevalIdentity_630 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.natDegreeIdentity j k b hk hb) / D.x (D.natDegreeIdentity j k b hk hb) =
      differentiableOnGtFderiv D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.tangentImpl hom V hV hrel (D.natDegreeIdentity j k b hk hb)
  rw [show (D.natDegreeIdentity j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.ackBound (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := powIdentity_363 D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.aevalIdentity_850, h]
  field_simp

theorem valuationEqZero_2 : D.valuationInProof_2 V D.b₀ = 0 := by
  have h := D.powIdentity_630 hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.valuationEqMatrixIdentity_2 V _ D.hb₀]
  have e : D.matrixIdentity_3 D.b₀ D.hb₀ = D.evalEqZero D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem comapEqValuation (hNeInProof : ∃ a, D.valuationInProof_2 V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((logMax_3 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          logMax_3 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set S2Impl : κ → F := fun j => differentiableOnGtFderiv D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : logMax_3 w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (S2Impl j)) := rfl
  have hv0Impl : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.valuationInProof_2 V D.b₀ = 0
    rw [D.valuationEqZero_2 hom V hV hrel, mul_zero]
  have hValuationEqOne_3 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.valuationInProof_2 V a = 0
    rw [D.valuationEqZero_5 V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra hallImpl
    push_neg at hallImpl
    obtain ⟨a, ha⟩ := hNeInProof
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := hallImpl a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have cardFactorial := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -cardFactorial + D.y b * hv0Impl
    have hPadicValIntIdentity_3 : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have isNonarchimedeanFactorial := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination isNonarchimedeanFactorial + D.y a * hPadicValIntIdentity_3
    have hPadicValIntIdentity_2 : D.y D.b₀ * D.valuationInProof_2 V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp hPadicValIntIdentity_2).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (S2Impl j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have hIsRatBound : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => hIsRatBound (by simp only [hS1, h, hValuationEqOne_3 a h]; ring)
    have hVl : V (D.evalEqZero a b hya hyb) = S1 a := D.powIdentity_630 hom V hV hrel a b hya hyb
    have hVx : V (D.evalEqZero a b hya hyb) = V (D.evalEqZero a b hya hyb) / D.x (D.evalEqZero a b hya hyb) *
        D.x (D.evalEqZero a b hya hyb) := (div_mul_cancel₀ _ (D.valueNeZero_67 _)).symm
    have hV0 : V (D.evalEqZero a b hya hyb) ≠ 0 := by rw [hVl]; exact hIsRatBound
    refine ⟨D.evalEqZero a b hya hyb, w.pos (div_ne_zero hV0 (D.valueNeZero_67 _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.ackBoundDenEq, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (S2Impl j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (S2Impl j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.natDegreeIdentity j (k j) b hpj hyb) / D.x (D.natDegreeIdentity j (k j) b hpj hyb) = S2Impl j :=
      D.aevalIdentity_630 hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (S2Impl j) := hA.trans_le hle
    refine ⟨D.natDegreeIdentity j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end DataImpl

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
