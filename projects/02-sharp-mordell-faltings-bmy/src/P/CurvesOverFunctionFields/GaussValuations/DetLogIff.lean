import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.HspecMapAlgebraMapTheory

open FunctionFieldCurves
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

theorem finrankBoundEqZero_2 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (f : K) (U : Finset (PlaceImpl k K))
    (hU : ∀ P ∉ U, X.finrankBound P f = 0) : ∑ P ∈ U, X.finrankBound P f = 0 := by
  obtain ⟨S, hS0, hS⟩ := hC.ratFunc_25 k K X f
  have h1 : ∑ P ∈ U, X.finrankBound P f = ∑ P ∈ U ∪ S, X.finrankBound P f :=
    Finset.sum_subset Finset.subset_union_left fun P _ hPU => hU P hPU
  have h2 : ∑ P ∈ S, X.finrankBound P f = ∑ P ∈ U ∪ S, X.finrankBound P f :=
    Finset.sum_subset Finset.subset_union_right fun P _ errInProof_14 => hS0 P errInProof_14
  rw [h1, ← h2, hS]

theorem finsuppAddApply (hC : CardInjectiveSupportMonomialPrimes) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (P : PlaceImpl k K) :
    P.oneLeFinrank (-(2 * X.K P)) η := by
  have h := (hC.placeCondition k K _ η).mp hη P
  simpa using h

omit [IrreducibleSubmoduleCondition k K] in
theorem algebraMapNeZero_21 {x : K} (hx : Transcendental k x) (c : k) : x - algebraMap k K c ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (h ▸ isAlgebraic_algebraMap c)

variable (X : Frame k K) {s : ℕ} (b : Fin s → k)

def detLogIff (c : k) : Set (PlaceImpl k K) := {y | y.oneLeFinrank 1 (X.x - algebraMap k K c)}

theorem finrankBoundEqZero (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (hb : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0)
    (P : PlaceImpl k K) (hP : ∀ i, P ∉ detLogIff X (b i)) : X.finrankBound P η = 0 := by
  obtain ⟨-, -, -, -, hordImpl⟩ := hO k K X s b hb
  apply hC.ratFunc_16 k K X P η
  have hg := finsuppAddApply hC X hη P
  by_cases h0 : P.oneLeFinrank 0 X.x
  · have h1 := P.algebraMapInProof_11 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hK := ((hordImpl P).2 _ h1).2.2.2.1 hc
    rw [hK] at hg ⊢
    simpa using hg
  · have hK := ((hordImpl P).1 h0).1
    rw [hK] at hg ⊢
    exact P.leTransInProof (by norm_num) hg

theorem finrankBoundEqZero_3 (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (hb : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (P : PlaceImpl k K) (hPc : P ∉ detLogIff X c) (hP : ∀ i, P ∉ detLogIff X (b i)) :
    X.finrankBound P (η / (X.x - algebraMap k K c)) = 0 := by
  obtain ⟨htrImpl, -, -, -, hordImpl⟩ := hO k K X s b hb
  have hx := algebraMapNeZero_21 htrImpl c
  apply hC.ratFunc_16 k K X P
  have hg := finsuppAddApply hC X hη P
  rw [div_eq_mul_inv]
  by_cases h0 : P.oneLeFinrank 0 X.x
  · have h1 := P.algebraMapInProof_11 hC h0
    have hc : P.val X.x ∉ Set.range b := by
      rintro ⟨i, hi⟩
      exact hP i (by rw [← hi] at h1; exact h1)
    have hNeInProof : c ≠ P.val X.x := by
      rintro rfl
      exact hPc h1
    have hK := ((hordImpl P).2 _ h1).2.2.2.1 hc
    have hz := ((hordImpl P).2 _ h1).2.2.2.2 c hNeInProof
    have hi := P.inrOrderIdentity hC hx hz
    rw [hK] at hg ⊢
    have := P.algebraMapInProof_3 hC.unfoldVAdd hg hi
    simpa using this
  · obtain ⟨hK, hz⟩ := (hordImpl P).1 h0
    have hi : P.oneLeFinrank 1 (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.orderIdentity hC.unfoldVAdd hx, hz c]; rfl)
    rw [hK] at hg ⊢
    exact P.leTransInProof (by norm_num) (P.algebraMapInProof_3 hC.unfoldVAdd hg hi)

theorem finrankBoundIdentity_37 (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (hb : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (i : Fin s) (hci : c ≠ b i) (P : PlaceImpl k K) (hP : P ∈ detLogIff X (b i)) :
    X.finrankBound P (η / (X.x - algebraMap k K c)) = X.finrankBound P η / (b i - c) := by
  obtain ⟨htrImpl, -, -, -, hordImpl⟩ := hO k K X s b hb
  have hx := algebraMapNeZero_21 htrImpl c
  have hxd := algebraMapNeZero_21 htrImpl (b i)
  have hdc : b i - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
  have hcd : c - b i ≠ 0 := sub_ne_zero.mpr hci
  set g : K := (X.x - algebraMap k K c)⁻¹ * algebraMap k K (c - b i)⁻¹ with hgdef
  have heq : η / (X.x - algebraMap k K c) =
      algebraMap k K (b i - c)⁻¹ * η + η * (X.x - algebraMap k K (b i)) * g := by
    have hDistEqBy_5 : algebraMap k K (b i) - algebraMap k K c ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hdc
    have hDerivativeIdentity_8 : algebraMap k K c - algebraMap k K (b i) ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr hcd
    rw [hgdef, map_inv₀, map_inv₀, map_sub, map_sub]
    field_simp
    ring
  have hP' : P.oneLeFinrank 1 (X.x - algebraMap k K (b i)) := hP
  have hspec := (hordImpl P).2 _ hP'
  have hK := hspec.2.2.1
  have hz := hspec.2.2.2.2 c hci
  have hg0 : P.oneLeFinrank 0 g := by
    have := P.algebraMapInProof_3 hC.unfoldVAdd (P.inrOrderIdentity hC hx hz) (P.algebraMapInProof_4 hC.ratFunc (c - b i)⁻¹)
    rw [zero_add] at this
    exact this
  have hd : P.oneLeFinrank (X.K P + 1) (X.x - algebraMap k K (b i)) := Or.inr (by rw [hK]; omega)
  have hreg : X.finrankBound P (η * (X.x - algebraMap k K (b i)) * g) = 0 := by
    apply hC.ratFunc_16 k K X P
    have := P.algebraMapInProof_3 hC.unfoldVAdd (P.algebraMapInProof_3 hC.unfoldVAdd (finsuppAddApply hC X hη P) hd) hg0
    exact P.leTransInProof (by omega) this
  have haddImpl := (hC.ratFunc_13 k K X P (algebraMap k K (b i - c)⁻¹ * η)
    (η * (X.x - algebraMap k K (b i)) * g) 0).1
  have hsmulImpl := (hC.ratFunc_13 k K X P η 0 (b i - c)⁻¹).2
  rw [heq, haddImpl, hreg, hsmulImpl, add_zero, div_eq_inv_mul]

theorem finrankBoundIdentity_40 (hC : CardInjectiveSupportMonomialPrimes) (hO : FiniteDimensionalSubalgebraCondition) (hb : AnalyticOnNhdSubfieldCondition X b) {η : K} (hη : η ∈ X.R 2 0)
    (c : k) (hc : c ∉ Set.range b) (P : PlaceImpl k K) (hP : P ∈ detLogIff X c) :
    X.finrankBound P (η / (X.x - algebraMap k K c)) = P.val η := by
  obtain ⟨htrImpl, -, -, -, hordImpl⟩ := hO k K X s b hb
  have hx := algebraMapNeZero_21 htrImpl c
  have hP' : P.oneLeFinrank 1 (X.x - algebraMap k K c) := hP
  have hspec := (hordImpl P).2 _ hP'
  have hK0 := hspec.2.2.2.1 hc
  have hz : P.valuationIdentity (X.x - algebraMap k K c) = 1 := by
    have := hspec.2.2.1
    omega
  have hD : X.D (X.x - algebraMap k K c) = 1 := by
    rw [map_sub, X.hD, Derivation.map_algebraMap, sub_zero]
  have hgeImpl : P.oneLeFinrank (-(X.K P) - 1) (η / (X.x - algebraMap k K c)) := by
    have hg := finsuppAddApply hC X hη P
    have hi : P.oneLeFinrank (-1) (X.x - algebraMap k K c)⁻¹ :=
      Or.inr (by rw [P.orderIdentity hC.unfoldVAdd hx, hz])
    rw [hK0] at hg ⊢
    rw [div_eq_mul_inv]
    have := P.algebraMapInProof_3 hC.unfoldVAdd hg hi
    simpa using this
  rw [hC.ratFunc_18 k K X P _ _ hz hgeImpl, hD, div_one, div_mul_cancel₀ _ hx]

end Arithmetic.Parshin.Val.HspecMapAlgebraMapTheory
