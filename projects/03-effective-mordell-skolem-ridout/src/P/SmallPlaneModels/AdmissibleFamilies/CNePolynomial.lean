module
public import P.SmallPlaneModels.AdmissibleFamilies.AddGt
public import P.SmallPlaneModels.AdmissibleFamilies.FinitePlaceLeValue2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

abbrev ArithmeticCarrier_11 (r R : ℕ) : Type :=
  Bool × Set (arithmeticAbelianHeights_3 (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev ArithmeticCarrierCarrier_2 (s : BasisBranchData) (R : ℕ) : Type :=
  Fin (branchInProof s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (ArithmeticCarrier_11 s.β.r R)

variable {s : BasisBranchData} {R : ℕ}

def ArithmeticCarrierCarrier_2.ContinuousOnClosedBallCondition (τ : ArithmeticCarrierCarrier_2 s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, RootParFinrankBoundJacData.lamInProof f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def ArithmeticCarrierCarrier_2.cNePolynomial (τ : ArithmeticCarrierCarrier_2 s R) (A : ℕ) (root : Fin s.β.r) (h : τ.ContinuousOnClosedBallCondition root) : PivotSecondPowerLcInvData s τ.2.1 τ.2.2 where
  lines f := PairHeightOneSpectrumRangeLaData.inrInProof_6 f.1.2.1
  ε f := if f.1.1 then 1 else 0
  cardDepLe f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.reductionInProof
  power_pos := by
    have := s.σ.twoLeUnfoldLe
    unfold BasisBranchData.reductionInProof
    positivity
  setInProof f := f.1.2.1
  root := root
  powDvdIdeal f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  hInrMemLines f v hvImpl := ⟨v, hvImpl, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem PairHeightOneSpectrumRangeLaData.LamHmarkedLePowBoundRaiseData.existsRootLam (hT : LogConditionLeafData) {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
    {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {lam : BranchCarrier s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.LamHmarkedLePowBoundRaiseData lam B R A U q) {a : Fin (branchInProof s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : ArithmeticCarrierCarrier_2 s R) (hτ : τ.ContinuousOnClosedBallCondition root), Nonempty (C.LamHeightOneSpectrumInfinitePlace (τ.cNePolynomial A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      RaiseCondition (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have hU0Impl : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.hmarkedLe; omega)
    exact addGt_74 hT _ hU0Impl (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      RaiseCondition v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.hmarkedLe
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have hU0Impl : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.hmarkedLe; omega))
    refine addGt_74 hT _ hU0Impl ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.largeImpl v i j hij
  choose memSupportIffCoeffSum existsNumberFieldFinrank hmf using hfin
  choose auxTerm subringInProof_24 hmi using hinf
  let arithmeticCarrierFinitePlace : ∀ l, l ∈ X.S → ArithmeticCarrier_11 s.β.r R := fun l hl => (false, C.finitePlace_5 l, memSupportIffCoeffSum l hl, existsNumberFieldFinrank l hl)
  let infinitePlaceSubring : InfinitePlace X.F → ArithmeticCarrier_11 s.β.r R := fun v => (true, C.cardInProof_35 v, auxTerm v, subringInProof_24 v)
  let τ : ArithmeticCarrierCarrier_2 s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, arithmeticCarrierFinitePlace l hl = f) ∨ ∃ v, infinitePlaceSubring v = f})
  have hτ : τ.ContinuousOnClosedBallCondition root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.lamFinitePlace hT l root, fun q hq => hq.1⟩
    · exact ⟨C.lamCard_3 hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    heightOneSpectrum_18 := fun l => if hl : l ∈ X.S then .inr ⟨arithmeticCarrierFinitePlace l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    infinitePlaceInProof_9 := fun v => ⟨infinitePlaceSubring v, Or.inr ⟨v, rfl⟩⟩
    hmarkedLe := h.hmarkedLe
    powBoundInProof_21 := h.powBoundInProof_21
    pow_le := h.pow_le
    lamLeExp := h.lamLeExp
    mvPolynomialInProof_4 := h.mvPolynomialInProof_4
    hLamLeExp := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    supportLeLog := fun l hl => ⟨⟨arithmeticCarrierFinitePlace l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end Arithmetic.CurveReduction
