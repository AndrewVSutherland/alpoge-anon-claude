module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.SubmoduleZModCondition
public import P.LogMeasureWeights.LatticeResidueCounting.NeZeroSubmoduleZModData
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem haveICountable_2 (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def haveICountable (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (haveICountable_2 L)

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def cardInProof_8 (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def cardInProof_5 (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def cardInProof_6 (Y N' : ℕ) : Finset MixedAlphabetIndex := ZeroFreeHalfPlane.zMod_20 Y (w.cardInProof_5 Y N')

structure IdealPrimesAlgebraMapAbsNormEqData (ω : TotalDegreeRegularCondition) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  hValuePos_17 : 0 < m₀
  hAlgebraMapBound_3 : (m₀ : ℝ) ≤ w.algebraMapInProof
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.cardInProof_8 Y ≤ w.algebraMapInProof * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.algebraMapInProof * w.cardInProof_8 Y
  unit : ∀ P ∈ ω.S, w.fractionRingAlgebraMap P 1 H ≠ 0
  hNumberFieldLeCard : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.cardInProof_8 Y
  derivativeEqNatDegree : ∀ P ∈ ω.S, w.fractionRingAlgebraMap P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  uIdentity_5 : ∀ P ∈ ω.S, w.fractionRingAlgebraMap P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem SubalgebraIdealCondition.hPDifPos {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ} (h : w.SubalgebraIdealCondition ω Y ζ) :
    Nonempty (w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, hembImpl, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, hembImpl,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def SubalgebraIdealCondition.valuationLePow_3 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ} (h : w.SubalgebraIdealCondition ω Y ζ) : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ :=
  Classical.choice (SubalgebraIdealCondition.hPDifPos w h)

namespace IdealPrimesAlgebraMapAbsNormEqData
variable {w} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ} (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

theorem exists_etale_mvPolynomialHom_castAdd_coord (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.cardInProof_5 Y N') ≃ expIdentity w.D (Y * N'), ∀ a a' x x',
      lieLeNorm (w.linearIndependentMemSubmodule β) (ψ (a, x)) - lieLeNorm (w.linearIndependentMemSubmodule β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.linearIndependentMemSubmodule β
  let f : expIdentity w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (lieLeNorm b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have hmodImpl : ∀ s t : 𝓞 L, expIdentity_2 b (Y * N') s = expIdentity_2 b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← idealIff b, ← expIdentityIdentity_2, map_sub, expIdentityIdentity_2, expIdentityIdentity_2, h, sub_self]
  have haddImpl : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply hmodImpl
    rw [expIdentityIdentity, zModIdentity_2, zModIdentity_2, zModIdentity_2]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨expIdentity_2 b (Y * N') t, hmodImpl _ _ (zModIdentity_2 b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → expIdentity w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← haddImpl, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : expIdentity w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [haddImpl, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ expIdentity w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have hAevalEqBy_4 : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [hAevalEqBy_4]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have toIntegerInProof : Nat.card (expIdentity w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.cardInProof_5 Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, hAevalEqBy_4, toIntegerInProof] at h
    unfold cardInProof_5
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let mvPolynomialInProof_12 : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hAevalEqBy_4, Nat.card_zmod])
  let mulBoundInProof_3 : K ≃ ZMod (w.cardInProof_5 Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(mvPolynomialInProof_12.prodCongr mulBoundInProof_3).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (mvPolynomialInProof_12.symm a) + (mulBoundInProof_3.symm x).1) = f (s (mvPolynomialInProof_12.symm a') + (mulBoundInProof_3.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def maxLeRange (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.cardInProof_5 Y N') ≃ expIdentity w.D (Y * N') :=
  (T.exists_etale_mvPolynomialHom_castAdd_coord β N').choose

def submoduleExpIdentity_9 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : MixedSampleSpace → expIdentity w.D (Y * N') :=
  fun o => T.maxLeRange β N' (coordVar Y 0 o, coordVar (w.cardInProof_5 Y N') 1 o)

def submoduleExpIdentity_8 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : MixedSampleSpace → expIdentity w.D (Y * N') :=
  fun o => T.maxLeRange β N' (coordVar Y 0 o, coordVar (w.cardInProof_5 Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : MixedSampleSpace → 𝓞 L := w.submoduleInProof_5 β (T.submoduleExpIdentity_9 β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : MixedSampleSpace → 𝓞 L := w.submoduleInProof_5 β (T.submoduleExpIdentity_8 β N')

open Classical in
def Yv (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : MixedSampleSpace → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def existsIdealMvPolynomial (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def IntermediateFieldFiniteDimensional_2 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : MixedSampleSpace → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.Yv β N' o

def subringInProof (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : MixedSampleSpace → ℤ := fun o =>
  haveICountable L (T.IntermediateFieldFiniteDimensional_2 β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → MixedSampleSpace → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end IdealPrimesAlgebraMapAbsNormEqData

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
