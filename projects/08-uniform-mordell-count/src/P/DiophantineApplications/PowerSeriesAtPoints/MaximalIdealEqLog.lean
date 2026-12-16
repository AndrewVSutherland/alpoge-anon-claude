module

public import P.DiophantineApplications.PowerSeriesAtPoints.ExpBound

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CharZeroCardCarrierCondition_4

open Polynomial MulEqLinearIndependentSmulTheory CommutesPowerSeriesTheory DerivMulNotMemTheory LeSubOfAddLeDZeroTheory NatDegreeAddEqRightOfNatDegreeLtTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P) (p : 𝓑.CardCarrier ⊕ ι)

abbrev subalgebraInProof_150 : Subalgebra P.L Y.E := localRingImpl Y (idealSubalgebra Y p) (idealSubalgebraIsMaximal Y p).isPrime

theorem powerSeriesNeZero_2 {s : subalgebraInProof_17 Y} (hs : s ∉ idealSubalgebra Y p) :
    PowerSeries.constantCoeff (aevalIdentity_10 Y p s) ≠ 0 := by
  rw [powerSeriesEqValue]
  exact fun h => hs ((idealSubalgebraIffValue Y).2 h)

def valuationEqSubring (f : subalgebraInProof_150 Y p) : subalgebraInProof_17 Y := Classical.choose f.2

theorem idealSubalgebraNotMem (f : subalgebraInProof_150 Y p) : valuationEqSubring Y p f ∉ idealSubalgebra Y p := (Classical.choose_spec f.2).1

theorem mulMemSubalgebra_3 (f : subalgebraInProof_150 Y p) : (valuationEqSubring Y p f : Y.E) * f ∈ subalgebraInProof_17 Y := (Classical.choose_spec f.2).2

def rootIff (f : subalgebraInProof_150 Y p) : PowerSeries P.L :=
  aevalIdentity_10 Y p ⟨_, mulMemSubalgebra_3 Y p f⟩ * (aevalIdentity_10 Y p (valuationEqSubring Y p f))⁻¹

theorem rootIffEqAevalIdentity (f : subalgebraInProof_150 Y p) {s : subalgebraInProof_17 Y}
    (hsfImpl : (s : Y.E) * f ∈ subalgebraInProof_17 Y) : rootIff Y p f * aevalIdentity_10 Y p s = aevalIdentity_10 Y p ⟨_, hsfImpl⟩ := by
  set d := valuationEqSubring Y p f
  have hd := powerSeriesNeZero_2 Y p (idealSubalgebraNotMem Y p f)
  have e : (⟨_, mulMemSubalgebra_3 Y p f⟩ : subalgebraInProof_17 Y) * s = ⟨_, hsfImpl⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (aevalIdentity_10 Y p) e
  rw [map_mul, map_mul] at e'
  calc rootIff Y p f * aevalIdentity_10 Y p s
      = aevalIdentity_10 Y p ⟨_, mulMemSubalgebra_3 Y p f⟩ * aevalIdentity_10 Y p s * (aevalIdentity_10 Y p d)⁻¹ := by rw [rootIff]; ring
    _ = aevalIdentity_10 Y p ⟨_, hsfImpl⟩ * (aevalIdentity_10 Y p d * (aevalIdentity_10 Y p d)⁻¹) := by rw [e']; ring
    _ = aevalIdentity_10 Y p ⟨_, hsfImpl⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem rootIffEqZ (f : subalgebraInProof_150 Y p) {s : subalgebraInProof_17 Y} (hs : s ∉ idealSubalgebra Y p)
    (hsfImpl : (s : Y.E) * f ∈ subalgebraInProof_17 Y) (z : PowerSeries P.L) (hz : z * aevalIdentity_10 Y p s = aevalIdentity_10 Y p ⟨_, hsfImpl⟩) :
    rootIff Y p f = z := by
  have hs' := powerSeriesNeZero_2 Y p hs
  calc rootIff Y p f = rootIff Y p f * aevalIdentity_10 Y p s * (aevalIdentity_10 Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [rootIffEqAevalIdentity Y p f hsfImpl, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem asIdealNotMem_5 : (1 : subalgebraInProof_17 Y) ∉ idealSubalgebra Y p := by
  rw [idealSubalgebraIffValue, map_one]; exact one_ne_zero

theorem rootIffEqAlgebraMap (c : P.L) : rootIff Y p (algebraMap P.L (subalgebraInProof_150 Y p) c) = algebraMap P.L _ c := by
  have hsfImpl : ((1 : subalgebraInProof_17 Y) : Y.E) * (algebraMap P.L (subalgebraInProof_150 Y p) c : Y.E) ∈ subalgebraInProof_17 Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (subalgebraInProof_17 Y).algebraMap_mem c
  refine rootIffEqZ Y p _ (asIdealNotMem_5 Y p) hsfImpl _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (aevalIdentity_10 Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : subalgebraInProof_17 Y) : Y.E) * ((algebraMap P.L (subalgebraInProof_150 Y p) c : subalgebraInProof_150 Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem mulNotMemIdealSubalgebra (f g : subalgebraInProof_150 Y p) : valuationEqSubring Y p f * valuationEqSubring Y p g ∉ idealSubalgebra Y p :=
  (idealSubalgebraIsMaximal Y p).isPrime.mul_notMem (idealSubalgebraNotMem Y p f) (idealSubalgebraNotMem Y p g)

def subalgebraPowerSeries_2 : subalgebraInProof_150 Y p →ₐ[P.L] PowerSeries P.L where
  toFun := rootIff Y p
  map_one' := by simpa using rootIffEqAlgebraMap Y p 1
  map_mul' f g := by
    have hm : ((valuationEqSubring Y p f * valuationEqSubring Y p g : subalgebraInProof_17 Y) : Y.E) * ((f * g : subalgebraInProof_150 Y p) : Y.E) =
        ((valuationEqSubring Y p f : Y.E) * f) * ((valuationEqSubring Y p g : Y.E) * g) := by push_cast; ring
    refine rootIffEqZ Y p (f * g) (mulNotMemIdealSubalgebra Y p f g) (hm ▸ mul_mem (mulMemSubalgebra_3 Y p f)
      (mulMemSubalgebra_3 Y p g)) _ ?_
    rw [map_mul, show rootIff Y p f * rootIff Y p g * (aevalIdentity_10 Y p (valuationEqSubring Y p f) * aevalIdentity_10 Y p (valuationEqSubring Y p g)) =
      (rootIff Y p f * aevalIdentity_10 Y p (valuationEqSubring Y p f)) * (rootIff Y p g * aevalIdentity_10 Y p (valuationEqSubring Y p g)) by ring,
      rootIffEqAevalIdentity Y p f (mulMemSubalgebra_3 Y p f),
      rootIffEqAevalIdentity Y p g (mulMemSubalgebra_3 Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using rootIffEqAlgebraMap Y p 0
  map_add' f g := by
    have hm : ((valuationEqSubring Y p f * valuationEqSubring Y p g : subalgebraInProof_17 Y) : Y.E) * ((f + g : subalgebraInProof_150 Y p) : Y.E) =
        (valuationEqSubring Y p g : Y.E) * ((valuationEqSubring Y p f : Y.E) * f) + (valuationEqSubring Y p f : Y.E) * ((valuationEqSubring Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (valuationEqSubring Y p g : Y.E) * ((valuationEqSubring Y p f : Y.E) * f) + (valuationEqSubring Y p f : Y.E) * ((valuationEqSubring Y p g : Y.E) * g)
        ∈ subalgebraInProof_17 Y :=
      add_mem (mul_mem (valuationEqSubring Y p g).2 (mulMemSubalgebra_3 Y p f)) (mul_mem (valuationEqSubring Y p f).2 (mulMemSubalgebra_3 Y p g))
    refine rootIffEqZ Y p (f + g) (mulNotMemIdealSubalgebra Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show rootIff Y p f * (aevalIdentity_10 Y p (valuationEqSubring Y p f) * aevalIdentity_10 Y p (valuationEqSubring Y p g)) =
      (rootIff Y p f * aevalIdentity_10 Y p (valuationEqSubring Y p f)) * aevalIdentity_10 Y p (valuationEqSubring Y p g) by ring,
      show rootIff Y p g * (aevalIdentity_10 Y p (valuationEqSubring Y p f) * aevalIdentity_10 Y p (valuationEqSubring Y p g)) =
      (rootIff Y p g * aevalIdentity_10 Y p (valuationEqSubring Y p g)) * aevalIdentity_10 Y p (valuationEqSubring Y p f) by ring,
      rootIffEqAevalIdentity Y p f (mulMemSubalgebra_3 Y p f),
      rootIffEqAevalIdentity Y p g (mulMemSubalgebra_3 Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := rootIffEqAlgebraMap Y p c

theorem rootIffEqAevalIdentity_2 {f : Y.E} (hf : f ∈ subalgebraInProof_17 Y) :
    rootIff Y p ⟨f, aMemLocalRing Y _ hf⟩ = aevalIdentity_10 Y p ⟨f, hf⟩ := by
  have hsfImpl : ((1 : subalgebraInProof_17 Y) : Y.E) * f ∈ subalgebraInProof_17 Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine rootIffEqZ Y p _ (asIdealNotMem_5 Y p) hsfImpl _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : subalgebraInProof_17 Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem rootIffEqPowerSeries_3 : rootIff Y p ⟨_, aMemLocalRing Y _ (localRingMembership_2 Y p)⟩ = PowerSeries.X := by
  rw [rootIffEqAevalIdentity_2 Y p (localRingMembership_2 Y p)]
  have e : (⟨Y.aevalIff_4 p, localRingMembership_2 Y p⟩ : subalgebraInProof_17 Y) = ⟨_, aevalMemAdjoin Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (aevalIffEqAeval Y p)
  rw [e, CommutesPowerSeriesTheory.aevalIdentity_10, aevalIdentity_226, IterateMapZeroIterateMapAddTheory.powerSeriesIdentity_28 𝓑.D (P.x p) 𝓑.hOneIdentity]
  simp

theorem powerSeriesEqFactorial_3 (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (rootIff Y p ⟨_, aMemLocalRing Y _ (subalgebraMembership_8 Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [rootIffEqAevalIdentity_2 Y p (subalgebraMembership_8 Y l), CommutesPowerSeriesTheory.aevalIdentity_10, sumEqSingleEq, IterateMapZeroIterateMapAddTheory.powerSeriesIdentity_20, IterateMapZeroIterateMapAddTheory.powerSeriesEqFactorial]

theorem subalgebraNotMemIdealSubalgebra : (⟨_, subalgebraMembership_19 Y p⟩ : subalgebraInProof_17 Y) ∉ idealSubalgebra Y p := by
  rw [idealSubalgebraIffValue, valueEqOne_3]; exact one_ne_zero

theorem aevalIffMemSubalgebra_2 (f : subalgebraInProof_150 Y p) (h : PowerSeries.constantCoeff (rootIff Y p f) = 0) :
    (f : Y.E) / Y.aevalIff_4 p ∈ subalgebraInProof_150 Y p := by
  have hn : valueImpl Y p ⟨_, mulMemSubalgebra_3 Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (rootIffEqAevalIdentity Y p f (mulMemSubalgebra_3 Y p f))
    rw [map_mul, h, zero_mul, powerSeriesEqValue] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := algebraMapEqAevalIff Y p ⟨_, mulMemSubalgebra_3 Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have hPowIdentity_106 : (valuationEqSubring Y p f : Y.E) * f * elimOnePoint Y p = Y.aevalIff_4 p * c := hce
  have hs : valuationEqSubring Y p f * ⟨elimOnePoint Y p, subalgebraMembership_19 Y p⟩ ∉ idealSubalgebra Y p :=
    (idealSubalgebraIsMaximal Y p).isPrime.mul_notMem (idealSubalgebraNotMem Y p f) (subalgebraNotMemIdealSubalgebra Y p)
  have hm : (valuationEqSubring Y p f : Y.E) * elimOnePoint Y p * (f / Y.aevalIff_4 p) ∈ subalgebraInProof_17 Y := by
    rw [show (valuationEqSubring Y p f : Y.E) * elimOnePoint Y p * (f / Y.aevalIff_4 p) =
      (valuationEqSubring Y p f : Y.E) * f * elimOnePoint Y p / Y.aevalIff_4 p by ring, hPowIdentity_106, mul_div_cancel_left₀ _ (aevalIffNeZero Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem kernelMemSubalgebra : Y.kernel p - (Y.aevalIff_4 p)⁻¹ ∈ subalgebraInProof_150 Y p := by
  obtain ⟨c, hc, hce⟩ := algebraMapEqAevalIff Y p ⟨_, subalgebraMembership_19 Y p⟩
  rw [valueEqOne_3, map_one, one_mul] at hce
  refine ⟨⟨_, subalgebraMembership_19 Y p⟩, subalgebraNotMemIdealSubalgebra Y p, ?_⟩
  change elimOnePoint Y p * (Y.kernel p - (Y.aevalIff_4 p)⁻¹) ∈ subalgebraInProof_17 Y
  rw [kernelEqSub, show elimOnePoint Y p * (elimOnePoint Y p / Y.aevalIff_4 p - (Y.aevalIff_4 p)⁻¹) =
    (elimOnePoint Y p * elimOnePoint Y p - elimOnePoint Y p) / Y.aevalIff_4 p by ring, hce, mul_div_cancel_left₀ _ (aevalIffNeZero Y p)]
  exact hc

theorem kernelMemLocalRing {𝔪 : Ideal (subalgebraInProof_17 Y)} (hIdealDivisibility : 𝔪.IsMaximal) (hNeInProof : 𝔪 ≠ idealSubalgebra Y p) :
    Y.kernel p ∈ localRingImpl Y 𝔪 hIdealDivisibility.isPrime := by
  obtain ⟨b, hb, hbmImpl⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    hNeInProof ((idealSubalgebraIsMaximal Y p).eq_of_le hIdealDivisibility.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := algebraMapEqAevalIff Y p b
  rw [(idealSubalgebraIffValue Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, hbmImpl, ?_⟩
  rw [kernelEqSub, mul_div_assoc', hce, mul_div_cancel_left₀ _ (aevalIffNeZero Y p)]
  exact hc

theorem aevalIffMemSubalgebra {p' : 𝓑.CardCarrier ⊕ ι} (h : p ≠ p') : (Y.aevalIff_4 p')⁻¹ ∈ subalgebraInProof_150 Y p := by
  refine ⟨⟨_, localRingMembership_2 Y p'⟩, ?_, ?_⟩
  · rw [idealSubalgebraIffValue, valueEqSub]
    exact sub_ne_zero.2 (linearIndependentPairIffNe h)
  · change Y.aevalIff_4 p' * (Y.aevalIff_4 p')⁻¹ ∈ subalgebraInProof_17 Y
    rw [mul_inv_cancel₀ (aevalIffNeZero Y p')]
    exact one_mem _

theorem fMemSubalgebra_5 {f : Y.E} (hf : f ∈ subalgebraInProof_17 Y) : f ∈ subalgebraInProof_150 Y p :=
  aMemLocalRing Y _ hf

def maximalIdealEqLog : primeAlgebraicNumbers Y where
  Λ := Option {𝔪 : Ideal (subalgebraInProof_17 Y) // 𝔪.IsMaximal}
  O v := v.elim (subalgebraInProof_93 Y) fun 𝔪 => localRingImpl Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨idealSubalgebra Y p, idealSubalgebraIsMaximal Y p⟩, fun p q h =>
    injectiveIdealSubalgebra Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  valueNeZero_101 _ := Option.some_ne_none _
  const f hf := by
    have hB := fMemSubalgebra_3 Y fun 𝔪 hIdealDivisibility => hf (some ⟨𝔪, hIdealDivisibility⟩)
    exact algebraMapEqH Y 0 hB (by simpa using hf none)
  intermediateFieldAlgebraicNumbers j v f hf := by
    cases v with
    | none => exact subalgebraMembership_16 Y j hf
    | some 𝔪 => exact localRingMembership_4 Y j 𝔪.2.isPrime hf
  hKernelMembership p v hvImpl hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact kernelMemLocalRing Y p 𝔪.2 fun h => hvImpl (by congr 1; exact Subtype.ext h)
  hKernelMembership_2 p := kernelMemSubalgebra Y p
  hSumIff r := sumIff_3 Y r
  inf_split r h hh hsum :=
    algebraMapEqH Y r (fMemSubalgebra_3 Y fun 𝔪 hIdealDivisibility => hh (some ⟨𝔪, hIdealDivisibility⟩) (Option.some_ne_none _)) hsum
  powerSeriesEqTeichmuller p := subalgebraPowerSeries_2 Y p
  hAevalIffNeZero p := aevalIffNeZero Y p
  localRingMembership_2 p := fMemSubalgebra_5 Y p (localRingMembership_2 Y p)
  inv_mem _ _ h := aevalIffMemSubalgebra Y _ h
  lagrangeMemK p l := fMemSubalgebra_5 Y p (subalgebraMembership_8 Y l)
  hPowerSeriesIdentity p := rootIffEqPowerSeries_3 Y p
  hPowerSeriesIdentity_2 p l n := powerSeriesEqFactorial_3 Y p l n
  div_mem p f hf := aevalIffMemSubalgebra_2 Y p f hf

end CharZeroCardCarrierCondition_4

theorem powerSeries_31 : CharZeroCardCarrierCondition_4 := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨CharZeroCardCarrierCondition_4.maximalIdealEqLog Y⟩

end Corollaries.Curves
