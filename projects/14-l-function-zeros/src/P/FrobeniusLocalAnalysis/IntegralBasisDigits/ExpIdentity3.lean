module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Lift
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.RingHomSurjectiveValCastOfLtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isLocalRingIffValuation_2 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, reprIdentity]

theorem submoduleIdentity_180 (E : LocalResolutionData L) {q q' : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (X' : MixedSampleSpace → expIdentity E.w.D q') (o : MixedSampleSpace)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.submoduleInProof_5 1 X o = E.w.submoduleInProof_5 1 X' o := by
  simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, h]

theorem finrankBoundIdentity_46 (E : LocalResolutionData L) (r : ℕ) {q q' : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (X' : MixedSampleSpace → expIdentity E.w.D q')
    (o : MixedSampleSpace) (h : ∀ j, (X o j).val = (X' o j).val) : E.finrankBound r X o = E.finrankBound r X' o := by
  funext j
  rw [isLocalRingIffValuation_2, isLocalRingIffValuation_2, h]

theorem finrankBound_14 (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : MixedSampleSpace → expIdentity E.w.D N) (H : MixedSampleSpace → expIdentity E.w.D K) (h : IsUniformLocal (pairVariables Y H)) :
    IsUniformLocal (pairVariables (E.finrankBound r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let explicitBounds_11 : expIdentity E.w.D N →+ expIdentity E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hDiscrEqOne : Function.Surjective explicitBounds_11 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : expIdentity E.w.D N × expIdentity E.w.D K →+ expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D K :=
    explicitBounds_11.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := hDiscrEqOne y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.finrankBound r Y o j = ZMod.cast (Y o j)
  rw [isLocalRingIffValuation_2, ZMod.cast_eq_val, Int.cast_natCast]

theorem powEqTop (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.localResolutionData r = E.top := by
  simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem topInProof_20 (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : MixedSampleSpace → expIdentity E.w.D N) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal (pairVariables Y H)) :
    IsUniformLocal (E.submoduleExpIdentity_3 r Y H E.top) := by
  have hp := finrankBound_14 E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.localResolutionData r = N' →
      IsUniformLocal (fun o (j : E.w.D) => ((((E.finrankBound r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 (E.finrankBound r Y) H hp).1
  exact key E.top (powEqTop E hr)

theorem finrankBoundIdentity_19 (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : MixedSampleSpace → expIdentity E.w.D N) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (o : MixedSampleSpace) :
    E.finrankBound r (E.submoduleExpIdentity_3 r Y H E.top) o = E.finrankBound r Y o := by
  funext j
  have htop := powEqTop E hr
  have hlt : (E.finrankBound r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.finrankBound r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.finrankBound r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.localResolutionData r := Nat.mul_le_mul_left _ h2
  rw [isLocalRingIffValuation_2]
  simp only [LocalResolutionData.submoduleExpIdentity_3]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def algebraicIndependentAlgebraic (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem powIdentity_163 {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (algebraicIndependentAlgebraic Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem injectiveInProof_100 {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (algebraicIndependentAlgebraic Ω M) := by
  intro x y h
  have hvImpl := congrArg ZMod.val h
  rw [powIdentity_163, powIdentity_163] at hvImpl
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) hvImpl
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have mvPowerSeriesPderiv : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at hvImpl
    exact Nat.eq_of_mul_eq_mul_left mvPowerSeriesPderiv (Nat.add_left_cancel hvImpl)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def expIdentity_146 (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    expIdentity D Ω × expIdentity D M ≃ expIdentity D (Ω * M) :=
  Equiv.ofBijective (fun x j => algebraicIndependentAlgebraic Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => injectiveInProof_100 (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem finrankBoundIdentity_30 (E : LocalResolutionData L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : MixedSampleSpace → expIdentity E.w.D Ω) (V : MixedSampleSpace → expIdentity E.w.D M) (o : MixedSampleSpace) :
    E.finrankBound r (MulInvLeIffHceilTheory.lift X V) o = E.finrankBound r X o := by
  funext j
  have hvImpl : (MulInvLeIffHceilTheory.lift X V o j).val = (X o j).val + Ω * (V o j).val := powIdentity_163 (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [isLocalRingIffValuation_2, isLocalRingIffValuation_2, hvImpl, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem leTransCard_2 (E : LocalResolutionData L) (hE : E.SubringLamCondition 7) {m N : ℕ} (inlInr : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : IntegralIdentityLogCondition E.w E.sc m N := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  refine ⟨hY, ?_⟩
  have hNatDegreeLeN : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.mBound : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hNatDegreeLeN
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
  have hLogBound_38 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast inlInr) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hZBound]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hLogBound_38 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hCardEqBy_3) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem powBoundInProof_209 (E : LocalResolutionData L) {j : ℕ} (hj : j + 2 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem powBoundInProof_795 {Z : ℝ} (hZImpl : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZ0]; exact hZImpl
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end ArtinLSeries.LocalResolutionData.RingHomSurjectiveValCastOfLtTheory

end
