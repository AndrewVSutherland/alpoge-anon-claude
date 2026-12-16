module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ModModDivLtIffLtMulTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zModTop (E : LocalResolutionData L) (r : ℕ) (a : ZMod (E.P ^ r)) (h : ZMod (E.localResolutionData r)) : ZMod E.top :=
  ((a.val + E.P ^ r * h.val : ℕ) : ZMod E.top)

theorem powIdentity_1011 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (a : ZMod (E.P ^ r)) (h : ZMod (E.localResolutionData r)) :
    (zModTop E r a h).val = a.val + E.P ^ r * h.val := by
  have htop : E.P ^ r * E.localResolutionData r = E.top := by
    simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have ha := ZMod.val_lt a
  have hh := ZMod.val_lt h
  have hlt : a.val + E.P ^ r * h.val < E.top := by
    rw [← htop]
    have : E.P ^ r * h.val + E.P ^ r ≤ E.P ^ r * E.localResolutionData r := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh
    omega
  unfold zModTop
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem aIdentity_191 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    {a a' : ZMod (E.P ^ r)} {h h' : ZMod (E.localResolutionData r)} (he : zModTop E r a h = zModTop E r a' h') :
    a = a' ∧ h = h' := by
  have hvImpl := congrArg ZMod.val he
  rw [powIdentity_1011 E hr, powIdentity_1011 E hr] at hvImpl
  have primeInProof_32 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have h1 : a.val = a'.val := by
    have := congrArg (· % E.P ^ r) hvImpl
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    exact this
  have h2 : h.val = h'.val := by
    have := congrArg (· / E.P ^ r) hvImpl
    simp only [Nat.add_mul_div_left _ _ primeInProof_32, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem zIdentity_54 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) [NeZero (E.P ^ r)]
    (z : ZMod E.top) : ∃ p : ZMod (E.P ^ r) × ZMod (E.localResolutionData r), zModTop E r p.1 p.2 = z := by
  have htop : E.P ^ r * E.localResolutionData r = E.top := by
    simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top]; rw [← pow_add, Nat.add_sub_cancel' hr]
  have primeInProof_32 : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hz := ZMod.val_lt z
  have hdivImpl : z.val / E.P ^ r < E.localResolutionData r := by
    rw [Nat.div_lt_iff_lt_mul primeInProof_32, mul_comm, htop]; exact hz
  refine ⟨(((z.val % E.P ^ r : ℕ) : ZMod (E.P ^ r)), ((z.val / E.P ^ r : ℕ) : ZMod (E.localResolutionData r))), ?_⟩
  apply ZMod.val_injective
  rw [powIdentity_1011 E hr, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hdivImpl,
    Nat.mod_add_div]

theorem expIdentityIdentity_4 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] (r : ℕ) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Ê : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ)
    (h : IsUniformLocal (fun ω => ((fun i => Ê i ω), V ω))) :
    ∃ elimInProof_4 : ν → MixedSampleSpace → expIdentity E.w.D E.top, IsUniformLocal (fun ω => ((fun i => elimInProof_4 i ω), V ω)) ∧ ∀ i, E.finrankBound r (elimInProof_4 i) = Ê i := by
  classical
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  set elimInProof_6 : MixedSampleSpace → (ν → expIdentity E.w.D (E.P ^ r)) × Γ := fun ω => ((fun i => Ê i ω), V ω) with hPv
  obtain ⟨H, hH, hind⟩ := QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (fun _ : Unit => elimInProof_6) (fun _ => h.1)
    (ν × E.w.D → ZMod (E.localResolutionData r))
  have linearIndependentInProof_55 : ArithmeticProofFramework.ResidueGeometry.Indep elimInProof_6 H := ArithmeticProofFramework.ResidueGeometry.Indep.mono hind (fun ω ω' e => congrFun e ()) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule H)
  have hU := ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent h hH linearIndependentInProof_55
  have hbij : Function.Bijective (fun p : ((ν → expIdentity E.w.D (E.P ^ r)) × Γ) × (ν × E.w.D → ZMod (E.localResolutionData r)) =>
      (((fun i j => zModTop E r (p.1.1 i j) (p.2 (i, j))) : ν → expIdentity E.w.D E.top), p.1.2)) := by
    constructor
    · rintro ⟨⟨a, v⟩, k⟩ ⟨⟨a', v'⟩, k'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      have hij : ∀ i j, a i j = a' i j ∧ k (i, j) = k' (i, j) := fun i j =>
        aIdentity_191 E hr (congrFun (congrFun he1 i) j)
      exact Prod.ext (Prod.ext (funext fun i => funext fun j => (hij i j).1) rfl)
        (funext fun p => (hij p.1 p.2).2)
    · rintro ⟨x, v⟩
      refine ⟨⟨⟨fun i j => (zIdentity_54 E hr (x i j)).choose.1, v⟩,
        fun p => (zIdentity_54 E hr (x p.1 p.2)).choose.2⟩, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      funext i j
      exact (zIdentity_54 E hr (x i j)).choose_spec
  refine ⟨fun i ω j => zModTop E r (Ê i ω j) (H ω (i, j)), ?_, fun i => ?_⟩
  · exact ExportDependsOnTheory.submoduleIndep hU (Equiv.ofBijective _ hbij)
  · funext ω j
    have key : E.finrankBound r (fun ω j => zModTop E r (Ê i ω j) (H ω (i, j))) ω j =
        (((zModTop E r (Ê i ω j) (H ω (i, j))).val : ℤ) : ZMod (E.P ^ r)) := by
      simp only [LocalResolutionData.finrankBound, expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, reprIdentity]
    rw [key, powIdentity_1011 E hr, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]

end ArtinLSeries.LocalResolutionData.ModModDivLtIffLtMulTheory

end
