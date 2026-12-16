module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AndTruePowDvdPowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixInProof_17 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance instNeZeroMatrix_2 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (matrixInProof_17 q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [matrixInProof_17] <;> infer_instance

def afImpl {ι : Type} (a₀ a₁ : MeasurableBddAboveCarrier L) (a : ι → MeasurableBddAboveCarrier L) : Option (Option ι) → MeasurableBddAboveCarrier L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def submoduleExpIdentity_4 {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : MixedSampleSpace → expIdentity D q₀) (X₁ : MixedSampleSpace → expIdentity D q₁)
    (X : ∀ z, MixedSampleSpace → expIdentity D (q z)) : ∀ i, MixedSampleSpace → expIdentity D (matrixInProof_17 q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem lamMatrix (E : LocalResolutionData L) {m q : ℕ} {a : MeasurableBddAboveCarrier L} (h : E.MatrixPosCardBitsData m a q) :
    lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩

theorem matrixIdentity_402 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : MeasurableBddAboveCarrier L)
    (a : ι → MeasurableBddAboveCarrier L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : MixedSampleSpace → expIdentity E.w.D q₀) (X₁ : MixedSampleSpace → expIdentity E.w.D q₁) (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
    (hF : ∀ i, E.MatrixPosCardBitsData m (afImpl a₀ a₁ a i) (matrixInProof_17 q₀ q₁ q i)) (hU : E.LocalResolutionDataCondition (submoduleExpIdentity_4 X₀ X₁ X)) :
    E.ℛ.fractionRingAlgebraMap a₀ q₀ X₀ ⊞₂ E.ℛ.fractionRingAlgebraMap a₁ q₁ X₁ ⊞₂ E.spanUniv a q X =
      E.spanUniv (afImpl a₀ a₁ a) (matrixInProof_17 q₀ q₁ q) (submoduleExpIdentity_4 X₀ X₁ X) := by
  classical
  have := E.w.isDense
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.fractionRingAlgebraMap (afImpl a₀ a₁ a i) (matrixInProof_17 q₀ q₁ q i) (submoduleExpIdentity_4 X₀ X₁ X i) with hu
  obtain ⟨hIndepEqAlgebraicIndependent, overIndep_2⟩ := (iffCardSubmoduleIndep (E := fun i => submoduleExpIdentity_4 X₀ X₁ X i)).1 hU
  have hN : ∀ i, IsPolarToInvariants (u i) ∧ IsFixedByStabilizer (submoduleExpIdentity_4 X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.topInProof_2 _ (lamMatrix E (hF i)) (hF i).2.2.2.2 (hIndepEqAlgebraicIndependent i),
      E.ℛ.fix _ (lamMatrix E (hF i)) (hF i).2.2.2.2 (hIndepEqAlgebraicIndependent i)⟩
  let Z : Option (Option ι) → MixedSampleSpace → (Σ i, expIdentity E.w.D (matrixInProof_17 q₀ q₁ q i)) := fun i ω => ⟨i, submoduleExpIdentity_4 X₀ X₁ X i ω⟩
  have hfix : ∀ i, IsFixedByStabilizer (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hIndepEqHNN : MutuallyIndependent fun i : (Finset.univ : Finset (Option (Option ι))) => submoduleExpIdentity_4 X₀ X₁ X i.1 := by
    refine ⟨fun i => overIndep_2.1 i.1, fun cc => ?_⟩
    have h1 := overIndep_2.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), submoduleExpIdentity_4 X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, submoduleExpIdentity_4 X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => eventProbability fun ω => submoduleExpIdentity_4 X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have hZImpl : MutuallyIndependent fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    ZeroFreeHalfPlane.locLocGt hIndepEqHNN (fun α x => (⟨α.1, x⟩ : Σ i, expIdentity E.w.D (matrixInProof_17 q₀ q₁ q i)))
  have hflatImpl : SupportSingleSubsetIsDenseTheory.FixCondition Finset.univ u :=
    SupportSingleSubsetIsDenseTheory.flatMem hZImpl (fun i _ => ⟨(hN i).1, hfix i⟩)
  have hsetImpl : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold LocalResolutionData.spanUniv
  change _ = boxSum Finset.univ u
  rw [hflatImpl.spanIdentity_39 (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), hsetImpl,
    (hflatImpl.mono (Finset.subset_univ _)).map]
  rfl

theorem finrankLeNcard (E : LocalResolutionData L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem oneLeIffNeZeroNeZero_2 (E : LocalResolutionData L) {m r e : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e)) (h' : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4)) :
    E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) := by
  have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ hOneBound_29
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem zModIdentity_39 {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem finrankBound_48 (E : LocalResolutionData L) {ι : Type} {r e : ℕ} (hreImpl : r ≤ e)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : MixedSampleSpace) :
    E.finrankBound r (submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity X Y)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.finrankBound r (submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have hd1Impl : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
    have hd2Impl : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
    funext j
    change E.finrankBound (q := E.P ^ e * E.Υ ^ 2) r (E.coeffIdentity X Y) o j =
      E.finrankBound (q := E.P ^ e * E.Υ ^ 4) r (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, ReduceCtorEqCastEqValTheory.finrankBoundEqZMod]
    simp only [LocalResolutionData.coeffIdentity, LocalResolutionData.submoduleExpIdentity_3]
    rw [zModIdentity_39 hd1Impl, zModIdentity_39 hd2Impl, map_add, map_add, map_natCast, map_natCast, ReduceCtorEqCastEqValTheory.finrankBoundEqZMod,
      ← zModIdentity_39 hd1Impl]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end ArtinLSeries.LocalResolutionData.AndTruePowDvdPowTheory

end
