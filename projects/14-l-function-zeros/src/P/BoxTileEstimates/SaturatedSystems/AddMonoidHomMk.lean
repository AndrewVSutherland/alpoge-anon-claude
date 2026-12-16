module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueConePoints.ProfileSpans.IdealInclusionHrowsGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl.CoeProdMapChooseMulFactorialMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem aevalIdentityEqZ_4 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aevalIdentity_6 (0 : R) Z = Z := by
  funext i
  simp only [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem isUnitZMod_11 {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (hjpImpl : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def addMonoidHomMk_16 (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => IsSaturatedImpl.intermediateFieldGt r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [IsSaturatedImpl.intermediateFieldGt, Pi.add_apply]
    split_ifs <;> ring)

theorem surjectiveZMod_5 {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (hmkImpl : m + k = r) (hrp : r < p) :
    Function.Surjective (addMonoidHomMk_16 r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [addMonoidHomMk_16, AddMonoidHom.mk'_apply, IsSaturatedImpl.intermediateFieldGt]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (isUnitZMod_11 (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem coreInProof_79 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {n r m k : ℕ} (hmkImpl : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (asIdealInProof_4 : r < (P : ℕ)) {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a)
    {y : (MixedSampleSpace → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n a) y) :
    DistSubmoduleCondition δ (coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k a) P) fun E => y fun o i => IsSaturatedImpl.intermediateFieldGt r k m (fun l => E o ((), l)) i := by
  unfold DistSubmoduleCondition at h ⊢
  intro E E' hIndepIdentity_2
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := indepIff.1 hIndepIdentity_2
  let onePointValuationBound : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have realInProof_43 : Function.Surjective onePointValuationBound := fun x => ⟨(x, 0), by simp [onePointValuationBound]⟩
  have hsum : IsUniformLocal (fun ω => E ω + E' ω) := IsUniformLocal.comp hIndepIdentity_2 (cardEqFintypeCardCardSubtype onePointValuationBound realInProof_43)
  let toFunFinsupp : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), IsUniformLocal F →
      coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k a) P F =
        ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n a (fun o => IsSaturatedImpl.intermediateFieldGt r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : IsUniformLocal (fun o (i : Fin (r + 1)) => F o ((), i)) := submoduleIndep hF toFunFinsupp
    have ht := IsSaturatedImpl.aevalIdentityZModGt (w.sys P h7) asIdealInProof_4 hmkImpl ha hF' 0
    simp only [coneAevalIdentity, Int.cast_zero, aevalIdentityEqZ_4] at ht
    rw [coreInProof_17, dif_pos h7]
    exact ht
  have e1 : coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k a) P (fun ω => E ω + E' ω) =
      ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n a (fun o => IsSaturatedImpl.intermediateFieldGt r k m (fun l => E o ((), l)) +
        IsSaturatedImpl.intermediateFieldGt r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (addMonoidHomMk_16 r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have pairInProof_27 : IsUniformLocal (pairVariables (fun o => IsSaturatedImpl.intermediateFieldGt r k m (fun l => E o ((), l)))
      (fun o => IsSaturatedImpl.intermediateFieldGt r k m (fun l => E' o ((), l)))) := by
    have hs := surjectiveZMod_5 hP n hmkImpl asIdealInProof_4
    have := IsUniformLocal.comp hIndepIdentity_2 (cardEqFintypeCardCardSubtype ((addMonoidHomMk_16 r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (addMonoidHomMk_16 r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ pairInProof_27

end ArtinLSeries.FullImpl.CoeProdMapChooseMulFactorialMulTheory
