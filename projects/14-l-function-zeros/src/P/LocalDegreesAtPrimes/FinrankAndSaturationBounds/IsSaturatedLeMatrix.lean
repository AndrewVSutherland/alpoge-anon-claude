module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.BinaryFormInterpolation.RationalMapPullbacks.SupportMonomialData
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.AddLeMultiset

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation.AddConsReplicateTheory

theorem isSaturatedLeMatrix {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.subalgebraMvPolynomial (atTopElim p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.sumR) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.saturatedHull e).rank - (E.saturatedHull e).matrixLimUnder (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.localImageDefectENNReal ℓ (monomialRow p e) (E.sections e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.globalImageDefect (monomialRow p e) (E.sections e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.toData with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => ZeroFreeHalfPlane.subInProof_77 D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => FiniteMassSubmoduleSystem.rank (F (pre v + rep v)) - FiniteMassSubmoduleSystem.rank (F (pre v)) with hc
  have hfilt : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have hPreIdentity_5 : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [hfilt v, Finset.sum_insert (hnot v), add_comm]
  have hallImpl : pre k = ZeroFreeHalfPlane.multisetInProof D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ ZeroFreeHalfPlane.multisetInProof D := by
    intro v
    rw [← hPreIdentity_5 v, ← hallImpl]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have hlowImpl : ∀ v, (E.R v : ℝ) * (E.saturatedHull (d' + 1)).rank - (E.saturatedHull (d' + 1)).matrixLimUnder (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => isSaturatedLeMultiset E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.sections (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.realize ℓ (F (pre n))).map (monomialRow p (d' + 1)))
          ((A.realize ℓ (E.sections (d' + 1))).map (monomialRow p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.sections (d' + 1) := by
        rw [h0]
        exact ZeroFreeHalfPlane.multisetMapZeroEq D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with hvImpl
        have submoduleZMod_125 : (v : ℕ) = n := rfl
        have hps := hPreIdentity_5 v
        rw [submoduleZMod_125] at hps
        have hfsImpl := hfilt v
        rw [submoduleZMod_125] at hfsImpl
        obtain ⟨hAddBound_18, hPre_8⟩ := addLeMultiset E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans hAddBound_18
        · rw [hfsImpl, Finset.sum_insert (by rw [← submoduleZMod_125]; exact hnot v), hps]
          rw [relIdentity_10 ℓ (monomialRow p (d' + 1)) hle hAddBound_18]
          have hcvImpl : c v = FiniteMassSubmoduleSystem.rank (F (pre n + rep v)) - FiniteMassSubmoduleSystem.rank (F (pre n)) := by
            simp only [hc, submoduleZMod_125]
          rw [hcvImpl]
          refine ENNReal.ofReal_add_le.trans (add_le_add hPre_8 hrel)
      · have hfsImpl : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [hfsImpl]
        rw [hfsImpl, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨hAddBound_18, -⟩ := addLeMultiset E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hAddBound_18
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.localImageDefectENNReal ℓ (monomialRow p (d' + 1)) (E.sections (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), hallImpl] at hrel
    have hF' : F (ZeroFreeHalfPlane.multisetInProof D) = E.saturatedHullFamily (d' + 1) (d' + 1) :=
      ZeroFreeHalfPlane.multisetIdentity D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold ArithmeticGaussianGeometry.localImageDefectENNReal
    apply MeasuredSubmoduleSystem.relBound_3 (A.pl ℓ).T.toMeasuredSubmoduleSystem
    calc (A.realize ℓ (E.saturatedHullFamily (d' + 1) (d' + 1))).map (monomialRow p (d' + 1))
        ≤ A.realize ℓ ((E.saturatedHullFamily (d' + 1) (d' + 1)).map (intMatrixCast ℚ (monomialRow p (d' + 1)))) := A.map_realize_le ℓ _ _
      _ = A.realize ℓ ((E.sections (d' + 1)).map (intMatrixCast ℚ (monomialRow p (d' + 1)))) := by
        rw [IsCoprimePadicValIntTheory.castRingHomEq, ← E.isSaturatedIdentity (d' + 1) hoff.1, E.isSaturatedIdentity_2 (d' + 1) hoff]
  refine ⟨c, hlowImpl, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (IsCoprimePadicValIntTheory.primesDivisibility (IsCoprimePadicValIntTheory.valueNeZero_23 E hoff v)).toFinset with hs
  have hw : A.IsStepGenerated (E.sections (d' + 1)) := ArithmeticGaussianGeometry.finInProof E.toData E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.localImageDefectENNReal ℓ (monomialRow p (d' + 1)) (E.sections (d' + 1)) ≠ ⊤ :=
    fun ℓ => ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.localImageDefect ℓ (monomialRow p (d' + 1)) (E.sections (d' + 1)) := fun ℓ => by
    rw [ArithmeticGaussianGeometry.toRealIdentity]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [IsCoprimePadicValIntTheory.logIdentity_5 (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := summableGtLog (A := A) (t := monomialRow p (d' + 1)) (S := E.sections (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.localImageDefect ℓ (monomialRow p (d' + 1)) (E.sections (d' + 1)) := fun ℓ =>
    mul_nonneg (differentiableOnEqExp ℓ) (by rw [ArithmeticGaussianGeometry.toRealIdentity]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (monomialRow p (d' + 1)) (E.sections (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (differentiableOnEqExp ℓ)
    _ ≤ A.globalImageDefect (monomialRow p (d' + 1)) (E.sections (d' + 1)) := by
        unfold ArithmeticGaussianGeometry.globalImageDefect
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end ArtinLSeries.NodeInterpolation
