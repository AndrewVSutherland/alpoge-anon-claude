import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmoduleLocCondition_3
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem sMemEval (resInProof_25 : NeZeroSubmoduleCondition_5) (resInProof_22 : NeZeroSubmoduleCondition_4) (submoduleCondition_68 : SubmoduleCondition_29) (hCA : NumberFieldFinrankCondition_14)
    {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : subgroupEquiv) E, ZModCondition ((P : ℕ) ^ n) (submoduleInProof_21 g Z) E p →
        dist (A.reduceFiltration P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFiltration P (F.ringHomBound s)) (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P
        (fun v => onePointAlgebraicClosure (N v : ZMod P))
        (fun v => A.reduceFiltration P (F.E.z v)) (onePointAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ZModCondition ((P : ℕ) ^ n) Z E (p - π')) :
    let EsImpl := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ conePairing (A.reduceFiltration P (F.ringHomBound s)) (S.ζ P EsImpl a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFiltration P (F.ringHomBound s)) (S.ζ P EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFiltration P (F.ringHomBound s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFiltration P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resInProof_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resInProof_22 ((P : ℕ) ^ n) _ (submoduleInProof_21 (F.g v) Z) _ (p - π') π' h1 (submoduleCondition_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.hLamNonneg k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFiltration P (F.E.z v)) (A.reduceFiltration P (F.ringHomBound s))
    (S.lamInProof_3 P hP) (S.cbImpl P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred

theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem arithmeticFilter_6 : SubmoduleConditionCondition_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, -, -, resInProof_25, hRes_10, -,
      submoduleCondition_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferInProof_6, -, -, -, transferInProof_5, -, -, transferInProof_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmImpl epInProof_3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmImpl
  intro δ μ m'
  have h1 := transferInProof_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferInProof_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T epInProof_3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHeightInProof_8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHeightInProof_8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sMemEval resInProof_25 resInProof_22 submoduleCondition_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    show dist (A.reduceFiltration P ((k : ℝ≥0)⁻¹ • F.ringHomBound s)) _ ≤ _
    rw [ArithmeticGaussianGeometry.resIdentity]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sMemEval resInProof_25 resInProof_22 submoduleCondition_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3Impl⟩ := hc
    have submoduleSpanInProof_53 := (resInProof_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsImpl, hUpdate_14⟩ : ∃ EsImpl, EsImpl = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submoduleSpanInProof_53 c1
    have hr : radius (S.ζ P E a) = valuationLtOne S a 0 := (transferInProof_6 S P E a a hP hE.1).2.1
    have hrs := (transferInProof_6 S P _ a a hP submoduleSpanInProof_53).2.1
    have spanUniv_33 := (S.lamInProof_3 P hP).mean _ a submoduleSpanInProof_53
    have hip := L2Filtration.matrixIdentity_23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P (F.ringHomBound s))
        (S.ζ P EsImpl a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFiltration P (F.ringHomBound s)).shiftByNegFirstMoment = radius (F.ringHomBound s).shiftByNegFirstMoment := by
      rw [← ResidueGeometry.Lift.resIdentity_6, ArithmeticGaussianGeometry.resIdentity_3]
    rw [hr] at c1 c3Impl
    refine ⟨c1.trans ?_, (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matrixLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2Filtration.rBound_2 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (valueNonneg _)
    · rw [← ArithmeticGaussianGeometry.resIdentity_3 P (F.ringHomBound s)]
      exact c3Impl

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmoduleLocCondition_3
