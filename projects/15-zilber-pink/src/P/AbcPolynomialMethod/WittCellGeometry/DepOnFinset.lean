module

public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev valuationStrictBound (ξ : WittCoordinatePolynomials.Pt p ι K) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) : K :=
  WittCoordinatePolynomials.ev K dep ξ (monomial I 1)

def polynomialMvPolynomial_3 (ξ : WittCoordinatePolynomials.Pt p ι K) : (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V) →ₗ[K] V :=
  Finsupp.lsum K fun I => valuationStrictBound ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem sumIdentity_123 (ξ : WittCoordinatePolynomials.Pt p ι K) (x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V) :
    polynomialMvPolynomial_3 ξ x = x.sum fun I v => valuationStrictBound ξ I • v := rfl

omit [Fact p.Prime] in
theorem finsuppIdentity_33 (ξ : WittCoordinatePolynomials.Pt p ι K) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (v : V) :
    polynomialMvPolynomial_3 ξ (Finsupp.single I v) = valuationStrictBound ξ I • v := by
  rw [sumIdentity_123, Finsupp.sum_single_index]
  exact smul_zero _

omit [Fact p.Prime] in
theorem finsuppEqSum_13 (ξ : WittCoordinatePolynomials.Pt p ι K) (s : Finset (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep))
    (f : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    polynomialMvPolynomial_3 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, valuationStrictBound ξ I • f I := by
  rw [sumIdentity_123, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem finsuppIdentity_28 (φ : V →ₗ[K] V') (ξ : WittCoordinatePolynomials.Pt p ι K)
    (x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V) :
    φ (polynomialMvPolynomial_3 ξ x) = polynomialMvPolynomial_3 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [sumIdentity_123, sumIdentity_123, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem nMembership_3 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V'}
    (h : ∀ I, φ (x I) ∈ N) (ξ : WittCoordinatePolynomials.Pt p ι K) : φ (polynomialMvPolynomial_3 ξ x) ∈ N := by
  rw [sumIdentity_123, map_finsuppSum]
  exact Submodule.sum_mem _ fun I _ => by simp only [map_smul]; exact N.smul_mem _ (h I)

theorem sumIdentityFinsuppEq (x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V) :
    polynomialMvPolynomial_3 (0 : WittCoordinatePolynomials.Pt p ι K) x = x 0 := by
  classical
  rw [sumIdentity_123, Finsupp.sum_eq_single 0] <;>
    simp +contextual [valuationStrictBound, WittCoordinatePolynomials.depEqConstantCoeff, constantCoeff_monomial]

def smImpl (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep) (v : V) : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h =>
    mem_support_iff.2 (left_ne_zero_of_smul h)

theorem coeffIdentity_20 (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep) (v : V) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    smImpl Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
private theorem depMemFinsupp_2 (ξ : WittCoordinatePolynomials.Pt p ι K) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (c : K) :
    WittCoordinatePolynomials.ev K dep ξ (monomial I c) = c * valuationStrictBound ξ I := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul]

omit [Fact p.Prime] in
theorem depIdentity_81 (ξ : WittCoordinatePolynomials.Pt p ι K) (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep) (v : V) :
    polynomialMvPolynomial_3 ξ (smImpl Q v) = WittCoordinatePolynomials.ev K dep ξ Q • v := by
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  rw [smImpl, finsuppEqSum_13]
  exact Finset.sum_congr rfl fun I _ => by rw [depMemFinsupp_2, smul_smul, mul_comm]

def shift (p : ℕ) [Fact p.Prime] (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep)
    (v : V) : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V :=
  Finsupp.onFinset (WittCoordinatePolynomials.isRelPrimeBind p dep K Q).support
    (fun J => smImpl (monomial a 1 * WittCoordinatePolynomials.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [coeffIdentity_20, WittCoordinatePolynomials.pderivIdentity_2, h0])

theorem shiftEqMonomial (a J I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittCoordinatePolynomials.D p K J Q).coeff I • v := rfl

theorem shiftEqDep (ξ ε : WittCoordinatePolynomials.Pt p ι K) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep)
    (Q : WittCoordinatePolynomials.idealMvPowerSeries K dep) (v : V) :
    polynomialMvPolynomial_3 ξ (polynomialMvPolynomial_3 ε (shift p a Q v)) = (valuationStrictBound ξ a * WittCoordinatePolynomials.ev K dep (ξ + ε) Q) • v := by
  rw [shift, finsuppEqSum_13, map_sum, WittCoordinatePolynomials.aevalIdentity_10 ξ ε Q subset_rfl, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, depIdentity_81, map_mul, smul_smul]
  simp only [valuationStrictBound]
  ring_nf

omit [Fact p.Prime] in
theorem addIdentity_15 [DecidableEq ι] (a b : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    WittCoordinatePolynomials.mapDomainEqDegree p (a + b) = WittCoordinatePolynomials.mapDomainEqDegree p a + WittCoordinatePolynomials.mapDomainEqDegree p b := by
  funext l
  exact map_add _ a b

theorem addIdentity_200 [DecidableEq ι] {a b J I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} {v : V}
    (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittCoordinatePolynomials.mapDomainEqDegree p a + WittCoordinatePolynomials.mapDomainEqDegree p b =
      WittCoordinatePolynomials.mapDomainEqDegree p I + WittCoordinatePolynomials.mapDomainEqDegree p J := by
  rw [shiftEqMonomial] at h
  obtain ⟨a', ha', c, hc, rfl⟩ :=
    Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 (left_ne_zero_of_smul h)))
  obtain ⟨b', hb', hb⟩ := WittCoordinatePolynomials.addIdentity_12 hc
  rw [Finset.mem_singleton.1 (support_monomial_subset hb')] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), hb, addIdentity_15, add_assoc]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem qEqZero_13 {Q : WittCoordinatePolynomials.idealMvPowerSeries K dep}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p ι K, WittCoordinatePolynomials.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← h fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0,
    WittCoordinatePolynomials.ev]
  show eval x Q = eval _ Q
  congr 2
  funext v
  simp [v.2]
  rfl

omit [Fact p.Prime] in
theorem coeffEqZero_2 (φ : V →ₗ[K] V') {x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p ι K, φ (polynomialMvPolynomial_3 ξ x) = 0) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    φ (x I) = 0 := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ℓ => ?_
  by_cases hI : I ∈ x.support
  swap
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
  have hP := qEqZero_13 (p := p) (Q := ∑ L ∈ x.support, monomial L (ℓ (φ (x L)))) fun ξ => by
    have := congrArg ℓ (h ξ)
    rw [sumIdentity_123, map_finsuppSum, map_finsuppSum, map_zero, Finsupp.sum] at this
    rw [map_sum, ← this]
    exact Finset.sum_congr rfl fun L _ => by
      rw [depMemFinsupp_2, map_smul, map_smul, smul_eq_mul, mul_comm]
  simpa [coeff_sum, coeff_monomial, hI] using congrArg (fun P => P.coeff I) hP

omit [Fact p.Prime] in
theorem rangeNonneg {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V'}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p ι K, φ (polynomialMvPolynomial_3 ξ x) ∈ N) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1
    (coeffEqZero_2 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I)

omit [Fact p.Prime] in
theorem xEqY_29 {x y : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep →₀ V}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p ι K, polynomialMvPolynomial_3 ξ x = polynomialMvPolynomial_3 ξ y) : x = y := by
  ext I
  have := coeffEqZero_2 (p := p) (LinearMap.id : V →ₗ[K] V) (x := x - y)
    (fun ξ => by rw [LinearMap.id_apply, map_sub, h, sub_self]) I
  rwa [LinearMap.id_apply, Finsupp.sub_apply, sub_eq_zero] at this

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory
